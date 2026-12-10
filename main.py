"""Indian stock brokerage news alert bot.

Reads RSS feeds + Google News searches, classifies headlines as
URGENT / MEDIUM / LOW, and sends new ones to Telegram.

Usage:
    python main.py            # real run (needs Telegram env vars)
    python main.py --dry-run  # print alerts, send nothing, save nothing
"""
import calendar
import hashlib
import html
import json
import os
import re
import sys
import time
from urllib.parse import quote_plus

import feedparser
import requests
import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
UA = {
    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/124.0 Safari/537.36",
    "Accept": "application/rss+xml,application/xml,text/xml,*/*",
}
EMOJI = {"URGENT": "🚨", "HIGH": "⭐", "MEDIUM": "🛡️", "LOW": "📌"}


def load_config():
    with open(os.path.join(HERE, "config.yaml"), encoding="utf-8") as f:
        return yaml.safe_load(f)


# ---------- matching helpers ----------

def word_regex(term, case_sensitive=False):
    return re.compile(r"(?<![A-Za-z0-9])" + re.escape(term) + r"(?![A-Za-z0-9])",
                      0 if case_sensitive else re.IGNORECASE)


def load_indian_stocks(extra_names=()):
    """Compile regexes for NSE/BSE listed company names and ticker symbols (from indian_stocks.txt)."""
    names, syms = list(extra_names), []
    try:
        with open(os.path.join(HERE, "indian_stocks.txt"), encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line.startswith("N:"):
                    names.append(line[2:])
                elif line.startswith("S:"):
                    syms.append(line[2:])
    except FileNotFoundError:
        return None, None

    def alt(items, flags):
        items = sorted(set(items), key=len, reverse=True)
        return re.compile(r"(?<![A-Za-z0-9])(?:" + "|".join(re.escape(i) for i in items) + r")(?![A-Za-z0-9])", flags)

    return (alt(names, re.IGNORECASE) if names else None), (alt(syms, 0) if syms else None)


# Clear signs a headline is about an Indian-listed stock, and signs it is about a foreign one.
INDIA_CUES = re.compile(r"₹|\bRs\.?\s?\d|\bNSE\b|\bBSE\b|\bNifty\b|\bSensex\b|\bcrore\b|Dalal Street", re.IGNORECASE)
FOREIGN_CUES = re.compile(r"\$|\bNYSE\b|\bNasdaq\b|S&P 500|\bFTSE\b|\bNikkei\b|Hang Seng|Wall Street|\bDow\b", re.IGNORECASE)


# Prices quoted in these currencies mean a foreign stock (the "$" sign alone is not used: some Indian stocks are quoted in $).
HARD_FOREIGN = re.compile(r"\b(EUR|GBP|CHF|JPY|AUD|CAD|HKD|SEK|NOK|DKK)\b|[€£¥]|\bHK\$|\bA\$|\bC\$", re.IGNORECASE)


def build_matchers(cfg):
    stocks = []
    for s in cfg["priority_stocks"]:
        cs = s.get("case_sensitive", False)
        stocks.append((s["name"], [word_regex(a, cs) for a in s.get("aliases", [s["name"]])],
                       [word_regex(x) for x in s.get("exclude", [])]))
    # all-caps defence terms (BEL, DRDO) are matched case-sensitively to avoid "bel" in words
    defence = [word_regex(k, k.isupper()) for k in cfg["defence_keywords"]]
    brokers = [(b, word_regex(b)) for b in cfg["brokerages"]]
    recs = [word_regex(k) for k in cfg["recommendation_keywords"]]
    india = [word_regex(k, k.isupper()) for k in cfg.get("india_keywords", [])]
    india_brokers = {b.lower() for b in cfg.get("indian_brokerages", [])}
    watch = [(w["name"], [word_regex(a, w.get("case_sensitive", False)) for a in w.get("aliases", [w["name"]])],
              [word_regex(x) for x in w.get("exclude", [])]) for w in cfg.get("watch_stocks", [])]
    major = [word_regex(k) for k in cfg.get("major_keywords", [])]
    trusted_sources = [t.lower() for t in cfg.get("trusted_sources", [])]
    in_names, in_syms = load_indian_stocks(cfg.get("indian_stock_aliases", []))
    broker_names = re.compile("|".join(re.escape(b) for b in cfg["brokerages"]), re.IGNORECASE)
    return stocks, defence, brokers, recs, india, india_brokers, watch, major, trusted_sources, in_names, in_syms, broker_names


def split_source(title):
    """Google News titles look like 'Headline - Publisher'."""
    if " - " in title:
        head, src = title.rsplit(" - ", 1)
        if len(src) < 40:
            return head.strip(), src.strip()
    return title.strip(), None


def classify(title, matchers, trusted=False, source=None):
    """Return (priority, brokerage, company) or None if the headline is not relevant.

    URGENT -> a call (Buy/Sell/Target...) from a verified big brokerage. Goes to the URGENT chat.
    HIGH   -> news on your priority stocks, or major news on watch stocks (Tata Steel...). OTHER chat.
    MEDIUM -> defence-sector news. OTHER chat.
    trusted=True means the headline came from an Indian news feed, so the India check is skipped.
    """
    stocks, defence, brokers, recs, india, india_brokers, watch, major, trusted_sources, in_names, in_syms, broker_names = matchers
    body = split_source(title)[0]  # headline without the " - Publisher" suffix (so "Investing.com India" doesn't count)

    def find(group):
        return next((n for n, pats, ex in group
                     if any(p.search(title) for p in pats) and not any(x.search(title) for x in ex)), None)

    company = find(stocks)
    wcompany = find(watch)
    broker = next((b for b, p in brokers if p.search(title)), None)
    is_rec = broker and any(r.search(title) for r in recs)

    # URGENT: verified brokerage call, but ONLY on a stock listed on NSE/BSE
    if is_rec:
        stock_text = broker_names.sub(" ", body)  # the brokerage's own name must not count as the stock
        listed = bool(company or wcompany
                      or (in_names and in_names.search(stock_text)) or (in_syms and in_syms.search(stock_text)))
        if not listed and INDIA_CUES.search(body) and not FOREIGN_CUES.search(body):
            listed = True
        if listed and HARD_FOREIGN.search(body) and not INDIA_CUES.search(body):
            listed = False
        if not in_names and not in_syms:  # list file missing: fall back to the older, looser check
            listed = trusted or broker.lower() in india_brokers or any(p.search(body) for p in india)
        if listed:
            return "URGENT", broker, company or wcompany

    if company:
        return "HIGH", broker, company

    # HIGH: major news on watch stocks, trusted publishers only
    if wcompany:
        source_ok = trusted or (source and any(t in source.lower() for t in trusted_sources))
        if source_ok and any(m.search(title) for m in major):
            return "HIGH", broker, wcompany
        return None

    if any(p.search(title) for p in defence):
        if trusted or not india or any(p.search(body) for p in india) or (broker and broker.lower() in india_brokers):
            return "MEDIUM", broker, None
    return None


# ---------- fetching ----------

def google_news_url(query, cfg):
    q = quote_plus(query + " when:1d")
    return "https://news.google.com/rss/search?q=" + q + cfg["settings"]["google_news_suffix"]


def build_sources(cfg):
    sources = [(f["name"], f["url"], f.get("fallback_search"), True) for f in cfg["feeds"]]
    kw = " OR ".join('"%s"' % k if " " in k else k for k in cfg["recommendation_keywords"])
    for b in cfg["brokerages"]:
        sources.append(("Google News: " + b, google_news_url('"%s" (%s)' % (b, kw), cfg), None, False))
    for w in cfg.get("watch_stocks", []):
        sources.append(("Google News: " + w["name"], google_news_url(w.get("search") or '"%s"' % w["name"], cfg), None, False))
    for s in cfg["priority_stocks"]:
        sources.append(("Google News: " + s["name"],
                        google_news_url(s.get("search") or '"%s"' % s["name"], cfg), None, False))
    sources.append(("Google News: Defence", google_news_url("India defence stocks", cfg), None, False))
    for q in cfg.get("extra_google_searches", []):
        sources.append(("Google News: " + q, google_news_url(q, cfg), None, False))
    return sources


def fetch(name, url, fallback_search=None, cfg=None):
    try:
        r = requests.get(url, headers=UA, timeout=20)
        if r.status_code == 429:  # Google News rate limit: wait once and retry
            time.sleep(5)
            r = requests.get(url, headers=UA, timeout=20)
        r.raise_for_status()
        if "news.google.com" in url:
            time.sleep(0.7)  # be polite to Google News
        return feedparser.parse(r.content).entries
    except Exception as e:  # one broken feed must not stop the run
        print("  [WARN] %s failed: %s" % (name, e))
        if fallback_search:  # some sites block cloud IPs; Google News mirrors them
            print("         using Google News fallback")
            return fetch(name + " (fallback)", google_news_url(fallback_search, cfg))
        return []


def entry_age_hours(e):
    t = e.get("published_parsed") or e.get("updated_parsed")
    if not t:
        return 0  # no date: keep it, dedupe will handle repeats
    return (time.time() - calendar.timegm(t)) / 3600


def dedupe_key(title):
    head, _ = split_source(title)
    norm = re.sub(r"[^a-z0-9]+", " ", head.lower()).strip()
    return hashlib.sha1(norm.encode("utf-8")).hexdigest()[:16]


def story_key(head, company, broker):
    """Fingerprint of a story, so the same news worded differently by different publishers is sent once.
    Works for any stock: subject (known company / broker, else the first capitalised words) + the numbers."""
    nums = sorted(set(re.findall(r"\d+(?:\.\d+)?", head.replace(",", ""))))
    if broker and company:
        need = 1          # a broker call on a stock: same broker + stock + target number = same story
    else:
        need = 2
    if len(nums) < need:
        return None
    subject = (company or "").lower()
    if not subject:
        caps = [w for w in re.findall(r"\b[A-Z][A-Za-z&]{2,}\b", head) if w.lower() not in HEAD_WORDS]
        subject = " ".join(w.lower() for w in caps[:2])
    if not subject and not broker:
        return None
    raw = "%s|%s|%s" % (subject, (broker or "").lower(), ",".join(nums))
    return "f" + hashlib.sha1(raw.encode("utf-8")).hexdigest()[:16]


HEAD_WORDS = {"buy", "sell", "hold", "stock", "stocks", "share", "shares", "price", "target", "check", "here", "why",
              "how", "what", "today", "news", "the", "and", "for", "top", "best", "new", "upgrades", "downgrades",
              "neutral", "overweight", "underweight", "rating", "defence", "order", "orders", "rises", "falls",
              "surge", "jump", "gain", "gains", "drop", "update", "live", "india", "indian", "sensex", "nifty"}


def link_key(link):
    """Stable key for an article URL (ignores ?query and #fragment, so edited headlines still match)."""
    base = re.split(r"[?#]", link.strip().lower())[0].rstrip("/")
    return "u" + hashlib.sha1(base.encode("utf-8")).hexdigest()[:16]


# ---------- real article date check (Google News dates can be wrong) ----------

DATE_PATTERNS = [
    r'"datePublished"\s*:\s*"([^"]+)"',
    r'"dateModified"\s*:\s*"([^"]+)"',
    r'article:published_time"[^>]*content="([^"]+)"',
    r'content="([^"]+)"[^>]*property="article:published_time"',
    r'article:modified_time"[^>]*content="([^"]+)"',
    r'og:updated_time"[^>]*content="([^"]+)"',
]


def parse_date(text):
    """Best-effort ISO date -> epoch seconds (UTC). Returns None if unreadable."""
    import datetime
    t = text.strip().replace("Z", "+00:00")
    try:
        dt = datetime.datetime.fromisoformat(t)
    except ValueError:
        m = re.match(r"(\d{4})-(\d{2})-(\d{2})(?:[T ](\d{2}):(\d{2}))?", t)
        if not m:
            return None
        y, mo, d, h, mi = m.groups()
        dt = datetime.datetime(int(y), int(mo), int(d), int(h or 0), int(mi or 0))
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=datetime.timezone.utc)
    return dt.timestamp()


def real_article_info(link):
    """For a Google News link: returns (direct_article_url, newest_date_epoch).
    Either may be None. Never raises: if anything fails we simply don't filter."""
    try:
        from googlenewsdecoder import gnewsdecoder
        d = gnewsdecoder(link, interval=0.3)
        if not d.get("status"):
            return None, None
        url = d["decoded_url"]
    except Exception:
        return None, None
    try:
        page = requests.get(url, headers=UA, timeout=10).text[:400000]
    except Exception:
        return url, None
    best = None
    for pat in DATE_PATTERNS:
        for m in re.finditer(pat, page):
            ts = parse_date(m.group(1))
            if ts and ts < time.time() + 86400 and (best is None or ts > best):
                best = ts  # newest of published/modified: live pages updated today still count
    return url, best


# ---------- state ----------

def load_state(path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


def save_state(path, state, keep=10000):
    if len(state) > keep:  # drop oldest
        state = dict(sorted(state.items(), key=lambda kv: kv[1])[-keep:])
    with open(path, "w", encoding="utf-8") as f:
        json.dump(state, f, indent=0, sort_keys=True)


# ---------- telegram ----------

def format_message(a):
    lines = [
        "%s <b>%s</b>" % (EMOJI[a["priority"]], a["priority"]),
        "<b>%s</b>" % html.escape(a["headline"]),
        "Brokerage: %s" % html.escape(a["brokerage"] or "n/a"),
        "Company: %s" % html.escape(a["company"] or "not identified"),
        "Source: %s" % html.escape(a["source"]),
        '<a href="%s">Read article</a>' % html.escape(a["link"], quote=True),
    ]
    return "\n".join(lines)


def send_telegram(token, chat_id, text):
    for attempt in range(2):
        r = requests.post(
            "https://api.telegram.org/bot%s/sendMessage" % token,
            json={"chat_id": chat_id, "text": text, "parse_mode": "HTML",
                  "disable_web_page_preview": True},
            timeout=20,
        )
        if r.status_code == 429 and attempt == 0:  # rate limited: wait as Telegram asks, retry once
            try:
                wait = int(r.json().get("parameters", {}).get("retry_after", 20))
            except Exception:
                wait = 20
            time.sleep(min(wait, 45) + 1)
            continue
        if not r.ok:
            raise RuntimeError("Telegram %s: %s" % (r.status_code, r.text[:200]))
        return


# ---------- main ----------

def merge_state_file(other_path):
    """Merge another sent-headlines file into ours (union). Used by the workflow to avoid git conflicts."""
    cfg = load_config()
    path = os.path.join(HERE, cfg["settings"]["state_file"])
    merged = load_state(path)
    for k, v in load_state(other_path).items():
        merged[k] = max(v, merged.get(k, 0))
    save_state(path, merged)
    print("Merged state: %d headlines remembered." % len(merged))


def main():
    if "--merge" in sys.argv:
        merge_state_file(sys.argv[sys.argv.index("--merge") + 1])
        return
    dry = "--dry-run" in sys.argv
    cfg = load_config()
    st = cfg["settings"]
    matchers = build_matchers(cfg)
    state_path = os.path.join(HERE, st["state_file"])
    state = load_state(state_path)

    token = os.environ.get("TELEGRAM_BOT_TOKEN")
    chats = {"URGENT": os.environ.get("TELEGRAM_CHAT_ID_URGENT"),
             "HIGH": os.environ.get("TELEGRAM_CHAT_ID_HIGH") or os.environ.get("TELEGRAM_CHAT_ID_OTHER"),
             "MEDIUM": os.environ.get("TELEGRAM_CHAT_ID_OTHER"),
             "LOW": os.environ.get("TELEGRAM_CHAT_ID_OTHER")}
    if not dry and not (token and all(chats.values())):
        sys.exit("Missing TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID_URGENT / TELEGRAM_CHAT_ID_OTHER")

    found, seen_now = [], set()
    sources = build_sources(cfg)
    print("Checking %d sources..." % len(sources))
    for name, url, fb, trusted in sources:
        entries = fetch(name, url, fb, cfg)
        print("  %-45s %3d entries" % (name, len(entries)))
        for e in entries:
            title = html.unescape(e.get("title", "")).strip()
            link = e.get("link", "")
            if not title or not link or entry_age_hours(e) > st["max_age_hours"]:
                continue
            key = dedupe_key(title)
            lkey = link_key(link)
            if key in state or key in seen_now or lkey in state or lkey in seen_now:
                continue
            res = classify(title, matchers, trusted, split_source(title)[1])
            if not res or res[0] not in st.get("send_priorities", ["URGENT", "HIGH", "MEDIUM", "LOW"]):
                continue
            head, src = split_source(title)
            priority, broker, company = res
            fkey = story_key(head, company, broker)
            if fkey and (fkey in state or fkey in seen_now):
                continue
            seen_now.add(key)
            seen_now.add(lkey)
            if fkey:
                seen_now.add(fkey)
            found.append({"google": not trusted, "key": key, "lkey": lkey, "fkey": fkey, "priority": priority, "headline": head, "brokerage": broker,
                          "company": company, "source": src or name.replace("Google News: ", "Google News ("),
                          "link": link})

    order = {"URGENT": 0, "HIGH": 1, "MEDIUM": 2, "LOW": 3}
    found.sort(key=lambda a: order[a["priority"]])
    print("New relevant headlines: %d" % len(found))

    sent = 0
    lookups = 0
    for a in found:
        if sent >= st["max_alerts_per_run"]:
            print("Alert cap reached; the rest will be sent next run.")
            break
        if a.get("google") and lookups < 40:
            lookups += 1
            url, ts = real_article_info(a["link"])
            if url:
                a["link"] = url  # send the direct article link instead of the Google redirect
            if ts and (time.time() - ts) / 3600 > st["max_age_hours"]:
                print("  [SKIP old article, %.0f days] %s" % ((time.time() - ts) / 86400, a["headline"][:80]))
                if not dry:
                    state[a["key"]] = state[a["lkey"]] = int(time.time())
                    if a.get("fkey"):
                        state[a["fkey"]] = int(time.time())
                continue
        if dry:
            print("\n[%s] %s\n   broker=%s company=%s source=%s\n   %s" % (
                a["priority"], a["headline"], a["brokerage"], a["company"], a["source"], a["link"]))
        else:
            try:
                send_telegram(token, chats[a["priority"]], format_message(a))
            except Exception as e:
                print("  [WARN] send failed, will retry next run: %s" % e)
                continue
            state[a["key"]] = state[a["lkey"]] = int(time.time())
            if a.get("fkey"):
                state[a["fkey"]] = int(time.time())
            time.sleep(3.5)  # groups allow ~20 messages/minute
        sent += 1

    if not dry:
        save_state(state_path, state)
    print("Done. %s %d alert(s)." % ("Would send" if dry else "Sent", sent))


if __name__ == "__main__":
    main()
