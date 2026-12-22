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
import math
import os
import re
import sys
import time
from urllib.parse import quote_plus

import feedparser
import requests
import yaml
from selectolax.parser import HTMLParser

HERE = os.path.dirname(os.path.abspath(__file__))
UA = {
    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/124.0 Safari/537.36",
    "Accept": "application/rss+xml,application/xml,text/xml,*/*",
}
EMOJI = {"URGENT": "🚨", "HIGH": "⭐", "MEDIUM": "🛡️", "LOW": "📌", "ORDER": "📦", "BUDGET": "🏛️", "TENDER": "📝", "ACQ": "🤝", "POLICY": "🧭"}
LABEL = {"TENDER": "TENDER PIPELINE"}


def load_config():
    with open(os.path.join(HERE, "config.yaml"), encoding="utf-8") as f:
        return yaml.safe_load(f)


# ---------- matching helpers ----------

def word_regex(term, case_sensitive=False):
    return re.compile(r"(?<![A-Za-z0-9])" + re.escape(term) + r"(?![A-Za-z0-9])",
                      0 if case_sensitive else re.IGNORECASE)


SYMBOL_MAP = {}  # lower-case company name -> NSE ticker (filled by load_indian_stocks)


def load_indian_stocks(extra_names=()):
    """Compile regexes for NSE/BSE listed company names and ticker symbols (from indian_stocks.txt)."""
    names, syms = list(extra_names), []
    try:
        with open(os.path.join(HERE, "indian_stocks.txt"), encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line.startswith("N:"):
                    nm, _, sym = line[2:].partition("|")
                    names.append(nm)
                    if sym:
                        SYMBOL_MAP[nm.lower()] = sym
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

def google_news_url(query, cfg, window="1d"):
    q = quote_plus(query + (" when:" + window if window else ""))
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
    for q in cfg.get("orders", {}).get("searches", []):
        sources.append(("Google News: " + q, google_news_url(q, cfg, cfg["orders"].get("search_window", "4d")), None, False))
    for q in cfg.get("acquisition", {}).get("searches", []):
        sources.append(("Google News: " + q, google_news_url(q, cfg, cfg["acquisition"].get("search_window", "6h")), None, False))
    for q in cfg.get("policy", {}).get("searches", []):
        sources.append(("Google News: " + q, google_news_url(q, cfg, cfg["policy"].get("search_window", "6h")), None, False))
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


def trading_hours(age_hours):
    """Age in hours, not counting Saturdays and Sundays (IST), so Friday-evening news is still fresh on Monday."""
    now = time.time()
    start = now - age_hours * 3600
    n = 0.0
    t = start
    while t < now:
        step = min(3600.0, now - t)
        if time.gmtime(t + 19800).tm_wday < 5:  # Mon-Fri in IST
            n += step
        t += step
    return n / 3600.0


def first_seen_age_hours(company, headline, amount, cfg):
    return first_seen_info(company, headline, amount, cfg)[0]


def first_seen_info(company, headline, amount, cfg):
    """(hours since the EARLIEST report of this order that Google News knows about or None, list of those reports).
    Searches ALL time (not just recent days) so old orders that sites re-publish with a fresh date are recognised.
    Reports within 30 days must match the amount within 20%; older ones must match within 5% (a similar-sized order
    a year later is a different order)."""
    try:
        pre = re.split(r"\b(?:bags?|wins?|secures?|receives?|emerges?|declared|lands?|gets?|awarded|in talks|likely|set to|L1)\b|[₹$]|\bRs\b|\bINR\b", headline, 1, flags=re.I)[0]
        subject = company or " ".join(re.findall(r"[A-Za-z&]+", pre)[:4]) or " ".join(re.findall(r"[A-Za-z&]+", headline)[:3])
        queries = ['"%s" (order OR bidder OR L1 OR contract OR awarded OR tender)' % subject,
                   '"%s" %d crore' % (subject, int(amount))]
        ages, reports, seen_titles = [], [], set()
        for q in queries:
            try:
                entries = feedparser.parse(requests.get(google_news_url(q, cfg, None), headers=UA, timeout=20).content).entries
            except Exception:
                continue
            for e in entries:
                t = e.get("published_parsed")
                title = html.unescape(e.get("title", ""))
                if title in seen_titles:
                    continue
                seen_titles.add(title)
                amt = amount_crore(title)
                if not (t and amt):
                    continue
                h = (time.time() - calendar.timegm(t)) / 3600
                tol = 0.2 if h < 24 * 30 else 0.05
                if abs(amt - amount) / amount < tol:
                    ages.append(h)
                    reports.append((h, title))
        reports.sort(reverse=True)  # oldest first
        return (max(ages) if ages else None), reports
    except Exception:
        return None, []


def order_max_hours(cfg):
    """Orders must be this fresh (real clock hours, weekends NOT excluded). Default 60 minutes."""
    return cfg.get("orders", {}).get("max_age_minutes", 60) / 60.0


def order_subject(company, head):
    """Who the order is for: the known company, else the first capitalised words of the headline."""
    if company:
        return company.lower()
    caps = [w for w in re.findall(r"\b[A-Z][A-Za-z&]{2,}\b", head) if w.lower() not in HEAD_WORDS]
    return " ".join(w.lower() for w in caps[:2])


def order_story_keys(company, head, amount, kind="order"):
    """Keys that identify 'this company + roughly this order size'. Returns (keys_to_check, key_to_store).
    Neighbouring size buckets (about +/-30%) are checked too, so 'Rs 2,000-2,500 crore' and 'Rs 2,500 crore'
    or a rounded USD figure count as the same order. No date in the key: the same order never repeats."""
    subj = order_subject(company, head) or "unknown"
    b = int(round(math.log(max(amount, 1.0)) / math.log(1.3)))
    mk = lambda i: "o" + hashlib.sha1(("%s|%s|%d" % (kind, subj, i)).encode()).hexdigest()[:16]
    return [mk(b - 1), mk(b), mk(b + 1)], mk(b)


def recently_seen(state, key, days):
    return key in state and state[key] > time.time() - days * 86400


def dedupe_key(title):
    head, _ = split_source(title)
    norm = re.sub(r"[^a-z0-9]+", " ", head.lower()).strip()
    return hashlib.sha1(norm.encode("utf-8")).hexdigest()[:16]


# ---------- big orders / government budgets ----------

ORDER_WORDS = re.compile(
    r"\b(orders?|contracts?|bags|bagged|wins?|won|secures?|secured|awarded|awards?|bids?|bidders?|L1|"
    r"letters? of (?:intent|award|acceptance)|LoI|LoA|tenders?|in talks|likely to|set to (?:win|bag|get)|"
    r"front-?runner|shortlisted|preferred bidder|deal)\b", re.IGNORECASE)
# Step 1 of the double check. A real "new order" headline needs an ACTION (bags/wins/L1/LoA/signs/tender...),
# not just the noun "order". Analysis, questions and order-book pieces are rejected outright.
ORDER_ACTION = re.compile(
    r"\b(bags?|bagged|wins?|won|secures?|secured|awarded|awards?|receives?|received|lands?|landed|clinch(?:es|ed)?|"
    r"signs?|signed|inks?|inked|emerges?|declared|L1|lowest[- ]bidders?|preferred bidder|shortlisted|"
    r"letters? of (?:intent|award|acceptance)|LoI|LoA|work order|in talks|likely to|set to (?:win|bag|get)|"
    r"front-?runner|tenders?|invites? bids?|bids? invited|"
    r"orders? (?:worth|valued|of|for)|contracts? (?:worth|valued|of|for))\b", re.IGNORECASE)
NOT_NEWS = re.compile(
    r"\?|^(?:can|could|will|would|is|are|does|do|how|why|what|should|which)\b|"
    r"\border[- ]?books?\b|\bbacklog\b|\border (?:pipeline|inflow|visibility)\b|\bstocks? to (?:watch|buy)\b|"
    r"\btarget price\b|\bbuy or sell\b|\bshould you\b|\bexplained\b|\banalysis\b|\bwhat (?:it|this) means\b|"
    r"\bdrive (?:future )?growth\b|\bkey takeaways?\b", re.IGNORECASE)
GOV_WORDS = re.compile(r"\b(budget|outlay|allocat\w+|sanction\w*|approves?|approved|cabinet|scheme|mission|package|"
                       r"to invest|capex|programme|program)\b", re.IGNORECASE)
GOV_BODY = re.compile(r"\b(Centre|Union|Cabinet|government|govt|ministry|Modi|Sitharaman|Railways|NHAI|"
                      r"state government|Lok Sabha|Finance Minister)\b", re.IGNORECASE)
ORDER_EXCL = re.compile(r"funding|fund ?raise|preferential|\bNCDs?\b|\bQIP\b|\bIPO\b|borrow|debt|loan|upheld|weekly recap|"
                        r"market cap|dividend|stake sale|rights issue|\bFPO\b|\bpledge|land parcel|arbitration|court|\bIPL\b|cricket|franchise|player", re.IGNORECASE)
BUDGET_EXCL = re.compile(r"urges|seeks|demands?|expects?|wishlist|wish list|pitch(?:es)? for|\bIPL\b|market cap|mcap|wealth|Sensex|Nifty|investors? (?:lose|gain|richer|poorer)", re.IGNORECASE)
_UNIT = {"lakh crore": 100000.0, "crore": 1.0, "cr": 1.0, "billion": 100.0, "bn": 100.0, "million": 0.1, "mn": 0.1, "lakh": 0.01}
_RS = re.compile(r"(?:Rs\.?|INR|₹)\s?(\d[\d,]*(?:\.\d+)?)\s*(lakh crore|crore|cr|billion|bn|million|mn|lakh)\b", re.IGNORECASE)
_CR = re.compile(r"(\d[\d,]*(?:\.\d+)?)\s*(lakh crore|crore|cr)\b", re.IGNORECASE)
_USD = re.compile(r"(?:\$|US\$|USD)\s?(\d[\d,]*(?:\.\d+)?)\s*(billion|bn|million|mn)\b", re.IGNORECASE)


def amount_crore(text):
    """Biggest money amount in the headline, in rupees crore (None if none found). USD converted at ~Rs 85."""
    vals = []
    for rx in (_RS, _CR):
        for m in rx.finditer(text):
            vals.append(float(m.group(1).replace(",", "")) * _UNIT[m.group(2).lower()])
    for m in _USD.finditer(text):
        vals.append(float(m.group(1).replace(",", "")) * (8500.0 if m.group(2).lower() in ("billion", "bn") else 8.5))
    return max(vals) if vals else None


_IN_TALKS = re.compile(r"in talks|likely to|set to (?:win|bag|get|receive|secure)|expected to (?:win|bag|get|receive|secure)|"
                       r"front-?runner|may bag|\beyes\b|poised to", re.I)
_AWARDED = re.compile(r"\b(bags?|bagged|wins?|won|secures?|secured|awarded|receives?|received|lands?|landed|clinch\w*|signs?|"
                      r"signed|inks?|inked|letters? of (?:award|acceptance|intent)|LoA|LoI|work order)\b", re.I)
PIPELINE_STAGES = {"In talks / likely", "Lowest bidder (L1) - award pending", "Tender / bidding open"}


def order_stage(head):
    if _IN_TALKS.search(head):
        return "In talks / likely"
    if _AWARDED.search(head):
        return "Order won / received"
    if re.search(r"\bl1\b|lowest[- ]bidder|preferred bidder|shortlisted", head, re.I):
        return "Lowest bidder (L1) - award pending"
    if re.search(r"tender|invites? bids?|bids? invited|\brfp\b|auction|\bbids?\b", head, re.I):
        return "Tender / bidding open"
    return "Order won / received"


def order_check(head, matchers, cfg):
    """Return a dict if the headline is a big Indian order/tender or a big government budget, else None."""
    oc = cfg.get("orders", {})
    in_names, in_syms, broker_names = matchers[9], matchers[10], matchers[11]
    amt = amount_crore(head)
    if amt is None or ORDER_EXCL.search(head) or NOT_NEWS.search(head):
        return None
    if ACQ_CORE.search(head) and not re.search(r"\b(orders?|contracts?|tenders?|LoA|LoI|L1|lowest[- ]bidders?|work order)\b", head, re.I):
        return None  # a company takeover / merger story, not an order: handled by the ACQUISITION group
    text = broker_names.sub(" ", head)
    name = None
    if in_names:
        m = in_names.search(text)
        name = m.group(0) if m else None
    sym = None
    if in_syms:
        ms = in_syms.search(text)
        sym = ms.group(0) if ms else None
    if not sym and re.search(r"\bHAL\b", text) and not re.search(r"Halliburton|Holland America|NYSE", text):
        sym = "HAL"
    listed = bool(name) or bool(sym)
    if not name and sym:
        name = sym
    rupee = bool(_RS.search(head) or _CR.search(head))
    if ORDER_ACTION.search(head) and amt >= oc.get("min_candidate_crore", 20) and (listed or rupee) and not (
            HARD_FOREIGN.search(head) and not rupee):
        if not listed and not rupee:
            return None
        stage = order_stage(head)
        return {"priority": "TENDER" if stage in PIPELINE_STAGES else "ORDER", "company": name, "amount": amt, "stage": stage,
                "symbol": SYMBOL_MAP.get(name.lower(), name if name == sym else None) if name else None}
    if (GOV_WORDS.search(head) and GOV_BODY.search(head) and not BUDGET_EXCL.search(head)
            and rupee and amt >= oc.get("min_budget_crore", 1000) and not listed):
        return {"priority": "BUDGET", "company": None, "amount": amt, "stage": None, "symbol": None}
    return None


def is_blocked(src, link, cfg):
    """True if the source name or link belongs to a site listed in orders.blocked_sources (e.g. re-publishers)."""
    hay = ((src or "") + " " + (link or "")).lower()
    return any(b.lower() in hay for b in cfg.get("orders", {}).get("blocked_sources", []))


def is_trusted_source(src, matchers):
    return bool(src) and any(t in src.lower() for t in matchers[8])


_MONTHS = {"jan": 1, "feb": 2, "mar": 3, "apr": 4, "may": 5, "jun": 6, "jul": 7, "aug": 8, "sep": 9, "oct": 10,
           "nov": 11, "dec": 12}
_MONTH_WORDS = {"january", "february", "march", "april", "may", "june", "july", "august", "september", "october",
                "november", "december", "jan", "feb", "mar", "apr", "jun", "jul", "aug", "sep", "sept", "oct", "nov", "dec"}


def dates_in(text):
    """All calendar dates written in the text (4 August 2025, Aug 4 2025, 04.08.2025, 2025-08-04) as epoch seconds."""
    import datetime
    out = []

    def add(y, mo, d):
        try:
            y, mo, d = int(y), int(mo), int(d)
            if 2000 <= y <= 2100:
                out.append(datetime.datetime(y, mo, d, tzinfo=datetime.timezone.utc).timestamp())
        except ValueError:
            pass

    for m in re.finditer(r"\b(\d{1,2})(?:st|nd|rd|th)?[\s\-]+([A-Za-z]{3,9})\.?,?[\s\-]+(\d{4})\b", text):
        if m.group(2).lower() in _MONTH_WORDS:
            add(m.group(3), _MONTHS[m.group(2)[:3].lower()], m.group(1))
    for m in re.finditer(r"\b([A-Za-z]{3,9})\.?\s+(\d{1,2})(?:st|nd|rd|th)?,?\s+(\d{4})\b", text):
        if m.group(1).lower() in _MONTH_WORDS:
            add(m.group(3), _MONTHS[m.group(1)[:3].lower()], m.group(2))
    for m in re.finditer(r"\b(\d{1,2})[./-](\d{1,2})[./-](\d{4})\b", text):  # Indian style dd.mm.yyyy
        add(m.group(3), m.group(2), m.group(1))
    for m in re.finditer(r"\b(\d{4})-(\d{2})-(\d{2})\b", text):
        add(m.group(1), m.group(2), m.group(3))
    return [t for t in out if t < time.time() + 86400]


def stale_date_reason(headline, text, sents, cfg):
    """If the dates written in the headline / top of the article / sentences carrying the amount are ALL older than
    orders.stale_date_days, the story is an old filing re-published today. Returns a reason string or None."""
    days = cfg.get("orders", {}).get("stale_date_days", 3)
    scope = " ".join([headline, text[:2500]] + sents)
    ds = dates_in(scope)
    if ds and max(ds) < time.time() - days * 86400:
        return "article itself dates this to %s" % time.strftime("%d %b %Y", time.gmtime(max(ds)))
    return None


_FU_STOP = {"the", "and", "for", "from", "with", "its", "has", "have", "that", "this", "crore", "worth", "rs", "inr",
            "news", "india", "indian", "limited", "ltd", "says", "said", "will", "new", "raised", "limits"}


def _tokens(t):
    return {w for w in re.findall(r"[a-z]{3,}", t.lower()) if w not in _FU_STOP}


def follow_up_note(head, cfg):
    """For government/budget alerts: if a similar story was reported 3+ days earlier, say this is follow-up news."""
    try:
        toks = _tokens(head)
        if len(toks) < 3:
            return None
        q = " ".join(w for w in re.findall(r"[A-Za-z]{3,}", head) if w.lower() not in _FU_STOP)[:120]
        entries = feedparser.parse(requests.get(google_news_url(q, cfg, None), headers=UA, timeout=20).content).entries
        best = None
        for e in entries:
            t = e.get("published_parsed")
            if not t:
                continue
            days = (time.time() - calendar.timegm(t)) / 86400
            if days < 3:
                continue
            ot = _tokens(split_source(html.unescape(e.get("title", "")))[0])
            common = toks & ot
            if len(common) >= 3 and len(common) / len(toks | ot) >= 0.4 and (best is None or days < best):
                best = days
        if best is not None:
            return "Follow-up news: a similar story was reported about %d days ago" % round(best)
    except Exception:
        pass
    return None


def mark_skipped(state, a):
    state[a["key"]] = state[a["lkey"]] = int(time.time())
    if a.get("fkey"):
        state[a["fkey"]] = int(time.time())


def verify_order(a, reports, cfg, grace_min=None):
    """Step 2 of the double check, no API key needed. Returns (ok, reason).
    (1) First report? If Google News shows the same order reported clearly EARLIER than this article, skip it.
    (2) Does the article text itself announce the order? Every sentence that carries the headline's money figure is
        read: at least one must contain an action (bags/wins/L1/LoA/signs...) and none may be an order-book/backlog
        sentence. If the page can't be read (paywall/blocked), the headline rules alone decide."""
    oc = cfg.get("orders", {})
    grace_h = (grace_min if grace_min is not None else oc.get("first_report_grace_minutes", 30)) / 60.0
    mine = a.get("age_h", 0)
    for h, t in reports:  # oldest first
        if h - mine > grace_h:
            return False, "same order already reported %d min earlier: %s" % (round((h - mine) * 60), t[:70])
    try:
        text = get_article_text(a["link"])
        figs = [m.group(1) for rx in (_RS, _CR) for m in rx.finditer(a["headline"])]
        allsents = re.split(r"(?<=[.!?])\s+|\n+", re.sub(r"[ \t]+", " ", text)) if text else []
        sents, near = [], []
        for i, x in enumerate(allsents):
            if figs and any(f in x for f in figs):
                sents.append(x)
                near += allsents[max(0, i - 1):i + 2]
        if text:
            why = stale_date_reason(a["headline"], text, near, cfg)
            if why:
                return False, why
        if text and figs:
            if sents:
                good = [x for x in sents if (ORDER_ACTION.search(x) or (a.get("priority") == "BUDGET" and GOV_WORDS.search(x)))
                        and not re.search(r"order[- ]?book|backlog", x, re.I)]
                if not good:
                    return False, "article only mentions the amount as order book / analysis, not a new order"
    except Exception as e:
        print("  [info] article text check skipped (%s)" % e)
    return True, ""


_REV_CACHE = {}


def last_fy_revenue(symbol):
    """(revenue in Rs crore, 'Mar 2026') from screener.in, or (None, None). Never raises."""
    if not symbol:
        return None, None
    if symbol in _REV_CACHE:
        return _REV_CACHE[symbol]
    out = (None, None)
    try:
        for suffix in ("/consolidated/", "/"):
            r = requests.get("https://www.screener.in/company/%s%s" % (symbol, suffix), headers=UA, timeout=15)
            if r.status_code != 200:
                continue
            t = r.text
            i = t.find('id="profit-loss"')
            seg = t[i:i + 30000] if i >= 0 else ""
            heads = re.findall(r"<th[^>]*>\s*([A-Z][a-z]{2} \d{4})\s*</th>", seg)
            j = seg.find("Sales")
            if not heads or j < 0:
                continue
            row = seg[j:seg.find("</tr>", j)]
            cells = [c.strip().replace(",", "") for c in re.findall(r"<td[^>]*>\s*([^<]*?)\s*</td>", row)]
            cells = [c for c in cells if c]
            if len(cells) >= len(heads):
                v = cells[len(heads) - 1]
                if re.fullmatch(r"\d+(?:\.\d+)?", v):
                    out = (float(v), heads[-1])
                    break
    except Exception:
        pass
    _REV_CACHE[symbol] = out
    time.sleep(1.0)
    return out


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


def real_article_info(link, published_only=False):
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
    if published_only:  # orders: a page refreshed/edited today must NOT look new; use the original publish date
        for pat in DATE_PATTERNS:
            if "published" not in pat.lower():
                continue
            for m in re.finditer(pat, page):
                ts = parse_date(m.group(1))
                if ts and ts < time.time() + 86400:
                    return url, ts  # first publish date found on the page = the article's own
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
    if a["priority"] in ("ACQ", "POLICY"):
        return "\n".join([
            "%s <b>%s</b>" % (EMOJI[a["priority"]], html.escape(a["label"])),
            "<b>%s</b>" % html.escape(a["headline"]),
            *[html.escape(x) for x in a.get("extra", [])],
            "Source: %s" % html.escape(a["source"]),
            '<a href="%s">Read article</a>' % html.escape(a["link"], quote=True)])
    lines = [
        "%s <b>%s</b>" % (EMOJI[a["priority"]], LABEL.get(a["priority"], a["priority"])),
        "<b>%s</b>" % html.escape(a["headline"]),
        *([] if a.get("order") else ["Brokerage: %s" % html.escape(a["brokerage"] or "n/a")]),
        "Company: %s" % html.escape(a["company"] or "not identified"),
        *[html.escape(x) for x in a.get("extra", [])],
        *(["Reported: %s" % ("just now" if a["age_h"] < 0.02 else "%d min ago" % round(a["age_h"] * 60))]
          if a.get("order") and a.get("age_h") is not None else []),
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


# ---------- daily broker-consensus digest (9 pm IST) ----------

_SELL_RX = re.compile(r"\b(sell(?!-?off)|reduce|underperform|underweight)\b", re.I)
_HOLD_RX = re.compile(r"\b(hold|neutral|equal[- ]?weight|market[- ]?perform|in-?line)\b", re.I)
_BUY_RX = re.compile(r"\b(buy(?!-?(?:back|out))|accumulate|outperform|overweight|top pick)\b", re.I)
_UP_RX = re.compile(r"\bupgrade[sd]?\b", re.I)
_DOWN_RX = re.compile(r"\bdowngrade[sd]?\b", re.I)
_SUFFIX_RX = re.compile(r"\b(limited|ltd\.?|india)\b\.?\s*$", re.I)


def rating_of(text):
    """(class, label) for a headline: class is BUY / SELL / HOLD (the verdict), label is the wording used.
    Returns None when there is no rating or the headline mixes verdicts (e.g. a Buy and a Sell in one line)."""
    found = {}
    for cls, rx in (("SELL", _SELL_RX), ("HOLD", _HOLD_RX), ("BUY", _BUY_RX)):
        m = rx.search(text)
        if m:
            found[cls] = m.group(1).capitalize()
    up, down = _UP_RX.search(text), _DOWN_RX.search(text)
    if not found:
        if up and not down:
            return "BUY", "Upgrade"
        if down and not up:
            return "SELL", "Downgrade"
        return None
    if len(found) > 1:
        return None
    cls, label = next(iter(found.items()))
    if up and cls == "BUY":
        label += " (upgrade)"
    if down and cls != "BUY":
        label += " (downgrade)"
    return cls, label


def extract_broker_calls(title, matchers):
    """Broker calls inside one headline: list of (broker, stock_key, stock_display, class, label). Only NSE/BSE-listed stocks."""
    stocks, brokers, in_names, in_syms, broker_names = matchers[0], matchers[2], matchers[9], matchers[10], matchers[11]
    body = split_source(title)[0]
    found_brokers = [b for b, p in brokers if p.search(body)]
    if not found_brokers or HARD_FOREIGN.search(body):
        return []
    rt = rating_of(broker_names.sub(" ", body))
    if not rt:
        return []
    text = broker_names.sub(" ", body)
    name = next((n for n, pats, ex in stocks if any(p.search(body) for p in pats) and not any(x.search(body) for x in ex)), None)
    if not name and in_names:
        m = in_names.search(text)
        name = m.group(0) if m else None
    if not name and in_syms:
        m = in_syms.search(text)
        name = m.group(0) if m else None
    if not name:
        return []
    key = (SYMBOL_MAP.get(name.lower()) or _SUFFIX_RX.sub("", name.strip().lower())).lower()
    display = _SUFFIX_RX.sub("", name.strip()).upper()
    return [(b, key, display, rt[0], rt[1]) for b in found_brokers]


def aggregate_calls(items, min_brokers=2):
    """items: [(title, epoch, matchers)]. Each broker counts once per stock (its latest call). Returns ranked list of
    dicts {stock, cls, brokers:[(broker,label)], latest}. Only stocks where >= min_brokers share the same verdict."""
    latest = {}  # (stock_key, broker) -> (epoch, cls, label, display)
    for title, ts, matchers in items:
        for broker, key, display, cls, label in extract_broker_calls(title, matchers):
            if (key, broker) not in latest or ts > latest[(key, broker)][0]:
                latest[(key, broker)] = (ts, cls, label, display)
    groups = {}
    for (key, broker), (ts, cls, label, display) in latest.items():
        g = groups.setdefault((key, cls), {"stock": display, "cls": cls, "key": key, "brokers": [], "latest": 0})
        g["brokers"].append((broker, label, ts))
        g["latest"] = max(g["latest"], ts)
    ranked = [g for g in groups.values() if len(g["brokers"]) >= min_brokers]
    ranked.sort(key=lambda g: (-len(g["brokers"]), -g["latest"], g["stock"]))
    return ranked


def format_digest(ranked, cfg, prev=None):
    dc = cfg.get("digest", {})
    days = dc.get("lookback_days", 10)
    stars = "\u2b50\ufe0f\u2b50\ufe0f\u2b50\ufe0f"
    tag = {"BUY": "\U0001f7e2", "SELL": "\U0001f534", "HOLD": "\U0001f7e1"}
    lines = [stars + " <b>BROKER CONSENSUS - LAST %d DAYS</b> " % days + stars, ""]
    if not ranked:
        lines.append("No stock got the same rating from 2 or more brokerages in the last %d days." % days)
    for i, g in enumerate(ranked[:dc.get("max_stocks", 25)], 1):
        brokers = ", ".join("%s (%s)" % (html.escape(b), html.escape(l)) for b, l, _ in sorted(g["brokers"], key=lambda x: -x[2]))
        lines.append("%d) %s%s <b>%s</b> - %s <i>[%d brokers]</i>" % (
            i, rank_marker(prev, g["key"], g["cls"], i), tag[g["cls"]], html.escape(g["stock"]), brokers, len(g["brokers"])))
    if prev and ranked:
        lines += ["", "\U0001f4c8 moved up   \U0001f4c9 moved down   \U0001f195 new   (vs last digest)"]
    lines += ["", stars]
    text = "\n".join(lines)
    while len(text) > 4000 and len(lines) > 4:  # Telegram limit is 4096 characters
        lines.pop(-3)
        text = "\n".join(lines)
    return text


def build_digest(cfg, matchers, state=None):
    """Searches Google News for each brokerage over the last N days (no stored history needed) and builds the message."""
    from concurrent.futures import ThreadPoolExecutor
    dc = cfg.get("digest", {})
    days = dc.get("lookback_days", 10)
    window = "%dd" % days
    groups = ['(Buy OR Overweight OR Outperform OR Accumulate)', '(Sell OR Underweight OR Underperform OR Reduce)',
              '(Hold OR Neutral)', '(Upgrade OR Downgrade)']
    jobs = [(b, '"%s" %s' % (b, g)) for b in cfg["brokerages"] for g in groups]

    def run(job):
        b, q = job
        return fetch("Digest: " + b, google_news_url(q, cfg, window), None, cfg)

    with ThreadPoolExecutor(max_workers=6) as ex:
        results = list(ex.map(run, jobs))
    cutoff = time.time() - days * 86400
    items, seen = [], set()
    for entries in results:
        for e in entries:
            t = e.get("published_parsed")
            title = html.unescape(e.get("title", "")).strip()
            if not t or not title or title in seen:
                continue
            ts = calendar.timegm(t)
            if ts < cutoff:
                continue
            seen.add(title)
            items.append((title, ts, matchers))
    if not items:  # every search failed (e.g. Google blocked us): don't send a misleading "nothing found"; retry next run
        raise RuntimeError("no headlines could be fetched")
    ranked = aggregate_calls(items, dc.get("min_brokers", 2))
    print("Digest: %d headlines scanned, %d stocks ranked" % (len(items), len(ranked)))
    prev = previous_ranks(state) if state is not None else {}
    _PENDING_RANKS["ranks"] = [(i, g["key"], g["cls"]) for i, g in enumerate(ranked, 1)]
    return format_digest(ranked, cfg, prev)


def digest_flag(cfg, state, section="digest", prefix="digest"):
    """Flag key if the digest is due now (IST) and not yet sent today, else None."""
    dc = cfg.get(section, {})
    if not dc.get("enabled", True):
        return None
    at = dc.get("time_ist", "21:00")
    hh, mm = (int(x) for x in at.split(":"))
    ist = time.gmtime(time.time() + 19800)  # IST = UTC + 5:30
    now_min, start = ist.tm_hour * 60 + ist.tm_min, hh * 60 + mm
    if start <= now_min < start + dc.get("window_minutes", 30):
        flag = "%s|%s|%s" % (prefix, time.strftime("%Y%m%d", ist), at)
        if flag not in state:
            return flag
    return None


def format_orders_digest(rows, cfg):
    dc = cfg.get("orders_digest", {})
    days, pct = dc.get("lookback_days", 5), dc.get("min_pct_of_revenue", 50)
    stars = "\u2b50\ufe0f\u2b50\ufe0f\u2b50\ufe0f"
    lines = [stars + " <b>ORDERS</b> " + stars,
             "<i>Orders from the last %d days above %d%% of last financial-year revenue. "
             "Ranks: newest news first / biggest %% of revenue first.</i>" % (days, pct), ""]
    if not rows:
        lines.append("No order above %d%% of last-year revenue in the last %d days." % (pct, days))
    by_age = sorted(rows, key=lambda r: -r["ts"])  # rank 1 = newest news
    by_pct = sorted(rows, key=lambda r: -r["pct"])  # rank 1 = biggest % of revenue
    for r in by_age[:dc.get("max_rows", 25)]:
        hrs = (time.time() - r["ts"]) / 3600
        n = max(1, round(hrs)) if hrs < 24 else round(hrs / 24)
        old = "%d %s ago" % (n, ("hour" if hrs < 24 else "day") + ("" if n == 1 else "s"))
        lines.append("%d) %d) <b>%s</b> - Rs %s crore (%.0f%% of %s revenue) <i>%s</i>" % (
            by_age.index(r) + 1, by_pct.index(r) + 1, html.escape(_SUFFIX_RX.sub("", r["company"].strip()).upper()),
            format(int(r["amount"]), ","), r["pct"], html.escape(r["fy"]), old))
    lines += ["", stars]
    text = "\n".join(lines)
    while len(text) > 4000 and len(lines) > 5:
        lines.pop(-3)
        text = "\n".join(lines)
    return text


def build_orders_digest(cfg, matchers, state=None):
    """Orders reported in the last N days that are above X% of the company's last financial-year revenue."""
    from concurrent.futures import ThreadPoolExecutor
    dc = cfg.get("orders_digest", {})
    days, min_pct = dc.get("lookback_days", 5), dc.get("min_pct_of_revenue", 50)
    window = "%dd" % days
    queries = cfg.get("orders", {}).get("searches", [])
    with ThreadPoolExecutor(max_workers=6) as ex:
        results = list(ex.map(lambda q: fetch("Orders digest: " + q, google_news_url(q, cfg, window), None, cfg), queries))
    cutoff = time.time() - days * 86400
    stories, scanned = {}, 0
    for entries in results:
        for e in entries:
            t = e.get("published_parsed")
            title = html.unescape(e.get("title", "")).strip()
            link = e.get("link", "")
            if not t or not title or not link:
                continue
            ts = calendar.timegm(t)
            if ts < cutoff:
                continue
            scanned += 1
            head, src = split_source(title)
            if is_blocked(src, link, cfg):
                continue
            oc = order_check(head, matchers, cfg)
            if not oc or oc["priority"] != "ORDER" or not oc.get("symbol") or not oc.get("company"):
                continue  # revenue can only be checked for recognised listed companies
            key = order_story_keys(oc["company"], head, oc["amount"])[1]
            cur = stories.get(key)
            if cur is None or ts < cur["ts"]:  # the EARLIEST report is the news date
                stories[key] = {"company": oc["company"], "symbol": oc["symbol"], "amount": oc["amount"], "ts": ts,
                                "headline": head, "link": link, "source": src or ""}
    if not scanned:
        raise RuntimeError("no order headlines could be fetched")
    syms = sorted({v["symbol"] for v in stories.values()})[:80]
    with ThreadPoolExecutor(max_workers=4) as ex:
        list(ex.map(last_fy_revenue, syms))
    cands = []
    for v in stories.values():
        rev, fy = _REV_CACHE.get(v["symbol"], (None, None))
        if rev and v["amount"] / rev * 100 >= min_pct:
            v.update(pct=v["amount"] / rev * 100, fy=fy or "last FY")
            cands.append(v)
    cfg2 = {**cfg, "orders": {**cfg.get("orders", {}), "stale_date_days": days}}

    def check(v):  # drop old filings that sites re-published with a new date
        try:
            fs, _ = first_seen_info(v["company"], v["headline"], v["amount"], cfg)
            if fs is not None and fs > (days + 0.5) * 24:
                print("  [orders digest skip: first reported %.0f days ago] %s" % (fs / 24, v["headline"][:70]))
                return None
            url, pts = real_article_info(v["link"], published_only=True)
            if url:
                v["link"] = url
            if pts:
                if pts < cutoff - 43200:
                    print("  [orders digest skip: article published %.0f days ago] %s" % ((time.time() - pts) / 86400, v["headline"][:70]))
                    return None
                v["ts"] = min(v["ts"], pts)
            ok, why = verify_order({"headline": v["headline"], "link": v["link"], "age_h": 0}, [], cfg2)
            if not ok:
                print("  [orders digest skip: %s] %s" % (why, v["headline"][:70]))
                return None
        except Exception:
            pass
        return v

    with ThreadPoolExecutor(max_workers=4) as ex:
        rows = [r for r in ex.map(check, cands) if r]
    print("Orders digest: %d order stories, %d above %d%% of revenue, %d after checks" % (len(stories), len(cands), min_pct, len(rows)))
    return format_orders_digest(rows, cfg)


# ---------- article text, end dates ----------

_ART_CACHE = {}


def get_article_text(url):
    """Visible text of an article page (cached for this run). Raises if the page can't be fetched."""
    if url in _ART_CACHE:
        return _ART_CACHE[url]
    r = requests.get(url, headers=UA, timeout=15)
    r.raise_for_status()
    tree = HTMLParser(r.text)
    for bad in tree.css("script, style, nav, footer, header, aside"):
        bad.decompose()
    text = tree.body.text(separator=" ") if tree.body else ""
    _ART_CACHE[url] = text
    return text


_MON = r"(jan(?:uary)?|feb(?:ruary)?|mar(?:ch)?|apr(?:il)?|may|jun(?:e)?|jul(?:y)?|aug(?:ust)?|sep(?:t(?:ember)?)?|oct(?:ober)?|nov(?:ember)?|dec(?:ember)?)"
_LD1 = re.compile(r"\b(\d{1,2})(?:st|nd|rd|th)?[\s\-/]+" + _MON + r"\b\.?(?:,?[\s\-/]+(\d{4}))?", re.I)
_LD2 = re.compile(r"\b" + _MON + r"\b\.?\s+(\d{1,2})(?:st|nd|rd|th)?\b(?:,?\s+(\d{4}))?", re.I)
_LD3 = re.compile(r"\b(\d{1,2})[./-](\d{1,2})[./-](\d{4})\b")
_END_KW = re.compile(r"\b(last date|due date|bid (?:due|submission|closing|deadline)\w*|bids? (?:are )?(?:due|invited till|open till)|"
                     r"submission deadline|closing date|deadline|submit\w* (?:by|before|till)|on or before|till|until|closes?|ends?)\b", re.I)


def loose_dates(s):
    """Dates written in free text, past or future. A missing year means the next time that date comes round."""
    import datetime
    now = time.time()
    out = []

    def add(d, mo, y):
        try:
            d, mo = int(d), int(mo)
            yy = int(y) if y else time.gmtime(now).tm_year
            t = datetime.datetime(yy, mo, d, tzinfo=datetime.timezone.utc).timestamp()
            if not y and t < now - 2 * 86400:
                t = datetime.datetime(yy + 1, mo, d, tzinfo=datetime.timezone.utc).timestamp()
            out.append(t)
        except ValueError:
            pass

    for m in _LD1.finditer(s):
        add(m.group(1), _MONTHS[m.group(2)[:3].lower()], m.group(3))
    for m in _LD2.finditer(s):
        add(m.group(2), _MONTHS[m.group(1)[:3].lower()], m.group(3))
    for m in _LD3.finditer(s):
        add(m.group(1), m.group(2), m.group(3))
    return out


def bid_end_date(text):
    """Bid / tender closing date mentioned in the text (epoch seconds) or None."""
    for m in _END_KW.finditer(text or ""):
        ds = loose_dates(text[m.end(): m.end() + 80])
        if ds:
            return ds[0]
    return None


def tender_end_date(headline, link):
    end = bid_end_date(headline)
    if end is None and link:
        try:
            end = bid_end_date(get_article_text(link))
        except Exception:
            end = None
    return end


def end_date_line(end):
    if end is None:
        return "Bid end date: not stated"
    days = math.ceil((end - time.time()) / 86400)
    when = "today" if days == 0 else ("%d days left" % days if days > 0 else "closed")
    return "Bid end date: %s (%s)" % (time.strftime("%d %b %Y", time.gmtime(end)), when)


# ---------- Telegram groups found by name ----------

GROUP_SLUGS = {"DAILY": "daily", "TENDER": "tender", "ACQ": "acquisition", "POLICY": "policy"}
GROUP_ENV = {"DAILY": "TELEGRAM_CHAT_ID_DAILY", "TENDER": "TELEGRAM_CHAT_ID_TENDER",
             "ACQ": "TELEGRAM_CHAT_ID_ACQUISITION", "POLICY": "TELEGRAM_CHAT_ID_POLICY"}


def resolve_groups(token, state, cfg, dry=False):
    """Chat IDs of the DAILY, TENDER PIPELINE, ACQUISITION and POLICY groups. Taken from an optional secret, else
    remembered in the state file, else found by group NAME (the bot must be a member and have seen one message,
    e.g. /start, in the last 24 hours). Groups that can't be found are simply left out."""
    titles = {"DAILY": cfg.get("daily_group_title", "DAILY"), "TENDER": cfg.get("tender_group_title", "TENDER PIPELINE"),
              "ACQ": cfg.get("acquisition_group_title", "ACQUISITION"), "POLICY": cfg.get("policy_group_title", "POLICY")}
    out, missing = {}, []
    for k, slug in GROUP_SLUGS.items():
        cid = os.environ.get(GROUP_ENV[k])
        if not cid:
            pre = "chat|%s|" % slug
            for sk in list(state):
                if sk.startswith(pre):
                    cid = sk[len(pre):]
                    if time.time() - state[sk] > 86400:
                        state[sk] = int(time.time())  # keep it from being pruned as old
                    break
        if cid:
            out[k] = cid
        else:
            missing.append(k)
    if missing and token and not dry:
        want = {str(titles[k]).strip().lower(): k for k in missing}
        try:
            res = requests.get("https://api.telegram.org/bot%s/getUpdates" % token, params={"limit": 100}, timeout=20).json()
            for u in reversed(res.get("result", [])):
                for kind in ("message", "edited_message", "my_chat_member", "channel_post"):
                    chat = (u.get(kind) or {}).get("chat") or {}
                    t = (chat.get("title") or "").strip().lower()
                    if chat.get("type") in ("group", "supergroup") and t in want:
                        k = want.pop(t)
                        state["chat|%s|%s" % (GROUP_SLUGS[k], chat["id"])] = int(time.time())
                        out[k] = str(chat["id"])
        except Exception as e:
            print("  [WARN] could not look up Telegram groups: %s" % e)
    return out


def send_long(token, chat, text, limit=3900):
    """Send a long message as several, splitting only between lines."""
    if len(text) <= limit:
        send_telegram(token, chat, text)
        return
    parts, cur = [], ""
    for line in text.split("\n"):
        if cur and len(cur) + len(line) + 1 > limit:
            parts.append(cur)
            cur = ""
        cur += line + "\n"
    parts.append(cur)
    for p in parts:
        send_telegram(token, chat, p.rstrip())
        time.sleep(1)


# ---------- ACQUISITION / MERGER news and rumours ----------

ACQ_CORE = re.compile(
    r"\b(acqui(?:re|res|red|ring|sition|sitions)|take[- ]?overs?|mergers?|merg(?:e|es|ed|ing)|amalgamat\w+|buy-?outs?|"
    r"open offers?|scheme of arrangement|(?:majority|controlling) stake|stake (?:buy|sale)|"
    r"(?:buys?|sells?|picks? up|offloads?) (?:a )?(?:up to |about |around )?\d+(?:\.\d+)?\s?%)", re.I)
ACQ_STRONG = re.compile(r"open offer|(?:majority|controlling) stake|take[- ]?over|amalgamat|merger|merges|buy-?out|scheme of arrangement", re.I)
OPINION_EXCL = re.compile(r"\b(urges|seeks|wishlist|wish list|expects?|pitch(?:es)? for|IPL|market cap|mcap|wealth|Sensex|Nifty)\b", re.I)
ACQ_EXCL = re.compile(r"\bNCDs?\b|\bIPO\b|\bQIP\b|stocks? to (?:watch|buy)|target price|buy or sell|should you|"
                      r"\bQ[1-4]\b|quarterly results|dividend|\bwebinar\b|\bweekly recap", re.I)
ACQ_RUMOUR = re.compile(r"\b(in talks|talks (?:to|with|for)|likely to|may|mulls?|mulling|considering|exploring|explores|eyes|eyeing|"
                        r"set to (?:acquire|buy|merge)|sources?|reportedly|rumou?rs?|speculat\w+|plans? to|weigh\w*|in (?:the )?race|"
                        r"approach\w*|bid for|could|looking to|keen)\b", re.I)
ACQ_CONFIRM = re.compile(r"\b(board (?:approves?|approved|clears?|cleared|nod)|approves?|approved|signs?|signed|inks?|inked|completes?|"
                         r"completed|definitive agreement|informs? exchanges?|CCI (?:nod|approval|approves)|NCLT|announces?|announced)\b", re.I)


def acq_check(head, matchers, cfg):
    """Significant acquisition / amalgamation / merger / takeover news or rumour about NSE-listed companies, else None."""
    ac = cfg.get("acquisition", {})
    if not ACQ_CORE.search(head) or NOT_NEWS.search(head) or ACQ_EXCL.search(head) or OPINION_EXCL.search(head):
        return None
    in_names, in_syms, broker_names = matchers[9], matchers[10], matchers[11]
    text = broker_names.sub(" ", head)
    comps = []
    for rx in (in_names, in_syms):
        if rx:
            for m in rx.finditer(text):
                n = m.group(0)
                if n.lower() not in [c.lower() for c in comps]:
                    comps.append(n)
    if not comps:
        return None
    amt = amount_crore(head)
    pcts = [float(x) for x in re.findall(r"(\d{2,3}(?:\.\d+)?)\s?%\s*(?:stake|shares?)", head)]
    big = (amt is not None and amt >= ac.get("min_crore", 1000)) or (pcts and max(pcts) >= 20)
    if not (big or ACQ_STRONG.search(head)):
        return None
    if re.search(r"definitive agreement|board (?:approves?|approved|clears?|nod)|signs?|signed|inks?|inked|completes?|completed|"
                 r"open offer|informs? exchanges?", head, re.I) and not re.search(r"in talks|likely to|sources?|reportedly", head, re.I):
        status = "CONFIRMED"
    elif ACQ_RUMOUR.search(head):
        status = "RUMOUR"
    elif ACQ_CONFIRM.search(head):
        status = "CONFIRMED"
    else:
        status = "NEWS"
    return {"companies": comps[:3], "amount": amt, "status": status}


# ---------- POLICY / macro news ----------

_SECTOR_KW = [
    ("Banks", r"\bbanks?\b|lender|repo|\bNPA"), ("NBFCs / Housing finance", r"NBFC|housing finance|microfinance"),
    ("Real estate", r"real estate|housing|stamp duty|realty"), ("Auto", r"\bauto\b|vehicle|\bEVs?\b|two-wheeler|FAME"),
    ("Steel & metals", r"steel|alumin|copper|zinc|\bmetals?\b|iron ore"), ("Cement", r"cement"),
    ("Power & renewables", r"\bpower\b|solar|renewable|coal|discom|electricity"),
    ("Oil & gas / OMCs", r"\boil\b|\bgas\b|crude|refin|petrol|diesel|\bOMCs?\b|\bLPG\b"),
    ("Aviation", r"airline|aviation|\bATF\b"), ("Pharma", r"pharma|\bdrugs?\b|USFDA|NLEM|medicine"),
    ("IT services", r"\bIT (?:services|sector|stocks)|software|H-1B|outsourc"),
    ("FMCG", r"FMCG|edible oil|consumer goods"), ("Agri & fertilisers", r"\bagri|\brice\b|wheat|sugar|onions?|pulses|edible oil|fertili[sz]er|\bMSP\b|monsoon|ethanol"),
    ("Telecom", r"telecom|spectrum|\bAGR\b|\bJio\b|Airtel"), ("Defence", r"defen[cs]e|DRDO"),
    ("Jewellery", r"\bgold\b|jewel"), ("Capital markets / Brokers", r"SEBI|brokers?|stock exchange|F&O|mutual fund"),
    ("Insurance", r"insurance|IRDAI"), ("Shipping & logistics", r"shipping|\bports?\b|freight|logistics"),
    ("Textiles", r"textile|apparel|cotton"), ("Chemicals", r"chemical"),
    ("Electronics & semiconductors", r"semiconductor|electronics|\bPLI\b"),
    ("Infra & construction", r"infrastructure|highway|railway|construction"), ("Hotels & tourism", r"hotel|tourism"),
]
_SECTOR_KW = [(n, re.compile(p, re.I)) for n, p in _SECTOR_KW]
POLICY_TOPICS = [
    ("RBI / interest rates", re.compile(r"\b(RBI|Reserve Bank|repo rate|MPC|CRR|SLR)\b|rate (?:cut|hike)", re.I),
     ["Banks", "NBFCs / Housing finance", "Real estate", "Auto"]),
    ("Crude oil", re.compile(r"\b(crude|brent|WTI|OPEC\+?|oil prices?)\b", re.I),
     ["Oil & gas / OMCs", "Aviation", "Paints & chemicals", "Tyres", "Upstream oil (ONGC, Oil India)"]),
    ("Gold", re.compile(r"\bgold\b", re.I), ["Jewellery", "Gold-loan NBFCs"]),
    ("Taxes / duties / GST", re.compile(r"\b(GST|customs duty|import duty|export duty|excise|anti-dumping|safeguard duty|windfall tax|tariffs?)\b", re.I), []),
    ("Export bans / curbs", re.compile(r"\b(export curbs?|export ban|bans? (?:the )?export|export of (?:onion|rice|sugar|wheat)|export duty)\b", re.I), []),
    ("Trade / sanctions / geopolitics", re.compile(r"\b(US tariffs?|trade deal|trade war|sanctions?|embargo|Strait of Hormuz|Red Sea|Houthi)\b", re.I),
     ["Oil & gas / OMCs", "IT services", "Pharma", "Shipping & logistics", "Defence"]),
    ("Sector policy / subsidy", re.compile(r"\b(PLI|production[- ]linked|subsidy|FAME|EV policy|semiconductor mission|ethanol blending|MSP|fertili[sz]er|spectrum|AGR|NLEM|price control|FDI|disinvestment|privati[sz]ation|draft policy|new policy)\b", re.I), []),
    ("SEBI / market rules", re.compile(r"\b(SEBI|F&O|margin rules?|T\+0|short selling)\b", re.I), ["Capital markets / Brokers"]),
    ("Banking & insurance regulation", re.compile(r"\b(NPA norms|risk weights?|NBFC (?:norms|rules)|IRDAI)\b", re.I), ["Banks", "NBFCs / Housing finance", "Insurance"]),
    ("Monsoon / food supply", re.compile(r"\b(monsoon|drought|El Nino|rice export|sugar export|wheat export|onion export)\b", re.I),
     ["Agri & fertilisers", "FMCG"]),
]
POLICY_ACTION = re.compile(r"\b(hikes?|hiked|cuts?|slash\w*|raise[sd]?|impos\w+|bans?|banned|scraps?|scrapped|lifts?|lifted|approv\w+|"
                           r"announces?|announced|notif\w+|reduce[sd]?|revise[sd]?|extends?|withdraw\w*|suspend\w*|launch\w*|mandat\w*|"
                           r"restrict\w*|curbs?|sanctions?|tariffs?|clears?|keeps?|holds?)\b", re.I)
POLICY_OFFICIAL = re.compile(r"\b(Cabinet|RBI|Reserve Bank|SEBI|Finance Ministry|Ministry of|CBIC|CBDT|GST Council|DGFT|Centre|government|govt|"
                             r"PMO|Parliament|IRDAI|TRAI|OPEC\+?|White House|Treasury|Fed)\b", re.I)
POLICY_MOVE = re.compile(r"\b(record|all-time|plunge\w*|crash\w*|surge\w*|soar\w*|spik\w*|skyrocket\w*|tumbl\w*|slump\w*)\b", re.I)
POLICY_EXCL = re.compile(r"stocks? to (?:watch|buy)|target price|market wrap|opening bell|closing bell|\bQ[1-4]\b|\bIPL\b|"
                         r"economists? (?:expect|see)|\bpoll\b|\bmay\b|\blikely\b|\bcould\b|\bhopes?\b|\bwhat to expect", re.I)


def policy_check(head, cfg):
    """A MAJOR policy / macro headline (govt or regulator action, big crude/gold move, sanctions...) or None.
    Returns {"topic", "sectors"}. Whether several outlets carry it is checked later (cluster_policy)."""
    pc = cfg.get("policy", {})
    if NOT_NEWS.search(head) or OPINION_EXCL.search(head) or POLICY_EXCL.search(head):
        return None
    hits = [(n, sec) for n, rx, sec in POLICY_TOPICS if rx.search(head)]
    if not hits:
        return None
    action, official = POLICY_ACTION.search(head), POLICY_OFFICIAL.search(head)
    pcts = [float(x) for x in re.findall(r"(\d+(?:\.\d+)?)\s?%", head)]
    move = bool(POLICY_MOVE.search(head)) or bool(pcts and max(pcts) >= pc.get("min_move_pct", 3))
    price_topic = hits[0][0] in ("Crude oil", "Gold")
    if price_topic:
        if not (move or (official and action)):
            return None
    elif not (action and (official or move)):
        return None
    sectors = list(hits[0][1]) + [n for n, rx in _SECTOR_KW if rx.search(head)]
    sectors = list(dict.fromkeys(sectors))[:8] or ["Broad market"]
    return {"topic": hits[0][0], "sectors": sectors}


def cluster_policy(cands, cfg):
    """Group policy headlines about the same event. Only events carried by at least policy.min_sources different
    outlets are 'major' enough to alert."""
    need = cfg.get("policy", {}).get("min_sources", 2)
    clusters = []
    for c in cands:
        t = _tokens(c["head"])
        for cl in clusters:
            common = t & cl["tokens"]
            if cl["topic"] == c["topic"] and len(common) >= 2 and len(common) / len(t | cl["tokens"]) >= 0.25:
                cl["items"].append(c)
                break
        else:
            clusters.append({"topic": c["topic"], "tokens": t, "items": [c]})
    return [cl for cl in clusters if len({(i["src"] or "").lower() for i in cl["items"]}) >= need]


# ---------- digests: tenders outstanding, acquisition rumours ----------

def _gather(cfg, queries, window, fetch_tag):
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=6) as ex:
        results = list(ex.map(lambda q: fetch(fetch_tag + q, google_news_url(q, cfg, window), None, cfg), queries))
    return results


def build_tender_digest(cfg, matchers, state=None):
    """Big tenders / pending awards still open in the market, with bid end dates where they can be found."""
    from concurrent.futures import ThreadPoolExecutor
    dc = cfg.get("tender_digest", {})
    days = dc.get("lookback_days", 30)
    min_cr = dc.get("min_crore", 500)
    results = _gather(cfg, dc.get("searches", []), "%dd" % days, "Tender digest: ")
    cutoff = time.time() - days * 86400
    stories, scanned = {}, 0
    for entries in results:
        for e in entries:
            t = e.get("published_parsed")
            title = html.unescape(e.get("title", "")).strip()
            link = e.get("link", "")
            if not t or not title or not link:
                continue
            ts = calendar.timegm(t)
            if ts < cutoff:
                continue
            scanned += 1
            head, src = split_source(title)
            if is_blocked(src, link, cfg):
                continue
            oc = order_check(head, matchers, cfg)
            if not oc or oc["priority"] != "TENDER" or oc["amount"] < min_cr:
                continue
            if not oc["company"] and not is_trusted_source(src, matchers):
                continue
            key = order_story_keys(oc["company"], head, oc["amount"], "tender")[1]
            if key not in stories or ts > stories[key]["ts"]:
                stories[key] = {"head": head, "src": src or "", "link": link, "ts": ts, "amount": oc["amount"], "stage": oc["stage"]}
    if not scanned:
        raise RuntimeError("no tender headlines could be fetched")
    rows = sorted(stories.values(), key=lambda v: -v["ts"])[:40]

    def find_end(v):
        end = bid_end_date(v["head"])
        if end is None:
            try:
                url, _ = real_article_info(v["link"], published_only=True)
                end = bid_end_date(get_article_text(url or v["link"]))
            except Exception:
                end = None
        v["end"] = end
        return v

    with ThreadPoolExecutor(max_workers=4) as ex:
        rows = list(ex.map(find_end, rows))
    keep = []
    for v in rows:
        if v["end"] is not None and v["end"] < time.time() - 86400:
            continue  # bid already closed
        if v["end"] is None and v["ts"] < time.time() - dc.get("max_age_no_end_days", 21) * 86400:
            continue  # old and no closing date: probably settled
        keep.append(v)
    known = sorted([v for v in keep if v["end"] is not None], key=lambda v: v["end"])
    unknown = sorted([v for v in keep if v["end"] is None], key=lambda v: -v["ts"])
    keep = (known + unknown)[:dc.get("max_rows", 25)]
    stars = "\u2b50\ufe0f\u2b50\ufe0f\u2b50\ufe0f"
    lines = [stars + " <b>TENDERS &amp; BIDS STILL OPEN</b> " + stars,
             "<i>Big tenders / pending awards from the last %d days. Closing soonest first.</i>" % days, ""]
    if not keep:
        lines.append("No big open tender found in the last %d days." % days)
    for i, v in enumerate(keep, 1):
        lines.append("%d) <b>%s</b> - Rs %s crore\n    %s | %s | <a href=\"%s\">%s</a>" % (
            i, html.escape(v["head"][:110]), format(int(v["amount"]), ","), html.escape(end_date_line(v["end"])),
            html.escape(v["stage"]), html.escape(v["link"], quote=True), html.escape(v["src"] or "source")))
    lines += ["", stars]
    print("Tender digest: %d stories, %d open" % (len(stories), len(keep)))
    return "\n".join(lines)


def build_acq_digest(cfg, matchers, state=None):
    """Acquisition / merger rumours of the last month, one row per company."""
    dc = cfg.get("acq_digest", {})
    days = dc.get("lookback_days", 30)
    results = _gather(cfg, cfg.get("acquisition", {}).get("digest_searches", []), "%dd" % days, "Acquisition digest: ")
    cutoff = time.time() - days * 86400
    by_co, scanned = {}, 0
    for entries in results:
        for e in entries:
            t = e.get("published_parsed")
            title = html.unescape(e.get("title", "")).strip()
            if not t or not title:
                continue
            ts = calendar.timegm(t)
            if ts < cutoff:
                continue
            scanned += 1
            head, src = split_source(title)
            if is_blocked(src, e.get("link", ""), cfg) or not is_trusted_source(src, matchers):
                continue
            ac = acq_check(head, matchers, cfg)
            if not ac:
                continue
            g = by_co.setdefault(ac["companies"][0].lower(), {"name": ac["companies"][0], "rumours": [], "confirmed": []})
            (g["confirmed"] if ac["status"] == "CONFIRMED" else g["rumours"]).append((ts, head, src))
    if not scanned:
        raise RuntimeError("no acquisition headlines could be fetched")
    rows = []
    for g in by_co.values():
        if not g["rumours"]:
            continue
        latest = max(g["rumours"])
        done = any(c[0] >= latest[0] for c in g["confirmed"])
        rows.append((latest[0], g["name"], latest[1], latest[2], len(g["rumours"]), done))
    rows.sort(reverse=True)
    stars = "\u2b50\ufe0f\u2b50\ufe0f\u2b50\ufe0f"
    lines = [stars + " <b>ACQUISITION / MERGER RUMOURS - LAST %d DAYS</b> " % days + stars, ""]
    if not rows:
        lines.append("No acquisition or merger rumour about a listed company found in the last %d days." % days)
    for i, (ts, name, head, src, n, done) in enumerate(rows[:dc.get("max_rows", 30)], 1):
        ago = max(0, round((time.time() - ts) / 86400))
        lines.append("%d) <b>%s</b> - %s <i>(%s, %s%s)</i>%s%s" % (
            i, html.escape(_SUFFIX_RX.sub("", name.strip()).upper()), html.escape(head[:120]), html.escape(src or "source"),
            "today" if ago == 0 else "%d days ago" % ago, "", " [%d reports]" % n if n > 1 else "",
            " \u2705 later confirmed" if done else ""))
    lines += ["", stars]
    print("Acquisition digest: %d companies with rumours" % len(rows))
    return "\n".join(lines)


# ---------- broker digest: rank changes since the last digest ----------

_PENDING_RANKS = {}


def _ist_day():
    return time.strftime("%Y%m%d", time.gmtime(time.time() + 19800))


def previous_ranks(state):
    """{(stock_key, class): rank} from the most recent EARLIER day's digest, or {}."""
    today, days = _ist_day(), {}
    for k in state:
        if k.startswith("rk|"):
            try:
                _, d, rank, key, cls = k.split("|", 4)
                days.setdefault(d, {})[(key, cls)] = int(rank)
            except ValueError:
                continue
    prev = [d for d in days if d != today]
    return days[max(prev)] if prev else {}


def commit_ranks(state):
    """Remember today's ranks (called only after the digest was really sent). Keeps today + the previous day."""
    ranks = _PENDING_RANKS.get("ranks")
    if not ranks:
        return
    today = _ist_day()
    for k in [k for k in state if k.startswith("rk|")]:
        if k.split("|", 2)[1] == today:
            del state[k]
    days = sorted({k.split("|", 2)[1] for k in state if k.startswith("rk|")})
    for d in days[:-1]:  # keep only the latest earlier day
        for k in [k for k in state if k.startswith("rk|%s|" % d)]:
            del state[k]
    for rank, key, cls in ranks:
        state["rk|%s|%d|%s|%s" % (today, rank, key.replace("|", " "), cls)] = int(time.time())


def rank_marker(prev, key, cls, rank):
    if not prev:
        return ""
    old = prev.get((key.replace("|", " "), cls))
    if old is None:
        return "\U0001f195 "  # NEW
    if rank < old:
        return "\U0001f4c8<b>+%d</b> " % (old - rank)
    if rank > old:
        return "\U0001f4c9<b>-%d</b> " % (rank - old)
    return ""



def run_daily_digests(cfg, state, state_path, matchers, chats, token, dry):
    """The 9 pm IST messages, sent ONLY to the DAILY group: broker consensus, big orders, open tenders, acquisition
    rumours. Returns True if any was due this run."""
    manual = "--digest" in sys.argv
    jobs = [("digest", "digest", build_digest), ("orders_digest", "odigest", build_orders_digest),
            ("tender_digest", "tdigest", build_tender_digest), ("acq_digest", "adigest", build_acq_digest)]
    due = [(sec, pre, bld, digest_flag(cfg, state, sec, pre) or ("%s|manual" % pre if manual else None)) for sec, pre, bld in jobs]
    due = [d for d in due if d[3]]
    if not due:
        return False
    chat = chats.get("DAILY")
    for section, prefix, builder, flag in due:
        if not dry and not chat:  # never fall back to another group
            print("  [WARN] %s not sent: DAILY group not found. Add the bot to it and send /start there." % section)
            continue
        try:
            text = builder(cfg, matchers, state)
            if dry:
                print("\n" + text + "\n")
            elif token and chat:
                send_long(token, chat, text)
                if not flag.endswith("|manual"):
                    if section == "digest":
                        commit_ranks(state)
                    state[flag] = int(time.time())
                    save_state(state_path, state)  # saved now so a crash later cannot cause a second message
        except Exception as e:
            print("  [WARN] %s failed: %s" % (section, e))
    return True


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
    order_max_h = order_max_hours(cfg)
    state_path = os.path.join(HERE, st["state_file"])
    state = load_state(state_path)

    token = os.environ.get("TELEGRAM_BOT_TOKEN")
    chats = {"URGENT": os.environ.get("TELEGRAM_CHAT_ID_URGENT"),
             "HIGH": os.environ.get("TELEGRAM_CHAT_ID_HIGH") or os.environ.get("TELEGRAM_CHAT_ID_OTHER"),
             "MEDIUM": os.environ.get("TELEGRAM_CHAT_ID_OTHER"),
             "ORDER": os.environ.get("TELEGRAM_CHAT_ID_ORDERS"),
             "BUDGET": os.environ.get("TELEGRAM_CHAT_ID_ORDERS"),
             "LOW": os.environ.get("TELEGRAM_CHAT_ID_OTHER")}
    if not dry and not (token and all(chats[k] for k in ("URGENT", "HIGH", "MEDIUM"))):
        sys.exit("Missing TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID_URGENT / TELEGRAM_CHAT_ID_OTHER")

    known_before = {k for k in state if k.startswith("chat|")}
    groups = resolve_groups(token, state, cfg, dry)
    chats.update({k: groups.get(k) for k in ("TENDER", "ACQ", "POLICY", "DAILY")})
    chats["BUDGET"] = chats.get("TENDER")  # government budgets / scheme approvals go to TENDER PIPELINE (not ORDERS)
    names = {"TENDER": cfg.get("tender_group_title", "TENDER PIPELINE"), "ACQ": cfg.get("acquisition_group_title", "ACQUISITION"),
             "POLICY": cfg.get("policy_group_title", "POLICY"), "DAILY": cfg.get("daily_group_title", "DAILY")}
    print("Telegram groups found: %s | NOT found (add the bot, send /start): %s" % (
        ", ".join(names[k] for k in groups) or "none", ", ".join(names[k] for k in names if k not in groups) or "none"))
    if not dry and token:
        slug_of = {v: k for k, v in GROUP_SLUGS.items()}
        for sk in set(k for k in state if k.startswith("chat|")) - known_before:  # newly found group: say hello once
            _, slug, cid = sk.split("|", 2)
            try:
                send_telegram(token, cid, "\u2705 <b>%s</b> group connected. Alerts will appear here." % html.escape(names[slug_of[slug]]))
            except Exception as e:
                print("  [WARN] could not greet group %s: %s" % (slug, e))
    tender_h = cfg.get("tender", {}).get("max_age_minutes", 180) / 60.0
    acq_max_h = cfg.get("acquisition", {}).get("max_age_hours", 4)
    pol_max_h = cfg.get("policy", {}).get("max_age_hours", 4)
    pol_cands = []

    # Daily 9 pm IST messages: run first so they arrive right after the hour.
    if run_daily_digests(cfg, state, state_path, matchers, chats, token, dry):
        return  # the 9 pm run only sends the two daily messages; the normal scan resumes on the next 5-minute run

    found, seen_now = [], set()
    sources = build_sources(cfg)
    print("Checking %d sources..." % len(sources))
    for name, url, fb, trusted in sources:
        entries = fetch(name, url, fb, cfg)
        print("  %-45s %3d entries" % (name, len(entries)))
        for e in entries:
            title = html.unescape(e.get("title", "")).strip()
            link = e.get("link", "")
            if not title or not link:
                continue
            age_h = entry_age_hours(e)
            if trading_hours(age_h) > st["max_age_hours"]:
                continue
            key = dedupe_key(title)
            lkey = link_key(link)
            if key in state or key in seen_now or lkey in state or lkey in seen_now:
                continue
            head, src = split_source(title)
            oc = order_check(head, matchers, cfg)
            trusted_src = bool(trusted or is_trusted_source(src, matchers))
            if oc and is_blocked(src or name, link, cfg):
                continue  # re-publisher of old filings (orders.blocked_sources)
            if (oc and oc["priority"] in ("ORDER", "TENDER") and not oc["company"]
                    and cfg.get("orders", {}).get("unidentified_needs_trusted", True) and not trusted_src):
                continue  # company not recognised: only believe it if a trusted outlet reports it
            lim = tender_h if (oc and oc["priority"] == "TENDER") else order_max_h
            if oc and age_h > lim:
                continue  # orders / tenders must be brand new
            acq = None
            if oc:
                res = (oc["priority"], None, oc["company"])
            else:
                res = classify(title, matchers, trusted, src)
                if not (res and res[0] in ("URGENT", "HIGH")):  # your priority stocks keep their own groups
                    acq = acq_check(head, matchers, cfg)
                    if acq and (not trusted_src or age_h > acq_max_h or is_blocked(src or name, link, cfg)):
                        acq = None
                if acq:
                    res = ("ACQ", None, acq["companies"][0])
                elif not res or res[0] not in st.get("send_priorities", ["URGENT", "HIGH", "MEDIUM", "LOW"]):
                    pc = policy_check(head, cfg)
                    if pc and trusted_src and age_h <= pol_max_h and not is_blocked(src or name, link, cfg):
                        pol_cands.append({"head": head, "src": src or name, "link": link, "age_h": age_h, "topic": pc["topic"],
                                          "sectors": pc["sectors"], "key": key, "lkey": lkey, "google": not trusted})
                    continue
            priority, broker, company = res
            fchecks = []
            if oc and oc["priority"] in ("ORDER", "TENDER"):  # same company + similar size = same story, whoever words it
                fchecks, fkey = order_story_keys(company, head, oc["amount"], oc["priority"].lower())
            elif oc:  # budget: same rupee figure = same story
                fkey = "f" + hashlib.sha1(("budget|%d" % int(oc["amount"])).encode()).hexdigest()[:16]
            elif acq:  # same company + same status (rumour / confirmed) = same story
                fkey = "f" + hashlib.sha1(("acq|%s|%s" % (acq["companies"][0].lower(), acq["status"])).encode()).hexdigest()[:16]
                fchecks = [fkey]
            else:
                fkey = story_key(head, company, broker)
            if fchecks:
                if any(recently_seen(state, k, 14) or k in seen_now for k in fchecks):
                    continue
            elif fkey and (fkey in state or fkey in seen_now):
                continue
            seen_now.add(key)
            seen_now.add(lkey)
            if fkey:
                seen_now.add(fkey)
            alert = {"google": not trusted, "key": key, "lkey": lkey, "fkey": fkey, "priority": priority, "headline": head,
                     "brokerage": broker, "company": company, "source": src or name.replace("Google News: ", "Google News ("),
                     "link": link, "order": oc, "age_h": age_h, "max_h": lim if oc else (acq_max_h if acq else st["max_age_hours"])}
            if acq:
                extra = ["Status: " + {"RUMOUR": "Rumour / unconfirmed", "CONFIRMED": "Confirmed / announced", "NEWS": "Deal news"}[acq["status"]],
                         "Companies: " + ", ".join(acq["companies"])]
                if acq["amount"]:
                    extra.append("Deal size: Rs %s crore" % format(int(acq["amount"]), ","))
                alert.update(label="ACQUISITION - " + acq["status"], extra=extra)
            found.append(alert)

    for cl in cluster_policy(pol_cands, cfg):  # major policy / macro events carried by several outlets
        rep = cl["items"][0]
        fkey = "f" + hashlib.sha1(("policy|%s|%d" % (cl["topic"], int(time.time() // (12 * 3600)))).encode()).hexdigest()[:16]
        if fkey in state or fkey in seen_now:
            continue
        seen_now.add(fkey)
        outlets = sorted({i["src"] for i in cl["items"] if i["src"]})
        sectors = list(dict.fromkeys(x for i in cl["items"] for x in i["sectors"]))[:8]
        found.append({"google": rep["google"], "key": rep["key"], "lkey": rep["lkey"], "fkey": fkey, "priority": "POLICY",
                      "label": "POLICY ALERT", "headline": rep["head"], "brokerage": None, "company": None, "source": rep["src"],
                      "link": rep["link"], "order": None, "age_h": rep["age_h"], "max_h": pol_max_h,
                      "also": [(i["key"], i["lkey"]) for i in cl["items"]],
                      "extra": ["Topic: " + cl["topic"], "Sectors that could be affected: " + ", ".join(sectors),
                                "Reported by %d outlets: %s" % (len(outlets), ", ".join(outlets[:4]))]})

    order = {"URGENT": 0, "ORDER": 1, "BUDGET": 1, "TENDER": 1, "ACQ": 2, "POLICY": 2, "HIGH": 2, "MEDIUM": 3, "LOW": 4}
    found.sort(key=lambda a: order[a["priority"]])
    print("New relevant headlines: %d" % len(found))

    sent = 0
    lookups = 0
    rev_lookups = 0
    for a in found:
        if not dry and not chats.get(a["priority"]):
            continue  # no chat configured for this type yet (e.g. Orders group not set up): wait, don't mark as seen
        if sent >= st["max_alerts_per_run"]:
            print("Alert cap reached; the rest will be sent next run.")
            break
        if a.get("google") and lookups < 40:
            lookups += 1
            url, ts = real_article_info(a["link"], published_only=bool(a.get("order") or a.get("label")))
            if url:
                a["link"] = url  # send the direct article link instead of the Google redirect
            if ts:
                a["age_h"] = (time.time() - ts) / 3600
            if ts and (time.time() - ts) / 3600 > a["max_h"]:
                print("  [SKIP old article, %.1f h] %s" % ((time.time() - ts) / 3600, a["headline"][:80]))
                if not dry:
                    state[a["key"]] = state[a["lkey"]] = int(time.time())
                    if a.get("fkey"):
                        state[a["fkey"]] = int(time.time())
                continue
        if a.get("order") and is_blocked(a["source"], a["link"], cfg):
            print("  [SKIP blocked source] %s" % a["headline"][:80])
            if not dry:
                mark_skipped(state, a)
            continue
        if a.get("order"):
            o = a["order"]
            extra = []
            fs, reports = first_seen_info(o["company"], a["headline"], o["amount"], cfg)
            if fs is not None and fs > a["max_h"]:
                print("  [SKIP old order story, first reported %.0f h ago] %s" % (fs, a["headline"][:80]))
                if not dry:
                    state[a["key"]] = state[a["lkey"]] = int(time.time())
                    if a.get("fkey"):
                        state[a["fkey"]] = int(time.time())
                continue
            if a["priority"] == "BUDGET":
                extra.append("Budget size: Rs %s crore" % format(int(o["amount"]), ","))
            else:
                extra.append("Type: %s" % o["stage"])
                lab = "Tender size" if a["priority"] == "TENDER" else "Order size"
                rev, fy = (last_fy_revenue(o["symbol"]) if rev_lookups < 25 else (None, None))
                rev_lookups += 1
                fb = cfg.get("orders", {}).get("fallback_min_crore", 500)
                if rev:
                    pct = o["amount"] / rev * 100
                    if pct < 5:
                        print("  [SKIP order below 5%% of revenue: %.1f%%] %s" % (pct, a["headline"][:80]))
                        if not dry:
                            state[a["key"]] = state[a["lkey"]] = int(time.time())
                            if a.get("fkey"):
                                state[a["fkey"]] = int(time.time())
                        continue
                    extra.append("%s: Rs %s crore (about %.1f%% of %s revenue, Rs %s crore)" % (
                        lab, format(int(o["amount"]), ","), pct, fy, format(int(rev), ",")))
                else:
                    if o["amount"] < fb:
                        print("  [SKIP order below Rs %d crore, revenue unknown] %s" % (fb, a["headline"][:80]))
                        if not dry:
                            state[a["key"]] = state[a["lkey"]] = int(time.time())
                            if a.get("fkey"):
                                state[a["fkey"]] = int(time.time())
                        continue
                    extra.append("%s: Rs %s crore (revenue not checked)" % (lab, format(int(o["amount"]), ",")))
            if cfg.get("orders", {}).get("verify_check", True):
                ok, why = verify_order(a, reports, cfg, cfg.get("tender", {}).get("first_report_grace_minutes", 180)
                                       if a["priority"] == "TENDER" else None)
                if not ok:
                    print("  [SKIP verify check - %s] %s" % (why, a["headline"][:80]))
                    if not dry:
                        state[a["key"]] = state[a["lkey"]] = int(time.time())
                        if a.get("fkey"):
                            state[a["fkey"]] = int(time.time())
                    continue
                extra.append("Check: announcement + first report \u2705")
            if a["priority"] == "TENDER":
                end = tender_end_date(a["headline"], a["link"])
                if end is not None and end < time.time() - 86400:
                    print("  [SKIP tender already closed] %s" % a["headline"][:80])
                    if not dry:
                        mark_skipped(state, a)
                    continue
                extra.append(end_date_line(end))
            if a["priority"] == "BUDGET" and cfg.get("orders", {}).get("follow_up_note", True):
                fu = follow_up_note(a["headline"], cfg)
                if fu:
                    extra.append(fu)
            a["extra"] = extra
        if dry:
            print("\n[%s] %s\n   %s\n   broker=%s company=%s source=%s\n   %s" % (
                a["priority"], a["headline"], " | ".join(a.get("extra", [])), a["brokerage"], a["company"], a["source"], a["link"]))
        else:
            try:
                send_telegram(token, chats[a["priority"]], format_message(a))
            except Exception as e:
                print("  [WARN] send failed, will retry next run: %s" % e)
                continue
            state[a["key"]] = state[a["lkey"]] = int(time.time())
            if a.get("fkey"):
                state[a["fkey"]] = int(time.time())
            for k2, l2 in a.get("also", []):
                state[k2] = state[l2] = int(time.time())
            time.sleep(3.5)  # groups allow ~20 messages/minute
        sent += 1

    if not dry:
        save_state(state_path, state)
    print("Done. %s %d alert(s)." % ("Would send" if dry else "Sent", sent))


if __name__ == "__main__":
    main()
