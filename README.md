# Indian Stock Brokerage News Alert Bot

Checks market RSS feeds (ET Markets, Moneycontrol, Business Standard, LiveMint) and Google News
searches for brokerage calls every 5 minutes, then sends new headlines to Telegram. Free: Python +
GitHub Actions + Telegram.

| Priority | Trigger | Telegram chat |
|---|---|---|
| 🚨 URGENT | Any news on your priority stocks | `TELEGRAM_CHAT_ID_URGENT` |
| 🛡️ MEDIUM | Defence-sector news | `TELEGRAM_CHAT_ID_OTHER` |
| 📌 LOW | Brokerage name + Buy/Sell/Target/Upgrade/... | `TELEGRAM_CHAT_ID_OTHER` |

## Setup checklist (about 10 minutes)

**1. Create the Telegram bot**
- In Telegram, open `@BotFather` → send `/newbot` → follow the prompts → copy the **bot token**.

**2. Create two chats** (or use one chat for both if you prefer)
- Make two groups, e.g. "Stock URGENT" and "Stock Other". Add your bot to both (Add member → search the bot's username).
- Send any message in each group.
- Open `https://api.telegram.org/bot<YOUR_TOKEN>/getUpdates` in a browser. Find `"chat":{"id":-100...}` for each group. Those are your **chat IDs** (group IDs are negative).
- Tip: if `getUpdates` is empty, send another message in the group and refresh.

**3. Put the code on GitHub**
- Create a new GitHub repository (private is fine) and push this folder to it.

**4. Add GitHub Secrets**
- Repo → Settings → Secrets and variables → Actions → New repository secret. Add three:
  - `TELEGRAM_BOT_TOKEN`
  - `TELEGRAM_CHAT_ID_URGENT`
  - `TELEGRAM_CHAT_ID_OTHER`

**5. Allow the workflow to save its memory**
- Repo → Settings → Actions → General → Workflow permissions → **Read and write permissions** → Save.

**6. Start it**
- Repo → Actions tab → "Stock Alerts" → **Run workflow**. Alerts should arrive in Telegram within a minute.
  After that it runs automatically every 5 minutes.

## How duplicate prevention persists between runs

GitHub Actions runners are wiped after every run, so the bot saves `sent_headlines.json` and the workflow
**commits it back to the repo** when it changes (commit message has `[skip ci]`). This is the simplest
free and reliable option (the Actions cache can be evicted; artifacts are awkward to read back).
Downside: a few small bot commits appear in your history.

## Editing what is watched

Everything is in `config.yaml` — no code changes needed:
- `priority_stocks` — names and aliases (HAL is case-sensitive and has an `exclude` list to avoid Halliburton etc.)
- `brokerages` — add a line to monitor another brokerage
- `recommendation_keywords`, `defence_keywords`, `feeds`
- `max_age_hours` (ignore old headlines) and `max_alerts_per_run` (flood protection)

## Test locally

```bash
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
.venv/bin/python main.py --dry-run      # prints alerts, sends nothing, saves nothing
```

To send for real locally, set the three env vars first.

## Notes

- GitHub's 5-minute schedule is "best effort"; runs can be delayed by several minutes.
- GitHub disables scheduled workflows after 60 days of no repo activity on *public* repos; the bot's own commits normally count as activity.
- If a site (Moneycontrol, Business Standard) blocks GitHub's servers, the bot automatically falls back to a Google News search for that site.
- Brokerage searches can include non-Indian stocks (e.g. Goldman on a Hong Kong stock). Narrow by removing brokerages or adding terms to `recommendation_keywords`.
- Headline-only matching: a brokerage call is detected only if the headline itself names the brokerage and a keyword.
- Not investment advice; alerts are just headlines.
