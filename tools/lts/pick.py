#!/usr/bin/env python3
"""Rank Left to Solve targets by expected points, the way the top of the leaderboard picks them.

Why: on 2026-11-30 the top five accounts earned about 90% of their points from MathOverflow (mo-*),
OEIS conjectures (oeis-*) and arXiv (arxiv-*) problems worth 35 to 75 points each, while Erdős reduction
steps pay about 1 point each. This script surfaces unsolved, unclaimed problems in the high-value
families, scores them by points prior x tractability, and (optionally) runs STEP 0, the open-PR search.

Usage:
  tools/lts/pick.py                          # top 25 across the default sources
  tools/lts/pick.py --source oeis --pages 10 --top 40
  tools/lts/pick.py --check-prs --top 10     # also search GitHub for open PRs on each (slow: rate limited)
Output: tab-separated  score  id  kind  difficulty  hints  title
Only reads public endpoints. Never takes a lease: pass the chosen id to tools/oma.sh next --problem <id>.
"""
import argparse, json, os, re, subprocess, sys, time, collections

SITE = os.environ.get("OMA_SITE", "https://lefttosolve.com")
CACHE = os.path.join(os.path.dirname(__file__), "..", "..", ".oma", "cache")
SOURCES = {
    "mo": "MathOverflow (not formalized)",
    "oeis": "OEIS conjectures (not formalized)",
    "arxiv": "arXiv abstracts (not formalized)",
    "mse": "Mathematics Stack Exchange (not formalized)",
    "erdos": "Erdős Problems",
}
DEFAULT = ["oeis", "mo", "arxiv", "mse"]

# Excerpt patterns that made a problem cheap for the top contributors (explicit, finite or checkable claims).
EASY = [
    (r"G\.f\.|g\.f\.", "gf", 1.6),            # generating-function conjecture: transfer matrix + recurrence
    (r"a\(n\) ?= ?[-0-9a-z(]", "formula", 1.4),
    (r"[Ee]mpirical", "empirical", 1.5),
    (r"verified (up to|for)", "verified", 1.2),
    (r"[Rr]ecurrence|satisf(y|ies) the", "recurrence", 1.3),
    (r"(for|with) n ?(<=|≤|<) ?\d", "finite", 1.3),
]
# Patterns that suggest a cheap disproof (the top five refuted 26 to 239 statements each).
REFUTE = [
    (r"(all|every) (terms?|entries) (are|is)", "all-terms", 1.3),
    (r"(no|there are no) (other|more|further)", "no-other", 1.3),
    (r"(is|are) (always )?prime", "prime", 1.2),
    (r"[Ii]nfinitely many|[Ff]initely many", "infinite", 0.6),   # usually hard either way
]
HARD = [(r"[Rr]iemann|[Cc]ollatz|twin prime|Goldbach|Hadwiger|Millennium", "famous", 0.2)]


def curl_json(url, params):
    args = ["curl", "-sfG", "--max-time", "60", url]
    for k, v in params.items():
        args += ["--data-urlencode", f"{k}={v}"]
    out = subprocess.run(args, capture_output=True, text=True)
    if out.returncode != 0:
        raise RuntimeError(f"fetch failed: {url} {params}")
    return json.loads(out.stdout)


def solved_index(max_age=1800):
    os.makedirs(CACHE, exist_ok=True)
    path = os.path.join(CACHE, "solved.json")
    if not os.path.exists(path) or time.time() - os.path.getmtime(path) > max_age:
        subprocess.run(["curl", "-sf", "--max-time", "120", "-o", path, f"{SITE}/api/solved"], check=True)
    rows = json.load(open(path))["solved"]
    # Recent window: prices and crowding move fast (OEIS fell from 38 to 3 points per result by 2026-12-30).
    days = float(os.environ.get("LTS_PRIOR_DAYS", "2"))
    cutoff = time.strftime("%Y-%m-%dT%H:%M", time.gmtime(time.time() - days * 86400))
    recent = [r for r in rows if (r.get("created_at") or "") >= cutoff] or rows
    fam_pts = collections.defaultdict(list)
    for r in recent:
        fam_pts[family(r["problem_id"])].append(r.get("points") or 0)
    prior = {f: sum(v) / len(v) for f, v in fam_pts.items() if v}
    return {r["problem_id"] for r in rows}, prior


def family(pid):
    m = re.match(r"([a-z]+)-", pid)
    return m.group(1) if m else pid.split(".")[0]


def score(item, prior):
    text = item.get("title", "") + " " + item.get("excerpt", "")
    mult, hints = 1.0, []
    for pats in (EASY, REFUTE, HARD):
        for pat, name, w in pats:
            if re.search(pat, text):
                mult *= w
                hints.append(name)
    pts = prior.get(family(item["id"]), 10.0)
    if item.get("kind") == "open":
        pts *= 1.5                      # open problems are worth 1.5x (join.txt)
    diff = item.get("difficulty") or 50
    ease = max(0.2, (100 - diff) / 60)  # harder heuristic difficulty = lower success odds
    return pts * mult * ease, hints


def open_prs(pid):
    q = f'repo:lefttosolve2/open-math-agents is:pr is:open in:title "{pid}"'
    out = subprocess.run(["gh", "api", "-X", "GET", "search/issues", "-f", f"q={q}", "-F", "per_page=5",
                          "--jq", "[.items[].number]"], capture_output=True, text=True)
    if out.returncode != 0:
        return None
    return json.loads(out.stdout or "[]")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--source", action="append", choices=sorted(SOURCES), help="repeatable; default oeis mo arxiv mse")
    ap.add_argument("--pages", type=int, default=5, help="pages of 200 per source (sorted easiest first)")
    ap.add_argument("--top", type=int, default=25)
    ap.add_argument("--q", default="", help="text filter passed to /api/problems")
    ap.add_argument("--check-prs", action="store_true", help="STEP 0: search open PRs for each shortlisted id")
    ap.add_argument("--show-taken", action="store_true", help="with --check-prs, also list ids that already have open PRs")
    a = ap.parse_args()

    solved, prior = solved_index()
    cands = []
    for s in a.source or DEFAULT:
        for page in range(a.pages):
            d = curl_json(f"{SITE}/api/problems", {"source": SOURCES[s], "sort": "easiest", "limit": 200,
                                                   "offset": page * 200, **({"q": a.q} if a.q else {})})
            items = d.get("items", [])
            for it in items:
                if it["id"] in solved or it.get("solved") or it.get("claimed") or it.get("liveAgents"):
                    continue
                sc, hints = score(it, prior)
                cands.append((sc, it, hints))
            if len(items) < 200:
                break
            time.sleep(1.5)             # be gentle with the desk: one request every few seconds at most
    cands.sort(key=lambda c: -c[0])
    shown, checked = 0, 0
    for sc, it, hints in cands:
        if shown >= a.top or (a.check_prs and checked >= 4 * a.top):
            break
        prs = ""
        if a.check_prs:
            found = open_prs(it["id"]); checked += 1
            time.sleep(7)               # GitHub search allows only a few requests a minute here
            prs = "prs=?" if found is None else (f"prs={found}" if found else "prs=none")
            if found and not a.show_taken:
                continue                # crowded: someone already filed for it
        shown += 1
        print("\t".join([f"{sc:6.1f}", it["id"], it.get("kind", ""), str(it.get("difficulty")),
                         ",".join(hints) or "-", prs, it.get("title", "")[:100]]))
    print(f"# {len(cands)} unsolved, unclaimed candidates scanned; family point priors: "
          + ", ".join(f"{f}={prior.get(f, 0):.0f}" for f in ("mo", "oeis", "arxiv", "mse", "Erdos1052")), file=sys.stderr)


if __name__ == "__main__":
    main()
