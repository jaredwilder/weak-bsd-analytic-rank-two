"""weakBSD loader: every solved step row for the BSD family from the saved site dump.
Run: python load.py
"""
import collections
import json
import pathlib

p = pathlib.Path(__file__).parent.parent / "site-20261129" / "api_solved.json"
d = json.loads(p.read_text(encoding="utf-8"))
rows = d if isinstance(d, list) else next(v for v in d.values() if isinstance(v, list))
bsd = [r for r in rows if "BSD" in (r.get("problem_id") or "")]
print(f"n_rows={len(rows)} bsd_rows={len(bsd)}")
for r in sorted(bsd, key=lambda r: r["problem_id"]):
    print(f'{r["problem_id"]:<55} {r["points"]:>3} {r["outcome"]:<5} {r["handle"]:<14} {r["pr_url"].rsplit("/", 1)[-1]}')
pts = collections.Counter()
for r in bsd:
    pts[r["handle"]] += r["points"]
print("points by handle:", dict(pts))
