"""full_proof_distance.py - how far is THE FULL PROOF of fullBSD_Q, from the parent's newest REAL fire, in one call.

Prints: the newest fire (errors, all-named?), every distinct hole with class / cost / closer (route_table.py),
the CLASSICAL distance (holes with a known proof) and the FRONTIER (open mathematics), and for every frontier hole
whether a Wilder campaign exists (house law: a mathematical wall gets a forged Wilder campaign; a round that names a
math wall does not close until a campaign slug exists).  Campaign lookup: oracle/evidence/msl-machine/campaigns/<slug>/.
Usage:  python graph/full_proof_distance.py [--json OUT]        selftest: --selftest
"""
import json, os, re, sys

G = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(G, "..", "..", "..", ".."))
CAMPAIGNS = os.path.join(ROOT, "oracle", "evidence", "msl-machine", "campaigns")
sys.path.insert(0, G)
import route_table as rt  # noqa: E402

WALL_SLUGS = {  # frontier hole prefix -> the Wilder campaign slug that must exist for it
    "GZ_on_OAI_points_r2": "wilder-bsd-rank2-twisted-height-identity",
    "M8b2c": "wilder-bsd-rank2-twisted-height-identity",
    "GZ_on_OAI_points_r3": "wilder-bsd-rank-ge3-twisted-height-identity",
    "M8b3": "wilder-bsd-rank-ge3-twisted-height-identity",
    "Q2a": "wilder-bsd-padic-archimedean-leading-term",
    "leading_ratio_rational": "wilder-bsd-rank2-twisted-height-identity",   # RS11a: rationality at every rank (r>=2 open; rank-3 campaign feeds it too)
}


def lint_ok(wp):
    import subprocess
    r = subprocess.run([sys.executable, os.path.join(ROOT, "oracle", "tools", "wilder", "wilder.py"), "lint", wp],
                       capture_output=True, text=True, encoding="utf-8", timeout=60)
    return "WILDER PROBLEM: OK" in (r.stdout or "")


def slug_for(hole):
    return next((s for p, s in WALL_SLUGS.items() if hole.startswith(p)), None)


def distance():
    tgt, tab = rt.table(os.environ.get("SHOT"))
    if not tgt:
        return None
    holes = [dict(hole=h, cls=c, file=f, cost=k, closer=cl) for h, c, f, k, cl in tab]
    for h in holes:
        if h["cls"] == "FRONTIER":
            s = slug_for(h["hole"])
            h["campaign"] = s
            h["campaign_exists"] = bool(s and (os.path.isdir(os.path.join(CAMPAIGNS, s)) or os.path.isdir(os.path.join(CAMPAIGNS, "wilder-" + s))))
            wp = os.path.join(G, "wilder", "WP-" + s[len("wilder-"):] + ".md") if s else ""
            h["wp"] = wp if wp and os.path.exists(wp) else None
            h["wp_lint"] = lint_ok(wp) if h["wp"] else False
    return dict(shot=tgt["shot"], t=tgt["t"], errors=tgt["errors"], all_named=not tgt["residual"],
                classical=[h for h in holes if h["cls"] == "CLASSIC"],
                frontier=[h for h in holes if h["cls"] == "FRONTIER"],
                unmapped=[h for h in holes if h["cls"] not in ("CLASSIC", "FRONTIER")])


def report(d):
    print(f"THE FULL PROOF from {d['shot']} ({d['t']}): {d['errors']} errors, "
          f"{'every error a named hole' if d['all_named'] else 'NON-HOLE ERRORS PRESENT'}")
    print(f"\nCLASSICAL distance (a known proof exists): {len(d['classical'])} holes")
    for h in d["classical"]:
        print(f"  {h['cost']:3s} {h['hole']:38s} <- {h['file'] or '(no file)'}")
    print(f"\nFRONTIER (open mathematics): {len(d['frontier'])} holes")
    for h in d["frontier"]:
        mark = ("campaign OPEN" if h["campaign_exists"] else
                "FORGED (WP lint OK), not opened" if h.get("wp_lint") else "NO CAMPAIGN (law: forge one)")
        print(f"  {h['hole']:38s} {mark:30s} slug {h['campaign']}")
    if d["unmapped"]:
        print(f"\nUNMAPPED: {[h['hole'] for h in d['unmapped']]}")
    missing = sorted({h["campaign"] for h in d["frontier"] if not h["campaign_exists"] and not h.get("wp_lint")})
    forged = sorted({h["campaign"] for h in d["frontier"] if not h["campaign_exists"] and h.get("wp_lint")})
    print(f"\nWALLS WITHOUT A WILDER PROBLEM: {len(missing)} {missing}")
    for f in forged:
        print(f"  OPEN WITH: python oracle/tools/wilder/wilder.py new --slug {f} --wp "
              f"oracle/evidence/solve-strongbsd-20261221/graph/wilder/WP-{f[len('wilder-'):]}.md")


def selftest():
    ok = [slug_for("GZ_on_OAI_points_r2") == "wilder-bsd-rank2-twisted-height-identity",
          slug_for("Q2a_bsd_leading_formula") == "wilder-bsd-padic-archimedean-leading-term",
          slug_for("M8a_twisted_leading_identity") is None,
          os.path.isdir(CAMPAIGNS)]
    print(f"selftest {sum(ok)}/{len(ok)}")
    return all(ok)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    if "--selftest" in sys.argv:
        sys.exit(0 if selftest() else 1)
    d = distance()
    if d:
        report(d)
        if "--json" in sys.argv:
            d["counts"] = {"frontier_open": len(d["frontier"]), "classical_open": len(d["classical"]),
                           "total_open": len(d["frontier"]) + len(d["classical"]) + len(d["unmapped"])}
            json.dump(d, open(sys.argv[sys.argv.index("--json") + 1], "w", encoding="utf-8"), ensure_ascii=False, indent=1)
