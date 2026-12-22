"""LANE MAP - which lane lemma closes which remaining classical piece, and is it compiling? (/kbk process 12-21 set 2 r1)

One call:
  - every top-level declaration of graph/topo_lane.lean with its line range and its TRUE error count from logs/topo_lane.log
    (tagged errors `error(lean.x):` included; a declaration with only "don't know how to synthesize placeholder" errors is
    flagged CASCADE - Lean hides those while the declaration has another error)
  - the bad-prime finiteness pieces (quotient_finite_of_isOpen needs: topology, compact, separately continuous +, E0 open)
    each mapped to the lane lemma that supplies it, with that lemma's status
  - which of those pieces are still named holes in the parent's newest shot

    python graph/lane_map.py [--shot RS44d]          selftest: --selftest
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ERR = re.compile(r"topo_lane\.lean:(\d+):\d+: error(?:\([^)]*\))?: ?([^\n]*)")
DECL = re.compile(r"^(?:noncomputable\s+)?(lemma|theorem|def|abbrev|instance)\s+([A-Za-z_][\w']*)", re.M)

# piece of the finiteness argument -> (lane lemma(s) that supply it, parent hole name(s) it closes)
PIECES = [
    ("topology on E(K_v)", ["intTop"], ["Q4a_topology"]),
    ("compactness of E(K_v)", ["compactSpace_intTop", "compactSpace_SR"], ["Q4a_compact"]),
    ("compactness of Z_v (instance)", [], ["Q4a_Zp_compact"]),
    ("Hausdorff", ["t2Space_intTop"], []),
    ("translation continuous (sep. continuous +)", ["continuous_shiftPts", "intTop_eq_projTop"], ["Q4a_sep_continuous_add"]),
    ("E0 open", ["isOpen_E0_intTop"], ["Q4a_E0_open"]),
]


def decls(src):
    lines = src.splitlines()
    starts = [(m.group(2), src.count("\n", 0, m.start()) + 1) for m in DECL.finditer(src)]
    out = []
    for i, (name, a) in enumerate(starts):
        b = starts[i + 1][1] - 1 if i + 1 < len(starts) else len(lines)
        out.append((name, a, b))
    return out


def status(src, log):
    errs = [(int(n), m) for n, m in ERR.findall(log)]
    res = {}
    for name, a, b in decls(src):
        mine = [m for n, m in errs if a <= n <= b]
        cascade = bool(mine) and all("synthesize placeholder" in m for m in mine)
        res[name] = {"lines": (a, b), "errors": len(mine), "cascade": cascade,
                     "first": (mine[0][:90] if mine else "")}
    return res


def parent_holes(shot):
    p = os.path.join(ROOT, "logs", shot + "_fullBSD_Q.log")
    if not os.path.exists(p):
        return set()
    return {c.rstrip("'") for c in re.findall(r"(?m)^case ([A-Za-z]\w*'?)", open(p, encoding="utf-8", errors="replace").read())}


def newest_shot():
    logs = [f for f in os.listdir(os.path.join(ROOT, "logs")) if re.match(r"RS\d+[a-z]?_fullBSD_Q\.log$", f)]
    logs.sort(key=lambda f: os.path.getmtime(os.path.join(ROOT, "logs", f)))
    return logs[-1][: -len("_fullBSD_Q.log")] if logs else None


def report(st, holes, shot):
    total = sum(v["errors"] for v in st.values())
    print(f"LANE MAP: topo_lane.lean {len(st)} declarations, {total} true errors; parent shot {shot}: holes {sorted(holes)}")
    for name, v in st.items():
        if v["errors"]:
            tag = "CASCADE (hidden while another error stood)" if v["cascade"] else v["first"]
            print(f"  {name:<34} L{v['lines'][0]}-{v['lines'][1]}  {v['errors']:>3} err  {tag}")
    print("PIECES of the bad-prime finiteness (quotient_finite_of_isOpen):")
    for piece, lemmas, hole_names in PIECES:
        lane = ", ".join(f"{l}={'OK' if st.get(l, {}).get('errors', 1) == 0 else str(st.get(l, {}).get('errors', 'MISSING')) + ' err'}"
                         for l in lemmas) or "NO LANE LEMMA"
        open_in = [h for h in hole_names if h in holes]
        print(f"  {piece:<44} lane: {lane:<52} parent hole open: {open_in or '-'}")


def selftest():
    src = "lemma a : True := by\n  trivial\nlemma b : True := by\n  bad\n  bad2\ndef c := 1\n"
    log = ("x/topo_lane.lean:4:2: error: unknown\nx/topo_lane.lean:5:2: error(lean.unknownIdentifier): Unknown\n"
           "x/topo_lane.lean:6:0: error: don't know how to synthesize placeholder\n")
    st = status(src, log)
    assert st["a"]["errors"] == 0 and st["b"]["errors"] == 2 and not st["b"]["cascade"], st
    assert st["c"]["errors"] == 1 and st["c"]["cascade"], st          # placeholder-only = cascade
    print("selftest 2/2")
    return True


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    if "--selftest" in sys.argv:
        sys.exit(0 if selftest() else 1)
    shot = sys.argv[sys.argv.index("--shot") + 1] if "--shot" in sys.argv else newest_shot()
    src = open(os.path.join(HERE, "topo_lane.lean"), encoding="utf-8").read()
    log = open(os.path.join(ROOT, "logs", "topo_lane.log"), encoding="utf-8", errors="replace").read()
    report(status(src, log), parent_holes(shot), shot)
