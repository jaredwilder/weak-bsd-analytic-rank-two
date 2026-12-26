"""mk_spec26.py - LC26a/b/c specs = LC25a/b/c specs with the DIRECT public imports a Lean module needs.
LC25a/b/c imported only Proofs.JointPeriods; a module sees just what is publicly imported, so `Adapted`,
`packetMatches` and `AGp.ExpTheory.assembled` were unknown there (kernel: LC25b_fullBSD_Q.lean:6383:2, 6388:82,
6407:13). The LC25 files and specs are kept as they are.   usage: python -u LC/mk_spec26.py"""
import io, json, os

T = "OAI.NumberTheory.Transcendence."
IMPORTS = [T + "Proofs.JointPeriods", T + "Proofs.PeriodsAndApproximation", T + "MixedTate.Twists.Proof",
           T + "MixedTate.Twists.Symbols"]
here = os.path.dirname(os.path.abspath(__file__))
for s in "abc":
    spec = json.load(io.open(os.path.join(here, "spec_LC25%s.json" % s), encoding="utf-8"))
    spec["tag"] = spec["tag"].replace("LC25" + s, "LC26" + s)
    spec["imports"] = IMPORTS
    out = os.path.join(here, "spec_LC26%s.json" % s)
    if os.path.exists(out):
        raise SystemExit("REFUSED: %s exists" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out), len(spec["imports"]), "imports")
