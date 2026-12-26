"""mk_spec57b.py - LC57b spec: LC57a repaired.

Kernel on LC57a_fullBSD_Q.lean:8102:75: "Unknown constant ...Modular.FrickeTheory.assembled". That constant lives in
Proofs/ExponentialAndCurvePeriods.lean, which is not compiled in the private tree. Its own definition is one line,
FrickeTheory.assemblyStep applied to QGalois.assembled (Proofs/PeriodComparisonEstimates, imported by the head) and
Weight.Theory.assembled (already used by the head); that line is used here.
usage: python -u LC/mk_spec57b.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec57 as m  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
BAD = "  haveI : " + m.M + "FrickeTheory := " + m.M + "FrickeTheory.assembled\n"
GOOD = ("  haveI : " + m.M + "FrickeTheory :=\n"
        "    @" + m.M + "FrickeTheory.assemblyStep\n"
        "      (@" + m.T + "MixedTate.Elliptic.QGalois.assembled)\n"
        "      (@" + m.M + "Weight.Theory.assembled)\n")


def main() -> int:
    if m.THM.count(BAD) != 1:
        raise SystemExit("REFUSED: the line to repair is not there exactly once")
    fr = io.open(os.path.join(HERE, "LCFricke1.lean"), encoding="utf-8").read()
    fr = "".join(l for l in fr.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    spec = {"tag": "LC57b (cowboy ride volley 14, repair of LC57a; fire with: bash LC/lc_fire.sh --priv "
                   "LC57b_fullBSD_Q.lean): L(E,1) = (1 + w) * sum (a_d/d) exp(-2 pi d / sqrt N), w the Fricke sign.",
            "edits": [{"old": m.A0, "new": fr.strip("\n") + "\n\n" + m.A0},
                      {"old": m.A4, "new": m.THM.replace(BAD, GOOD) + m.A4}]}
    out = os.path.join(HERE, "spec_LC57b.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
