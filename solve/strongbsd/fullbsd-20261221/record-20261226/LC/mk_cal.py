"""Build LC/LCLib_cal.lean = LC/LCLib_ratio.lean + LC/LCLib_cal_part.lean (step 21).

The ratio file stays as it is. The calibration part is appended after its closing `end`, and the
imports the part needs are added under the ratio file's own import line.

    python -u LC/mk_cal.py            # writes LC/LCLib_cal.lean (refuses to overwrite unless --force)
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXTRA_IMPORTS = [
    "OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticCohomologyComparison",
    "OAI.NumberTheory.Transcendence.MixedTate.Twists.Adapted",
    "OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull",
]


def main() -> int:
    out = HERE / "LCLib_cal.lean"
    if out.exists() and "--force" not in sys.argv:
        print(f"REFUSED: {out.name} exists (pass --force to rebuild it from its two sources)")
        return 2
    ratio = (HERE / "LCLib_ratio.lean").read_text(encoding="utf-8")
    part = (HERE / "LCLib_cal_part.lean").read_text(encoding="utf-8")
    first = ratio.split("\n", 1)
    if not first[0].startswith("import "):
        print("REFUSED: LCLib_ratio.lean does not open with an import line")
        return 2
    head = first[0] + "\n" + "".join(f"import {m}\n" for m in EXTRA_IMPORTS)
    text = head + first[1].rstrip("\n") + "\n" + part
    out.write_text(text, encoding="utf-8", newline="\n")
    print(f"WROTE {out.name}: {text.count(chr(10))} lines, {len(EXTRA_IMPORTS)} imports added")
    return 0


if __name__ == "__main__":
    sys.exit(main())
