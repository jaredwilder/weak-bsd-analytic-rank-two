"""mk_spec30r.py - LC30d/e specs (step 24 repair): LC30a/b with the one line the kernel refused repaired.
Kernel on LC30a_fullBSD_Q.lean:4808:64: "mod_cast has type t.num = |t.num| but is expected to have type
↑t.num = ↑t.num.natAbs" (norm_cast turns the natAbs cast into an absolute value). The cast identity is now
proved by two rewrites. LC30d = LC30a's route, LC30e = LC30b's route.   usage: python -u LC/mk_spec30r.py
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec30 as k  # noqa: E402

BAD = "by exact_mod_cast (Int.natAbs_of_nonneg (Rat.num_pos.mpr hLCt).le).symm\n        have hT"
GOOD = "by rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hLCt).le]\n        have hT"


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    for new, old in (("d", "a"), ("e", "b")):
        spec = json.load(io.open(os.path.join(here, "spec_LC30%s.json" % old), encoding="utf-8"))
        hits = sum(e["new"].count(BAD) for e in spec["edits"])
        if hits != 1:
            raise SystemExit("REFUSED: the refused line found %d times in spec_LC30%s" % (hits, old))
        for e in spec["edits"]:
            e["new"] = e["new"].replace(BAD, GOOD)
        spec["tag"] = spec["tag"].replace("LC30" + old, "LC30" + new) + " Repair of LC30%s (cast identity by rewriting)." % old
        out = os.path.join(here, "spec_LC30%s.json" % new)
        if os.path.exists(out) and "--force" not in sys.argv:
            raise SystemExit("REFUSED: %s exists" % out)
        json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
