"""Integration test for the two strong-BSD Wilder results (12-21), run against the newest whole-theorem shot.

wilder-bsd-r2-twist-secondderiv  -> the same fact is `deriv2_mul_of_double_zero` + `M8b2_of_twisted_identity` in the shot
wilder-bsd-r3-twist-decouple     -> the shot decouples at every rank >= 3 through `meromorphicTrailingCoeffAt_mul`
Each test finds the lines that carry the fact in the shot and checks the kernel log reports no error on them.

    python graph/test_twist_integrated.py      (or pytest)
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.environ.get("TWIST_ROOT", os.path.dirname(HERE))
SHOT = os.environ.get("TWIST_SHOT", "T46a")


def _shot_and_log():
    lean = open(os.path.join(ROOT, SHOT + "_fullBSD_Q.lean"), encoding="utf-8").read().splitlines()
    log = open(os.path.join(ROOT, "logs", SHOT + "_fullBSD_Q.log"), encoding="utf-8").read()
    assert re.search(r"(?m)^EXIT", log), "log has no EXIT line (mid-write)"
    errs = {int(m.group(1)) for m in re.finditer(r"(?m)^" + SHOT + r"_fullBSD_Q\.lean:(\d+):\d+: error", log)}
    return lean, errs


def _block(lean, start_pat, stop_pat):
    a = next(i for i, ln in enumerate(lean) if re.search(start_pat, ln))
    b = next((i for i in range(a + 1, len(lean)) if re.search(stop_pat, lean[i])), len(lean))
    return a + 1, b   # 1-based [a+1, b]


def test_r2_twist_secondderiv_in_shot():
    lean, errs = _shot_and_log()
    lo, hi = _block(lean, r"^theorem deriv2_mul_of_double_zero", r"^/-- Control: the decoupling")
    assert hi > lo, "deriv2_mul_of_double_zero / M8b2_of_twisted_identity block not found"
    assert "theorem M8b2_of_twisted_identity" in "\n".join(lean[lo - 1:hi]), "M8b2_of_twisted_identity missing"
    bad = sorted(e for e in errs if lo <= e <= hi)
    assert not bad, f"kernel errors inside the r2 twist block: {bad}"


def test_r3_twist_decouple_in_shot():
    lean, errs = _shot_and_log()
    site = next(i for i, ln in enumerate(lean) if "?GZ_on_OAI_points_r3" in ln) + 1
    use = next(i for i in range(site, len(lean)) if "meromorphicTrailingCoeffAt_mul" in lean[i]) + 1
    lo, hi = site + 1, use + 1   # everything after the frontier hole through the decoupling
    bad = sorted(e for e in errs if lo <= e <= hi)
    assert not bad, f"kernel errors in the r3 decoupling lines {lo}-{hi}: {bad}"


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    ok = 0
    for t in (test_r2_twist_secondderiv_in_shot, test_r3_twist_decouple_in_shot):
        try:
            t(); ok += 1; print("PASS", t.__name__)
        except AssertionError as e:
            print("FAIL", t.__name__, e)
    print(f"{ok}/2 on {SHOT}")
    sys.exit(0 if ok == 2 else 1)
