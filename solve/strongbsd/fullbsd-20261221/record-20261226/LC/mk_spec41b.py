"""mk_spec41b.py - LC41b spec: LC41a with the cusp block repaired.

Kernel on LC41a_fullBSD_Q.lean:4343:2: "Unknown identifier `eConst`", then 53 follow-on errors: the cusp block opened
`namespace OAI.NumberTheory.Transcendence.MixedTate.Modular` from INSIDE `namespace FullBSDQ`, which created
FullBSDQ.OAI... and shadowed the library namespace for every later `open`. Here the three declarations stay in the
file's own namespace and open the library with `open ... in`.      usage: python -u LC/mk_spec41b.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec41 as m  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
OP = "open OAI.NumberTheory.Transcendence.MixedTate.Modular in\n"
CUSP = (
    OP + "/-- LC41 (615217b5): the cusp symbol of `f` at the rational cusp `q`. -/\n"
    "noncomputable def LCcuspSym (q : ℚ) (f : UpperHalfPlane → ℂ) : ℂ :=\n"
    "  eConst (Bmat 1 q 1 * qsl ModularGroup.S) f\n\n"
    + OP + "/-- LC41: the cusp symbol at `q` is the S-symbol of the form translated by `q`. -/\n"
    "theorem LCcuspSym_eq {f : UpperHalfPlane → ℂ} (hf : Global (2 : ℤ) f) (q : ℚ) :\n"
    "    LCcuspSym q f = symbol ModularGroup.S (SlashAction.map (2 : ℤ) (Bmat 1 q 1) f) := by\n"
    "  rw [LCcuspSym, hf.eConst_mul (pos_B (by norm_num) q), hf.eConst_B (by norm_num) q, add_zero, eConst_symbol]\n\n"
    "/-- LC41: the Mazur-Tate element of level `m`, built from the cusp symbols at a/m. -/\n"
    "noncomputable def LCmazurTate (m : ℕ) [NeZero m] (f : UpperHalfPlane → ℂ) : MonoidAlgebra ℂ (ZMod m)ˣ :=\n"
    "  ∑ a : (ZMod m)ˣ, MonoidAlgebra.single a (LCcuspSym ((((a : ZMod m).val : ℕ) : ℚ) / (m : ℚ)) f)\n\n")


def main() -> int:
    tag = ("LC41b (Gemini answer routes 1+2, repair of LC41a; fire with: bash LC/lc_fire.sh --priv "
           "LC41b_fullBSD_Q.lean): the rational denominator bound, cusp symbols and the Mazur-Tate element.")
    out = os.path.join(HERE, "spec_LC41b.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": [{"old": m.A1, "new": CUSP + m.A1}, {"old": m.A2, "new": m.DEN + m.A2}]},
              io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
