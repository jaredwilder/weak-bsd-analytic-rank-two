"""mk_spec43.py - LC43a spec (Gemini answer, route 2, second brick): cusp symbols depend only on the cusp mod 1.

Base LC42a. Adds LCcuspSym_add_int: for a form invariant under a group that contains T, the cusp symbol at n + q
equals the cusp symbol at q for every integer n. So the Mazur-Tate element of level m is a function of the residues
a mod m alone. Library pieces: U_add (translations multiply), qsl_T_zpow (T^n is the translation by n),
InvAt.qsl_slash (invariance), Global.eConst_mul + eConst_B (the cocycle, zero on upper-triangular matrices).
usage: python -u LC/mk_spec43.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ANCHOR = "/-- LC41: the Mazur-Tate element of level `m`, built from the cusp symbols at a/m. -/"
OP = "open OAI.NumberTheory.Transcendence.MixedTate.Modular in\n"
THM = (
    OP + "/-- LC43 (615217b5): the cusp symbol depends only on the cusp modulo 1, for a form invariant under a group\n"
    "containing `T`. -/\n"
    "theorem LCcuspSym_add_int {f : UpperHalfPlane → ℂ} (hf : Global (2 : ℤ) f)\n"
    "    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)} (hinv : InvAt 2 Γ f) (hT : ModularGroup.T ∈ Γ)\n"
    "    (n : ℤ) (q : ℚ) : LCcuspSym ((n : ℚ) + q) f = LCcuspSym q f := by\n"
    "  have h1 : Bmat 1 ((n : ℚ) + q) 1 * qsl ModularGroup.S =\n"
    "      Umat (n : ℚ) * (Bmat 1 q 1 * qsl ModularGroup.S) := by\n"
    "    show Umat ((n : ℚ) + q) * qsl ModularGroup.S = Umat (n : ℚ) * (Umat q * qsl ModularGroup.S)\n"
    "    rw [U_add, mul_assoc]\n"
    "  have hsl : SlashAction.map (2 : ℤ) (Umat (n : ℚ)) f = f := by\n"
    "    rw [← qsl_T_zpow]\n"
    "    exact hinv.qsl_slash _ (Γ.zpow_mem hT n)\n"
    "  have h0 : eConst (Umat (n : ℚ)) f = 0 := hf.eConst_B (by norm_num) (n : ℚ)\n"
    "  show eConst (Bmat 1 ((n : ℚ) + q) 1 * qsl ModularGroup.S) f = eConst (Bmat 1 q 1 * qsl ModularGroup.S) f\n"
    "  rw [h1, hf.eConst_mul (pos_U _), hsl, h0, add_zero]\n\n")


def main() -> int:
    tag = ("LC43a (Gemini answer route 2, second brick; fire with: bash LC/lc_fire.sh --priv LC43a_fullBSD_Q.lean): "
           "the cusp symbol depends only on the cusp modulo 1.")
    out = os.path.join(HERE, "spec_LC43a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": [{"old": ANCHOR, "new": THM + ANCHOR}]},
              io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
