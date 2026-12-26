"""mk_spec41.py - LC41a spec (Gemini answer, routes 1 and 2): the denominator bound in ℚ, and the cusp symbol.

Base LC40a. Adds:
  LC_S_symbol_den_rat   with Re {S}_f = t0 * a (t0 rational, a ≠ 0): ONE natural number D such that for every prime
                        p = 1 mod N the denominator of t0 divides D * (a_p - (p + 1)).
                        (With a = the real period and Re {S}_f = L(E,1): a bound on the denominator of L(E,1)/period.)
  LCcuspSym             the cusp symbol at a rational cusp q: eConst (Bmat 1 q 1 * qsl S) f
  LCcuspSym_eq          it is the S-symbol of the translated form (library eConst_mul + eConst_B)
  LCmazurTate           the Mazur-Tate element of level m built from cusp symbols
usage: python -u LC/mk_spec41.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A1 = "namespace FullBSDQ.S5Period\nopen OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup"
A2 = "/-- LC33 (615217b5, step 27): THE LEADING TERM FORMULA, stated once."
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
SYM = M + "symbol"
MI = "(((D : ℤ) * (C.LFunction p - ((p : ℤ) + 1)) : ℤ) : ℚ)"

CUSP = (
    "namespace OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC41 (615217b5): the cusp symbol of `f` at the rational cusp `q`. -/\n"
    "noncomputable def LCcuspSym (q : ℚ) (f : UpperHalfPlane → ℂ) : ℂ :=\n"
    "  eConst (Bmat 1 q 1 * qsl ModularGroup.S) f\n\n"
    "/-- LC41: the cusp symbol at `q` is the S-symbol of the form translated by `q`. -/\n"
    "theorem LCcuspSym_eq {f : UpperHalfPlane → ℂ} (hf : Global (2 : ℤ) f) (q : ℚ) :\n"
    "    LCcuspSym q f = symbol ModularGroup.S (SlashAction.map (2 : ℤ) (Bmat 1 q 1) f) := by\n"
    "  rw [LCcuspSym, hf.eConst_mul (pos_B (by norm_num) q), hf.eConst_B (by norm_num) q, add_zero, eConst_symbol]\n\n"
    "/-- LC41: the Mazur-Tate element of level `m`, built from the cusp symbols at a/m. -/\n"
    "noncomputable def LCmazurTate (m : ℕ) [NeZero m] (f : UpperHalfPlane → ℂ) : MonoidAlgebra ℂ (ZMod m)ˣ :=\n"
    "  ∑ a : (ZMod m)ˣ, MonoidAlgebra.single a (LCcuspSym ((((a : ZMod m).val : ℕ) : ℚ) / (m : ℚ)) f)\n\n"
    "end OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n")

DEN = (
    "/-- LC41 (615217b5): THE DENOMINATOR BOUND in ℚ. If Re {S}_f = t0 * a with t0 rational, then ONE natural number D\n"
    "works for every prime p = 1 mod N: the denominator of t0 divides D * (a_p - (p + 1)). -/\n"
    "theorem LC_S_symbol_den_rat (C : WeierstrassCurve ℚ) [C.IsElliptic] (f : " + M + "Newform)\n"
    "    (hfa : ∀ n, f.a n = (C.LFunction n : ℂ)) (hf1 : f.eps = 1) (a : ℝ) (ha : a ≠ 0)\n"
    "    (hrat : ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∃ q : ℚ, (" + SYM + " γ f).re = (q : ℝ) * a)\n"
    "    (t0 : ℚ) (hS0 : (" + SYM + " ModularGroup.S f).re = (t0 : ℝ) * a) :\n"
    "    ∃ D : ℕ, D ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p : ZMod f.level) = 1 →\n"
    "      (t0.den : ℤ) ∣ (D : ℤ) * (C.LFunction p - ((p : ℤ) + 1)) := by\n"
    "  obtain ⟨D, hD, hall⟩ := LC_S_symbol_den C f hfa hf1 a hrat\n"
    "  refine ⟨D, hD, fun p hp hc => ?_⟩\n"
    "  obtain ⟨n, hn⟩ := hall p hp hc\n"
    "  rw [hS0] at hn\n"
    "  have h1 : ((D : ℝ) * (((C.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1)) * (t0 : ℝ)) * a = (n : ℝ) * a := by\n"
    "    rw [← hn]; ring\n"
    "  have h2 := mul_right_cancel₀ ha h1\n"
    "  have h3 : (t0 : ℚ) * " + MI + " = (n : ℚ) := by\n"
    "    have hR : ((t0 * " + MI + " : ℚ) : ℝ) = ((n : ℚ) : ℝ) := by\n"
    "      push_cast\n      rw [← h2]\n      ring\n"
    "    exact_mod_cast hR\n"
    "  by_cases hm : (D : ℤ) * (C.LFunction p - ((p : ℤ) + 1)) = 0\n"
    "  · rw [hm]; exact dvd_zero _\n"
    "  · have hmQ : " + MI + " ≠ 0 := by exact_mod_cast hm\n"
    "    have ht : t0 = (n : ℚ) / " + MI + " := eq_div_of_mul_eq hmQ h3\n"
    "    rw [ht]\n"
    "    exact Rat.den_dvd n _\n\n")


def main() -> int:
    tag = ("LC41a (Gemini answer routes 1+2; fire with: bash LC/lc_fire.sh --priv LC41a_fullBSD_Q.lean): the "
           "denominator of the rational Re{S}_f / a divides D * (a_p - (p+1)) for every prime p = 1 mod N; cusp "
           "symbols and the Mazur-Tate element defined from the library's eConst.")
    out = os.path.join(HERE, "spec_LC41a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": [{"old": A1, "new": CUSP + A1}, {"old": A2, "new": DEN + A2}]},
              io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
