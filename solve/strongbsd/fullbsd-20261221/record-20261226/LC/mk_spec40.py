"""mk_spec40.py - LC40a spec (route 1 of the Gemini answer, third brick): THE DENOMINATOR BOUND.

Base LC39a (symbol additive on Γ0(N) loops + one common denominator). Adds LC_S_symbol_den:
  if every Γ0(N) loop symbol of the curve's newform has real part a rational multiple of `a`, then there is ONE
  natural number D such that for EVERY prime p = 1 mod N
      D * (a_p - (p + 1)) * Re {S}_f   is an INTEGER multiple of a.
With a = the real period and Re {S}_f = L(E,1) (period link) this says: the denominator of L(E,1)/period divides
D * (p + 1 - a_p) for every prime p = 1 mod N. Manin's Hecke identity is the library's Transport.manin.
usage: python -u LC/mk_spec40.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ANCHOR = "/-- LC33 (615217b5, step 27): THE LEADING TERM FORMULA, stated once."
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
SYM = M + "symbol"
THM = (
    "/-- LC40 (615217b5): THE DENOMINATOR BOUND by Manin's Hecke identity. One natural number D works for every prime\n"
    "p = 1 mod N: D * (a_p - (p + 1)) * Re {S}_f is an integer multiple of `a`. -/\n"
    "theorem LC_S_symbol_den (C : WeierstrassCurve ℚ) [C.IsElliptic] (f : " + M + "Newform)\n"
    "    (hfa : ∀ n, f.a n = (C.LFunction n : ℂ)) (hf1 : f.eps = 1) (a : ℝ)\n"
    "    (hrat : ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∃ q : ℚ, (" + SYM + " γ f).re = (q : ℝ) * a) :\n"
    "    ∃ D : ℕ, D ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p : ZMod f.level) = 1 →\n"
    "      ∃ n : ℤ, (D : ℝ) * (((C.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1)) * (" + SYM + " ModularGroup.S f).re =\n"
    "        (n : ℝ) * a := by\n"
    "  haveI : NeZero f.level := ⟨by have := " + M + "Newform.level_ge_five f; omega⟩\n"
    "  obtain ⟨D, hD, hall⟩ := FullBSDQ.S5Period.LC_symbol_common_den f hf1 a hrat\n"
    "  refine ⟨D, hD, fun p hp hc => ?_⟩\n"
    "  obtain ⟨δM, hδM, hrelM⟩ := " + M + "Transport.manin (N := f.level) hp hc ModularGroup.S\n"
    "  have hMD := hrelM f dvd_rfl\n"
    "  have hG : ∀ i, δM i ∈ CongruenceSubgroup.Gamma0 f.level := fun i => CongruenceSubgroup.Gamma1_in_Gamma0 _ (hδM i)\n"
    "  choose n hn using fun i => hall (δM i) (hG i)\n"
    "  refine ⟨∑ i, n i, ?_⟩\n"
    "  have hS : ((f.a p - ((p : ℂ) + 1)) * " + SYM + " ModularGroup.S f).re =\n"
    "      (((C.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1)) * (" + SYM + " ModularGroup.S f).re := by\n"
    "    rw [hfa]; simp [Complex.mul_re]\n"
    "  have hsum : (D : ℝ) * (∑ i, " + SYM + " (δM i) f).re = (∑ i, (n i : ℝ)) * a := by\n"
    "    rw [Complex.re_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => hn i)\n"
    "  have key : (D : ℝ) * ((((C.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1)) * (" + SYM + " ModularGroup.S f).re) =\n"
    "      (∑ i, (n i : ℝ)) * a := by\n"
    "    rw [← hS, hMD, hsum]\n"
    "  rw [mul_assoc, key, Int.cast_sum]\n\n")


def main() -> int:
    tag = ("LC40a (route 1, third brick; fire with: bash LC/lc_fire.sh --priv LC40a_fullBSD_Q.lean): the denominator "
           "bound - one D with D * (a_p - (p+1)) * Re{S}_f an integer multiple of the period for every prime "
           "p = 1 mod N (Manin's Hecke identity + the common denominator).")
    out = os.path.join(HERE, "spec_LC40a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": [{"old": ANCHOR, "new": THM + ANCHOR}]},
              io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
