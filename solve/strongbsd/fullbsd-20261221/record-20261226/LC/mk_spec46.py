"""mk_spec46.py - LC46a spec (cowboy ride, volleys 1-2): THE SHARP DENOMINATOR OF L(E,1).

Base LC45c. The common denominator D of LC39-LC45 is removed:
  LCDen2 block                           a homomorphism to R with values in (1/D) Z a has CYCLIC image: one attained
                                         generator w = q a (LC/LCDen2.lean, kernel-clean alone)
  S5Period.LC_symbol_real_generator      the real parts of all Gamma0(N) loop symbols are INTEGER multiples of one
                                         attained real number w >= 0 (the real period of the modular lattice)
  LC_S_symbol_integral                   (a_p - (p+1)) * Re{S}_f is an integer multiple of w, every prime p = 1 mod N
  LC_rank0_value_den_sharp               every elliptic curve over Q: Re L(1) = s * w with s rational, w = c * period
                                         with c rational, and  s.den | a_p - (p+1)  for EVERY prime p = 1 mod N.
usage: python -u LC/mk_spec46.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A1 = "namespace FullBSDQ.S5Period\nopen OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup"
A2 = "/-- S5_117 (period-lattice step, Galois half):"
A3 = "/-- LC33 (615217b5, step 27): THE LEADING TERM FORMULA, stated once."
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
F = "(f : UpperHalfPlane → ℂ)"
SL = "Matrix.SpecialLinearGroup (Fin 2) ℤ"
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
SYM = M + "symbol"
MP = "(ED.LFunction p - ((p : ℤ) + 1) : ℤ)"
MM = "(ED.LFunction pM - ((pM : ℤ) + 1) : ℤ)"

GEN = (
    "/-- LC46 (615217b5): THE REAL PERIOD OF THE MODULAR LATTICE. If every Γ0(N) loop symbol has real part a rational\n"
    "multiple of `a`, then ONE real number ω ≥ 0, itself the real part of a loop symbol and a rational multiple of\n"
    "`a`, has every loop symbol's real part an INTEGER multiple of it. -/\n"
    "theorem LC_symbol_real_generator (f : Newform) (hf1 : f.eps = 1) [NeZero f.level] (a : ℝ)\n"
    "    (hrat : ∀ γ ∈ Gamma0 f.level, ∃ q : ℚ, (symbol γ " + F + ").re = (q : ℝ) * a) :\n"
    "    ∃ ω : ℝ, 0 ≤ ω ∧ (∃ q : ℚ, ω = (q : ℝ) * a) ∧\n"
    "      (∀ γ ∈ Gamma0 f.level, ∃ n : ℤ, (symbol γ " + F + ").re = (n : ℝ) * ω) ∧\n"
    "      ∃ γ0 ∈ Gamma0 f.level, (symbol γ0 " + F + ").re = ω := by\n"
    "  let φ : Gamma0 f.level →* Multiplicative ℝ := MonoidHom.mk'\n"
    "    (fun γ => Multiplicative.ofAdd (symbol (γ : " + SL + ") " + F + ").re)\n"
    "    (fun γ δ => by\n"
    "      rw [← ofAdd_add, Subgroup.coe_mul, LC_symbol_mul f hf1 _ _ γ.2 δ.2, Complex.add_re])\n"
    "  obtain ⟨D, hD, hall⟩ := FullBSDQ.LCDen.common_den_fg φ a (fun g => hrat g.1 g.2)\n"
    "  obtain ⟨ω, hω, hq, hint, g0, hg0⟩ := FullBSDQ.LCDen.cyclic_of_common_den_nonneg φ a D hD hall\n"
    "  exact ⟨ω, hω, hq, fun γ hγ => hint ⟨γ, hγ⟩, g0.1, g0.2, hg0⟩\n\n")

INTEGRAL = (
    "/-- LC46 (615217b5): SHARP INTEGRALITY by Manin's Hecke identity. If every Γ0(N) loop symbol has real part an\n"
    "integer multiple of ω, then (a_p - (p + 1)) * Re {S}_f is an integer multiple of ω for every prime p = 1 mod N. -/\n"
    "theorem LC_S_symbol_integral (C : WeierstrassCurve ℚ) [C.IsElliptic] (f : " + M + "Newform)\n"
    "    (hfa : ∀ n, f.a n = (C.LFunction n : ℂ)) (ω : ℝ)\n"
    "    (hint : ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∃ n : ℤ, (" + SYM + " γ f).re = (n : ℝ) * ω) :\n"
    "    ∀ p : ℕ, p.Prime → (p : ZMod f.level) = 1 →\n"
    "      ∃ n : ℤ, (((C.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1)) * (" + SYM + " ModularGroup.S f).re = (n : ℝ) * ω := by\n"
    "  haveI : NeZero f.level := ⟨by have := " + M + "Newform.level_ge_five f; omega⟩\n"
    "  intro p hp hc\n"
    "  obtain ⟨δM, hδM, hrelM⟩ := " + M + "Transport.manin (N := f.level) hp hc ModularGroup.S\n"
    "  have hMD := hrelM f dvd_rfl\n"
    "  have hG : ∀ i, δM i ∈ CongruenceSubgroup.Gamma0 f.level := fun i => CongruenceSubgroup.Gamma1_in_Gamma0 _ (hδM i)\n"
    "  choose n hn using fun i => hint (δM i) (hG i)\n"
    "  refine ⟨∑ i, n i, ?_⟩\n"
    "  have hS : ((f.a p - ((p : ℂ) + 1)) * " + SYM + " ModularGroup.S f).re =\n"
    "      (((C.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1)) * (" + SYM + " ModularGroup.S f).re := by\n"
    "    rw [hfa]; simp [Complex.mul_re]\n"
    "  have hsum : (∑ i, " + SYM + " (δM i) f).re = (∑ i, (n i : ℝ)) * ω := by\n"
    "    rw [Complex.re_sum, Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => hn i)\n"
    "  rw [← hS, hMD, hsum, Int.cast_sum]\n\n")

SHARP = (
    "/-- LC46 (615217b5): THE SHARP DENOMINATOR OF L(E,1), for every elliptic curve over ℚ. With ω the real period of\n"
    "the modular lattice (ω = c * period, c rational): Re L(1) = s * ω with s rational, and the denominator of s\n"
    "divides a_p - (p + 1) for EVERY prime p = 1 mod N. No auxiliary denominator. -/\n"
    "theorem LC_rank0_value_den_sharp (ED : WeierstrassCurve ℚ) [ED.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction ED LD) :\n"
    "    ∃ (N : ℕ) (ω : ℝ) (c s : ℚ), N ≠ 0 ∧ 0 ≤ ω ∧ ω = (c : ℝ) * ED.period ∧ (LD 1).re = (s : ℝ) * ω ∧\n"
    "      ∀ p : ℕ, p.Prime → (p : ZMod N) = 1 → (s.den : ℤ) ∣ (ED.LFunction p - ((p : ℤ) + 1)) := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled ED\n"
    "  have hN : f.level ≠ 0 := by\n"
    "    have := " + M + "Newform.level_ge_five f\n"
    "    omega\n"
    "  haveI : NeZero f.level := ⟨hN⟩\n"
    "  have hL1 : LD 1 = " + SYM + " ModularGroup.S f :=\n"
    "    FullBSDQ.Formalizer.PeriodLink.period_link ED f hfa LD hLD\n"
    "  have hRe : (LD 1).re = (" + SYM + " ModularGroup.S f).re := by rw [hL1]\n"
    "  obtain ⟨ω, hω, ⟨c, hc⟩, hint, -⟩ :=\n"
    "    FullBSDQ.S5Period.LC_symbol_real_generator f hf1 ED.period (LC_period_statement ED f hfa hf1)\n"
    "  have hall := LC_S_symbol_integral ED f hfa ω hint\n"
    "  -- one prime p = 1 mod N with a_p ≠ p + 1\n"
    "  obtain ⟨pM, hpM, -, hmodM⟩ := Nat.exists_prime_gt_modEq_one 1 hN\n"
    "  have hcM : (pM : ZMod f.level) = 1 := by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hmodM\n"
    "  haveI : " + M + "Weight.Theory := " + M + "Weight.Theory.assembled\n"
    "  haveI : " + M + "GaloisTheory := " + M + "GaloisTheory.assembled\n"
    "  have cp : pM.Coprime f.level := by\n"
    "    rw [← ZMod.isUnit_iff_coprime, " + M + "Transport.cast_one f dvd_rfl hcM]; exact isUnit_one\n"
    "  have hne' : f.a pM ≠ (pM : ℂ) + 1 := (" + M + "Weight.two.symm f).prime_ne hpM cp\n"
    "  have hmZ : ED.LFunction pM - ((pM : ℤ) + 1) ≠ 0 := by\n"
    "    intro h\n"
    "    apply hne'\n"
    "    have h' : ED.LFunction pM = (pM : ℤ) + 1 := by omega\n"
    "    rw [hfa]\n"
    "    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h'\n"
    "  have hmR : (((ED.LFunction pM : ℤ) : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := by\n"
    "    have h := (Int.cast_ne_zero (α := ℝ)).mpr hmZ\n"
    "    push_cast at h\n"
    "    exact h\n"
    "  obtain ⟨nM, hnM⟩ := hall pM hpM hcM\n"
    "  have key : ∃ s : ℚ, (" + SYM + " ModularGroup.S f).re = (s : ℝ) * ω ∧\n"
    "      ∀ p : ℕ, p.Prime → (p : ZMod f.level) = 1 → (s.den : ℤ) ∣ (ED.LFunction p - ((p : ℤ) + 1)) := by\n"
    "    by_cases hω0 : ω = 0\n"
    "    · refine ⟨0, ?_, fun p _ _ => by simp⟩\n"
    "      rw [hω0, mul_zero] at hnM\n"
    "      rcases mul_eq_zero.mp hnM with h | h\n"
    "      · exact absurd h hmR\n"
    "      · rw [h, hω0, mul_zero]\n"
    "    · obtain ⟨s0, hs0⟩ : ∃ s0 : ℚ, (" + SYM + " ModularGroup.S f).re = (s0 : ℝ) * ω := by\n"
    "        refine ⟨(nM : ℚ) / (" + MM + " : ℚ), ?_⟩\n"
    "        push_cast\n"
    "        rw [div_mul_eq_mul_div, eq_div_iff hmR]\n"
    "        linear_combination hnM\n"
    "      refine ⟨s0, hs0, fun p hp hcp => ?_⟩\n"
    "      obtain ⟨n, hn⟩ := hall p hp hcp\n"
    "      rw [hs0] at hn\n"
    "      have h2 : (" + MP + " : ℚ) * s0 = (n : ℚ) := by\n"
    "        have hR : (((" + MP + " : ℚ) * s0 : ℚ) : ℝ) = ((n : ℚ) : ℝ) := by\n"
    "          push_cast\n"
    "          apply mul_right_cancel₀ hω0\n"
    "          linear_combination hn\n"
    "        exact_mod_cast hR\n"
    "      exact FullBSDQ.LCDen.LC_den_dvd_of_mul_int s0 _ n h2\n"
    "  obtain ⟨s, hs, hden⟩ := key\n"
    "  exact ⟨f.level, ω, c, s, hN, hω, hc, by rw [hRe]; exact hs, hden⟩\n\n"
    "#print axioms LC_rank0_value_den_sharp\n\n")


def main() -> int:
    den = io.open(os.path.join(HERE, "LCDen2.lean"), encoding="utf-8").read()
    den = "".join(l for l in den.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    edits = [{"old": A1, "new": den.strip("\n") + "\n\n" + A1}, {"old": A2, "new": GEN + A2},
             {"old": A3, "new": INTEGRAL + A3}, {"old": A4, "new": SHARP + A4}]
    tag = ("LC46a (cowboy ride volleys 1-2; fire with: bash LC/lc_fire.sh --priv LC46a_fullBSD_Q.lean): the real "
           "period of the modular lattice; the denominator of L(E,1) over it divides a_p - (p+1) for every prime "
           "p = 1 mod N, no auxiliary denominator.")
    out = os.path.join(HERE, "spec_LC46a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
              ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
