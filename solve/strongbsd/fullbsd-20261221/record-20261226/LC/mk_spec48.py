"""mk_spec48.py - LC48a / LC48b specs (cowboy ride, volley 4): THE MAZUR-TATE COEFFICIENTS ARE INTEGRAL.

Base LC47c. Adds:
  LCCusp1 block              every cusp symbol is a modular symbol (LC/LCCusp1.lean, kernel-clean alone)
  LC_symbol_integral_all     Manin's Hecke identity for EVERY matrix of SL2(Z): (a_p - (p+1)) * Re symbol(gamma) is an
                             integer multiple of w (the real period of the modular lattice)
  LC_cuspSym_integral        every elliptic curve over Q: for EVERY rational cusp q and every prime p = 1 mod N,
                             (a_p - (p+1)) * Re cuspSym(q) is an integer multiple of w = c * period
  LC48b only:
  LCmazurTate_apply          the coefficient of the Mazur-Tate element at a is the cusp symbol at a/m
  LC_mazurTate_integral      so every coefficient of every Mazur-Tate element is integral in the same sense
usage: python -u LC/mk_spec48.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A0 = "/-- LC41: the Mazur-Tate element of level `m`, built from the cusp symbols at a/m. -/"
A3 = "/-- LC33 (615217b5, step 27): THE LEADING TERM FORMULA, stated once."
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
SYM = M + "symbol"
SL = "Matrix.SpecialLinearGroup (Fin 2) ℤ"
AP = "(((ED.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1))"
QA = "((((a : ZMod m).val : ℕ) : ℚ) / (m : ℚ))"

ALLSYM = (
    "/-- LC48 (615217b5): Manin's Hecke identity for EVERY matrix of SL₂(ℤ). If every Γ0(N) loop symbol has real part\n"
    "an integer multiple of ω, then (a_p - (p + 1)) * Re symbol(γ) is an integer multiple of ω for every γ and every\n"
    "prime p = 1 mod N. -/\n"
    "theorem LC_symbol_integral_all (C : WeierstrassCurve ℚ) [C.IsElliptic] (f : " + M + "Newform)\n"
    "    (hfa : ∀ n, f.a n = (C.LFunction n : ℂ)) (ω : ℝ)\n"
    "    (hint : ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∃ n : ℤ, (" + SYM + " γ f).re = (n : ℝ) * ω)\n"
    "    (γ : " + SL + ") :\n"
    "    ∀ p : ℕ, p.Prime → (p : ZMod f.level) = 1 →\n"
    "      ∃ n : ℤ, (((C.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1)) * (" + SYM + " γ f).re = (n : ℝ) * ω := by\n"
    "  haveI : NeZero f.level := ⟨by have := " + M + "Newform.level_ge_five f; omega⟩\n"
    "  intro p hp hc\n"
    "  obtain ⟨δM, hδM, hrelM⟩ := " + M + "Transport.manin (N := f.level) hp hc γ\n"
    "  have hMD := hrelM f dvd_rfl\n"
    "  have hG : ∀ i, δM i ∈ CongruenceSubgroup.Gamma0 f.level := fun i => CongruenceSubgroup.Gamma1_in_Gamma0 _ (hδM i)\n"
    "  choose n hn using fun i => hint (δM i) (hG i)\n"
    "  refine ⟨∑ i, n i, ?_⟩\n"
    "  have hS : ((f.a p - ((p : ℂ) + 1)) * " + SYM + " γ f).re =\n"
    "      (((C.LFunction p : ℤ) : ℝ) - ((p : ℝ) + 1)) * (" + SYM + " γ f).re := by\n"
    "    rw [hfa]; simp [Complex.mul_re]\n"
    "  have hsum : (∑ i, " + SYM + " (δM i) f).re = (∑ i, (n i : ℝ)) * ω := by\n"
    "    rw [Complex.re_sum, Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => hn i)\n"
    "  rw [← hS, hMD, hsum, Int.cast_sum]\n\n")

CUSPINT = (
    "/-- LC48 (615217b5): THE CUSP SYMBOLS ARE INTEGRAL, for every elliptic curve over ℚ. With f the curve's newform\n"
    "and ω = c * period the real period of the modular lattice: for EVERY rational cusp q and every prime\n"
    "p = 1 mod N, (a_p - (p + 1)) * Re cuspSym(q) is an integer multiple of ω. -/\n"
    "theorem LC_cuspSym_integral (ED : WeierstrassCurve ℚ) [ED.IsElliptic] :\n"
    "    ∃ (f : " + M + "Newform) (ω : ℝ) (c : ℚ), (∀ n, f.a n = (ED.LFunction n : ℂ)) ∧ f.eps = 1 ∧ 0 ≤ ω ∧\n"
    "      ω = (c : ℝ) * ED.period ∧\n"
    "      ∀ (q : ℚ) (p : ℕ), p.Prime → (p : ZMod f.level) = 1 →\n"
    "        ∃ n : ℤ, " + AP + " * (LCcuspSym q f).re = (n : ℝ) * ω := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled ED\n"
    "  haveI : NeZero f.level := ⟨by have := " + M + "Newform.level_ge_five f; omega⟩\n"
    "  obtain ⟨ω, hω, ⟨c, hc⟩, hint, -⟩ :=\n"
    "    FullBSDQ.S5Period.LC_symbol_real_generator f hf1 ED.period (LC_period_statement ED f hfa hf1)\n"
    "  refine ⟨f, ω, c, hfa, hf1, hω, hc, fun q p hp hcp => ?_⟩\n"
    "  obtain ⟨γ, hγ⟩ := FullBSDQ.LCCusp.cuspSym_is_symbol (" + M + "Newform.global f) q\n"
    "  have h := LC_symbol_integral_all ED f hfa ω hint γ p hp hcp\n"
    "  rw [← hγ] at h\n"
    "  exact h\n\n"
    "#print axioms LC_cuspSym_integral\n\n")

MT = (
    "/-- LC48 (615217b5): the coefficient of the Mazur-Tate element at `a` is the cusp symbol at a/m. -/\n"
    "theorem LCmazurTate_apply (m : ℕ) [NeZero m] (f : UpperHalfPlane → ℂ) (a : (ZMod m)ˣ) :\n"
    "    (LCmazurTate m f) a = LCcuspSym " + QA + " f := by\n"
    "  classical\n"
    "  unfold LCmazurTate\n"
    "  first\n"
    "    | (rw [Finsupp.finset_sum_apply]\n"
    "       simp [MonoidAlgebra.single_apply])\n"
    "    | simp [Finsupp.finset_sum_apply, MonoidAlgebra.single_apply]\n"
    "    | (rw [Finset.sum_apply']\n"
    "       simp [MonoidAlgebra.single_apply])\n"
    "    | simp [MonoidAlgebra.single_apply, Finsupp.single_apply]\n\n"
    "/-- LC48 (615217b5): THE MAZUR-TATE ELEMENTS ARE INTEGRAL, for every elliptic curve over ℚ: for every level m,\n"
    "every coefficient and every prime p = 1 mod N, (a_p - (p + 1)) * Re(coefficient) is an integer multiple of ω. -/\n"
    "theorem LC_mazurTate_integral (ED : WeierstrassCurve ℚ) [ED.IsElliptic] :\n"
    "    ∃ (f : " + M + "Newform) (ω : ℝ) (c : ℚ), (∀ n, f.a n = (ED.LFunction n : ℂ)) ∧ f.eps = 1 ∧ 0 ≤ ω ∧\n"
    "      ω = (c : ℝ) * ED.period ∧\n"
    "      ∀ (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) (p : ℕ), p.Prime → (p : ZMod f.level) = 1 →\n"
    "        ∃ n : ℤ, " + AP + " * ((LCmazurTate m f) a).re = (n : ℝ) * ω := by\n"
    "  obtain ⟨f, ω, c, hfa, hf1, hω, hc, hall⟩ := LC_cuspSym_integral ED\n"
    "  refine ⟨f, ω, c, hfa, hf1, hω, hc, fun m _ a p hp hcp => ?_⟩\n"
    "  rw [LCmazurTate_apply]\n"
    "  exact hall _ p hp hcp\n\n"
    "#print axioms LC_mazurTate_integral\n\n")


def write(name: str, spec: dict) -> None:
    out = os.path.join(HERE, name)
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", name)


def main() -> int:
    cusp = io.open(os.path.join(HERE, "LCCusp1.lean"), encoding="utf-8").read()
    cusp = "".join(l for l in cusp.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    block = {"old": A0, "new": cusp.strip("\n") + "\n\n" + A0}
    allsym = {"old": A3, "new": ALLSYM + A3}
    fire = "fire with: bash LC/lc_fire.sh --priv LC48a_fullBSD_Q.lean LC48b_fullBSD_Q.lean"
    write("spec_LC48a.json", {
        "tag": "LC48a (cowboy ride volley 4; " + fire + "): every cusp symbol is a modular symbol; (a_p - (p+1)) * "
               "Re cuspSym(q) is an integer multiple of the modular real period for every rational q.",
        "edits": [block, allsym, {"old": A4, "new": CUSPINT + A4}]})
    write("spec_LC48b.json", {
        "tag": "LC48b (cowboy ride volley 4; " + fire + "): LC48a, and the coefficients of every Mazur-Tate element "
               "are integral in the same sense.",
        "edits": [block, allsym, {"old": A4, "new": CUSPINT + MT + A4}]})
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
