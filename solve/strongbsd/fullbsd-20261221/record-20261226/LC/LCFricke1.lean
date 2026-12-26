import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Calibration

/-! LCFricke1 (615217b5, cowboy ride volley 14): THE L-VALUE AT THE FRICKE POINT.
For a newform f of level N equal to its own conjugate, with Fricke eigenvalue w (library: f|W_N = -w • f̄):
    symbol(S) f = (1 + w) * F(i/√N)          F = the Eichler integral of f
and F(i/√N) is the series  Σ_{d ≥ 1} (a_d / d) * exp(-2π d / √N).
With period_link (L(E,1) = symbol(S) f) this is the classical fast-converging formula for L(E,1).
Reason: i/√N is fixed by W_N; F(W z) = F_{f|W}(z) + eConst(W) f (library primitive_move); eConst(W_N) f = symbol(S) f
because W_N = S · diag(N, 1) and the cocycle vanishes on upper-triangular matrices. -/

namespace FullBSDQ.LCFricke

open OAI.NumberTheory.Transcendence.MixedTate.Modular
open UpperHalfPlane

/-- The fixed point i/√N of the Fricke involution. -/
noncomputable def frickePoint (N : ℕ) (hN : 0 < N) : UpperHalfPlane :=
  ⟨Complex.I / (Real.sqrt N : ℂ), by
    have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    rw [Complex.div_ofReal_im, Complex.I_im]
    positivity⟩

theorem frickePoint_coe (N : ℕ) (hN : 0 < N) :
    ((frickePoint N hN : UpperHalfPlane) : ℂ) = Complex.I / (Real.sqrt N : ℂ) := rfl

theorem frickePoint_fixed (N : ℕ) (hN : 0 < N) :
    toReal (W N) • frickePoint N hN = frickePoint N hN := by
  apply UpperHalfPlane.ext
  rw [smul_W hN, frickePoint_coe]
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hs0 : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
    have h := Real.mul_self_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    exact_mod_cast h
  have hden : (N : ℂ) * (Complex.I / (Real.sqrt (N : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (div_ne_zero Complex.I_ne_zero hs0)
  rw [div_eq_iff hden, ← hsq]
  have e : Complex.I / (Real.sqrt (N : ℝ) : ℂ) *
      ((Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) * (Complex.I / (Real.sqrt (N : ℝ) : ℂ))) =
        Complex.I * Complex.I := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e, Complex.I_mul_I]

/-- The cocycle value of the Fricke matrix is the modular symbol of S. -/
theorem eConst_W (f : Newform) :
    eConst (W f.level) (f : UpperHalfPlane → ℂ) = symbol ModularGroup.S f := by
  have hgl : Global (2 : ℤ) (f : UpperHalfPlane → ℂ) := Newform.global f
  have hpos : (0 : ℚ) < (f.level : ℚ) * 1 := by
    simpa using (Nat.cast_pos.mpr f.positive : (0 : ℚ) < f.level)
  have hV : eConst (Vmat f.level) (SlashAction.map (2 : ℤ) (qsl ModularGroup.S) (f : UpperHalfPlane → ℂ)) = 0 :=
    (hgl.slash _).eConst_B hpos 0
  rw [W_eq f.positive, hgl.eConst_mul (pos_qsl _), hV, zero_add]
  rfl

/-- THE L-VALUE AT THE FRICKE POINT: symbol(S) f = (1 + w) * F(i/√N). -/
theorem symbol_S_eq_fricke [FrickeTheory] (f : Newform) (hbar : f.bar = f) :
    symbol ModularGroup.S f =
      (1 + f.w) * ePrimitive (f : UpperHalfPlane → ℂ) (frickePoint f.level f.positive) := by
  have hgl : Global (2 : ℤ) (f : UpperHalfPlane → ℂ) := Newform.global f
  have hmove := hgl.primitive_move (pos_W f.positive) (frickePoint f.level f.positive)
  rw [frickePoint_fixed] at hmove
  have hsl : SlashAction.map (2 : ℤ) (W f.level) (f : UpperHalfPlane → ℂ) =
      (-f.w) • (f : UpperHalfPlane → ℂ) := by
    have h := FrickeTheory.scalar f
    rw [hbar] at h
    exact h
  rw [hsl, map_smul, Pi.smul_apply, smul_eq_mul, eConst_W] at hmove
  linear_combination (-1 : ℂ) * hmove

/-- The Fricke eigenvalue of a self-conjugate newform is ±1. -/
theorem w_eq_one_or_neg_one [GaloisTheory] [FrickeTheory] (f : Newform) (hbar : f.bar = f) : f.w = 1 ∨ f.w = -1 := by
  have h : f.w * f.bar.w = 1 := by
    first
      | exact Newform.w_times f
      | exact w_times f
      | exact Newform.w_times (f := f)
      | exact w_times (f := f)
  rw [hbar] at h
  have h2 : (f.w - 1) * (f.w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    linear_combination h3
  · right
    linear_combination h3

/-- THE SERIES: symbol(S) f = (1 + w) * Σ_d (a_d / d) * exp(-2π d / √N). -/
theorem symbol_S_eq_series [FrickeTheory] (f : Newform) (hbar : f.bar = f) :
    symbol ModularGroup.S f =
      (1 + f.w) * ∑' d : ℕ, f.a d / d *
        Complex.exp (-(2 * (Real.pi : ℂ) * d / (Real.sqrt f.level : ℂ))) := by
  have he : ∀ d : ℕ, 2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (Real.sqrt f.level : ℂ)) * d =
      -(2 * (Real.pi : ℂ) * d / (Real.sqrt f.level : ℂ)) := by
    intro d
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (Real.sqrt f.level : ℂ)) * d =
        (Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * d / (Real.sqrt f.level : ℂ)) by ring,
      Complex.I_mul_I]
    ring
  rw [symbol_S_eq_fricke f hbar, ← Newform.eichler_eq]
  simp only [Newform.eichler, frickePoint_coe, he]

end FullBSDQ.LCFricke

#print axioms FullBSDQ.LCFricke.symbol_S_eq_fricke
#print axioms FullBSDQ.LCFricke.w_eq_one_or_neg_one
#print axioms FullBSDQ.LCFricke.symbol_S_eq_series
