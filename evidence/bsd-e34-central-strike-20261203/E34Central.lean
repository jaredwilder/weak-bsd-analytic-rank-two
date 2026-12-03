import FrozenR2Fam
import E34FareyLink
import E34ActualHasseWeilAnalyticContinuation
import E34AllHasseWeilCoeff
import E34Genuine136BirchTwist

open Complex MeasureTheory Set Filter
open scoped Real Topology
namespace L41
theorem add_shift136 (k a : ℕ) (t : ℝ) :
    ZMod.stdAddChar (((k + 1 : ℕ) : ZMod 136) * (a : ZMod 136)) * qe (k + 1) (I * t) =
      qe (k + 1) ((((a : ℝ) / ((136 : ℕ) : ℝ) : ℝ) : ℂ) + I * t) := by
  have hc : ((k + 1 : ℕ) : ZMod 136) * (a : ZMod 136) = ((((k + 1) * a : ℕ) : ℤ) : ZMod 136) := by
    push_cast; ring
  rw [hc, ZMod.stdAddChar_coe, qe, qe, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem add_shift136' (k : ℕ) (a : ZMod 136) (t : ℝ) :
    ZMod.stdAddChar (((k + 1 : ℕ) : ZMod 136) * a) * qe (k + 1) (I * t) =
      qe (k + 1) ((((a.val : ℝ) / ((136 : ℕ) : ℝ) : ℝ) : ℂ) + I * t) := by
  have := add_shift136 k a.val t
  rwa [ZMod.natCast_zmod_val] at this

/-- **Birch twist on one ray** (BirchTwist.twist_tsum, specialised): for t > 0,
τ · g(it) = Σ_{a<136} χ136(a) · f(a/136 + it), where g = Σ χ136(n) e(n) qⁿ and f = Σ e(n) qⁿ. -/
theorem twist_ray136 (e : ℕ → ℂ) (f : ℂ → ℂ)
    (hq : ∀ z : ℂ, 0 < z.im → HasSum (fun k : ℕ => e (k + 1) * qe (k + 1) z) (f z))
    (t : ℝ) (ht : 0 < t) :
    gaussSum E34ComplexPeriod.actualQuadraticCharacter136 ZMod.stdAddChar * qser (fun n => E34ComplexPeriod.actualQuadraticCharacter136 (n : ZMod 136) * e n) (I * t) =
      ∑ a ∈ Finset.range 136, E34ComplexPeriod.actualQuadraticCharacter136 (a : ZMod 136) * f ((((a : ℝ) / ((136 : ℕ) : ℝ) : ℝ) : ℂ) + I * t) := by
  set τ := gaussSum E34ComplexPeriod.actualQuadraticCharacter136 ZMod.stdAddChar with hτ
  have him : ∀ a : ℕ, 0 < ((((a : ℝ) / ((136 : ℕ) : ℝ) : ℝ) : ℂ) + I * t).im := by
    intro a; simpa using ht
  have hcoef : ∀ n : ZMod 136, E34ComplexPeriod.actualQuadraticCharacter136 n * τ = ∑ a : ZMod 136, E34ComplexPeriod.actualQuadraticCharacter136 a * ZMod.stdAddChar (n * a) := by
    intro n
    have h : E34ComplexPeriod.actualQuadraticCharacter136⁻¹ n * gaussSum E34ComplexPeriod.actualQuadraticCharacter136 ZMod.stdAddChar =
        ∑ a : ZMod 136, E34ComplexPeriod.actualQuadraticCharacter136 a * ZMod.stdAddChar (n * a) := by
      rw [← gaussSum_mulShift_of_isPrimitive _ E34ComplexPeriod.actualQuadraticCharacter136_primitive]; rfl
    rwa [E34ComplexPeriod.actualQuadraticCharacter136_inverse_eq_self] at h
  have hS : ∀ a : ZMod 136, Summable fun k : ℕ =>
      e (k + 1) * ZMod.stdAddChar (((k + 1 : ℕ) : ZMod 136) * a) * qe (k + 1) (I * t) := by
    intro a
    refine (hq _ (him a.val)).summable.congr fun k => ?_
    rw [mul_assoc, add_shift136']
  have hpt : ∀ k : ℕ, τ * (E34ComplexPeriod.actualQuadraticCharacter136 ((k + 1 : ℕ) : ZMod 136) * e (k + 1) * qe (k + 1) (I * t)) =
      ∑ a : ZMod 136, E34ComplexPeriod.actualQuadraticCharacter136 a *
        (e (k + 1) * ZMod.stdAddChar (((k + 1 : ℕ) : ZMod 136) * a) * qe (k + 1) (I * t)) := by
    intro k
    calc τ * (E34ComplexPeriod.actualQuadraticCharacter136 ((k + 1 : ℕ) : ZMod 136) * e (k + 1) * qe (k + 1) (I * t))
        = (E34ComplexPeriod.actualQuadraticCharacter136 ((k + 1 : ℕ) : ZMod 136) * τ) * (e (k + 1) * qe (k + 1) (I * t)) := by ring
      _ = (∑ a : ZMod 136, E34ComplexPeriod.actualQuadraticCharacter136 a * ZMod.stdAddChar (((k + 1 : ℕ) : ZMod 136) * a)) *
            (e (k + 1) * qe (k + 1) (I * t)) := by rw [hcoef]
      _ = _ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_; ring
  have e1 : τ * qser (fun n => E34ComplexPeriod.actualQuadraticCharacter136 (n : ZMod 136) * e n) (I * t) =
      ∑' k : ℕ, τ * (E34ComplexPeriod.actualQuadraticCharacter136 ((k + 1 : ℕ) : ZMod 136) * e (k + 1) * qe (k + 1) (I * t)) := by
    rw [qser, ← tsum_mul_left]
  rw [e1, tsum_congr hpt, Summable.tsum_finsetSum (fun a _ => (hS a).mul_left (E34ComplexPeriod.actualQuadraticCharacter136 a))]
  have hR : ∀ a : ZMod 136, ∑' k : ℕ, E34ComplexPeriod.actualQuadraticCharacter136 a *
      (e (k + 1) * ZMod.stdAddChar (((k + 1 : ℕ) : ZMod 136) * a) * qe (k + 1) (I * t)) =
      E34ComplexPeriod.actualQuadraticCharacter136 ((a.val : ℕ) : ZMod 136) * f ((((a.val : ℝ) / ((136 : ℕ) : ℝ) : ℝ) : ℂ) + I * t) := by
    intro a
    rw [tsum_mul_left, ZMod.natCast_zmod_val]
    congr 1
    rw [← (hq _ (him a.val)).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [mul_assoc, add_shift136']
  rw [Finset.sum_congr rfl (fun a _ => hR a), Finset.sum_range]
  rfl

/-- **(b) BIRCH ON RAYS.** If f32 = Σ e(n) qⁿ on ℍ, then for g = Σ χ136(n) e(n) qⁿ:
φ_g(0) = Σ_{a<136} (χ136(a)/τ) · φ_{f32}(a/136). Finite sums only. -/
theorem birch_on_rays136 (e : ℕ → ℂ)
    (hq : ∀ z : ℂ, 0 < z.im → HasSum (fun k : ℕ => e (k + 1) * qe (k + 1) z) (f32 z)) :
    GapP.φ (qser (fun n => E34ComplexPeriod.actualQuadraticCharacter136 (n : ZMod 136) * e n)) 0 =
      ∑ a ∈ Finset.range 136, (E34ComplexPeriod.actualQuadraticCharacter136 (a : ZMod 136) / gaussSum E34ComplexPeriod.actualQuadraticCharacter136 ZMod.stdAddChar) *
        GapP.φ f32 ((a : ℝ) / ((136 : ℕ) : ℝ)) := by
  have hτ := E34ComplexPeriod.actualQuadraticCharacter136_gauss_nonzero
  unfold GapP.φ
  have hpt : ∀ t ∈ Ioi (0 : ℝ), qser (fun n => E34ComplexPeriod.actualQuadraticCharacter136 (n : ZMod 136) * e n) (((0 : ℝ) : ℂ) + I * t) =
      ∑ a ∈ Finset.range 136, (E34ComplexPeriod.actualQuadraticCharacter136 (a : ZMod 136) / gaussSum E34ComplexPeriod.actualQuadraticCharacter136 ZMod.stdAddChar) *
        f32 ((((a : ℝ) / ((136 : ℕ) : ℝ) : ℝ) : ℂ) + I * t) := by
    intro t ht
    have h := twist_ray136 e f32 hq t ht
    rw [Complex.ofReal_zero, zero_add]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, eq_div_iff hτ, mul_comm, h]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
  · intro a _
    have hcast : (((a : ℚ) / 136 : ℚ) : ℂ) = ((((a : ℝ) / ((136 : ℕ) : ℝ) : ℝ)) : ℂ) := by push_cast; ring
    have := f32_ray_integrable ((a : ℚ) / 136)
    rw [hcast] at this
    exact this.const_mul _

end L41

namespace E34Central
open E34ManinCertificate E34ComplexPeriod E34Local2 FearlessUniversalMellin
open FearlessSquarefreeCoeff

theorem boundary_period_zero :
    ∑ a ∈ Finset.range 136, (quadraticCharacter136 a : ℂ) * GapP.φ L41.f32 ((a : ℝ) / 136) = 0 := by
  have hp : E34FareyLink.PeriodLawNZ bv Binf32 := by
    intro γ hdet h32 x y hx hy
    have h := f32_PeriodLawNZ ⟨γ.a,γ.b,γ.c,γ.d⟩ hdet h32 x y hx hy
    simpa [E34FareyLink.Bh,E34FareyLink.act,Bh,act] using h
  have h := E34FareyLink.quadraticCharacter136_boundary_sum_vanishes bv Binf32 hp
  rw [Fin.sum_univ_eq_sum_range (fun a => quadraticCharacter136 a • (bv ((a : ℚ) / 136) - Binf32)) 136] at h
  have hsym (a : ℕ) :
      GapP.φ L41.f32 ((a : ℝ) / 136) = I * (bv ((a : ℚ) / 136) - Binf32) := by
    have hq : (((a : ℚ) / 136 : ℚ) : ℂ) = ((((a : ℝ) / 136 : ℝ)) : ℂ) := by push_cast; ring
    have hi := f32_ray_integrable ((a : ℚ) / 136)
    have h0 := bv_tendsto ((a : ℚ) / 136)
    rw [hq] at hi h0
    exact GapP.symbol_eq_boundary F32 f32 _ _ Binf32 F32_hasDerivAt hi h0
      ((inf_tendsto ((a : ℝ) / 136)).congr (fun t => by rw [add_comm]))
  calc
    _ = I * ∑ a ∈ Finset.range 136, (quadraticCharacter136 a : ℂ) * (bv ((a : ℚ) / 136) - Binf32) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [hsym a]
      ring
    _ = 0 := by simp_rw [← zsmul_eq_mul] ; rw [h,mul_zero]

theorem twisted_ray_zero :
    GapP.φ (L41.qser (fun n => actualQuadraticCharacter136 (n : ZMod 136) * B257.linkE32 n)) 0 = 0 := by
  rw [L41.birch_on_rays136 _ B257.f32_coeff_eq_E32]
  have hcoef (a : ℕ) (ha : a ∈ Finset.range 136) :
      actualQuadraticCharacter136 (a : ZMod 136) = (quadraticCharacter136 a : ℂ) := by
    rw [actualQuadraticCharacter136_correct,ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  rw [Finset.sum_congr rfl (fun a ha => by rw [hcoef a ha])]
  have hz := boundary_period_zero
  norm_num at hz ⊢
  exact Or.inl hz

theorem actual_heat_eq_ray (t : ℝ) :
    heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi) t =
    L41.qser (fun n => actualQuadraticCharacter136 (n : ZMod 136) * B257.linkE32 n) (I * t) := by
  unfold heat L41.qser
  apply tsum_congr
  intro k
  rw [true_E34_exact_ALL_n_HasseWeil_quadratic_primitive_twist (k+1) (by omega)]
  push_cast
  have hchi : (trueChi136Int (k+1) : ℂ) = actualQuadraticCharacter136 ((k+1 : ℕ) : ZMod 136) := by
    rw [actualQuadraticCharacter136_correct]
    change (quadraticCharacter136 ((k+1)%136) : ℂ) = (quadraticCharacter136 (((k+1 : ℕ) : ZMod 136).val) : ℂ)
    rw [ZMod.val_natCast]
  rw [hchi]
  have hq : L41.qe (k+1) (I*t) = (Real.exp (-(2*Real.pi*(k+1)*t)) : ℂ) := by
    rw [L41.qe, Complex.ofReal_exp]
    congr 1
    push_cast
    calc
      2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) + 1) * (Complex.I * (t : ℂ)) =
        Complex.I^2 * (2 * (Real.pi : ℂ) * ((k : ℂ) + 1) * (t : ℂ)) := by ring
      _ = _ := by rw [I_sq]; ring
  rw [hq]
  push_cast
  simp only [B257.linkE32, Complex.ofReal_exp]

theorem actual_E34_central_zero : actualE34AnalyticL 1 = 0 := by
  unfold actualE34AnalyticL mellin
  simp only [sub_self, cpow_zero, one_smul]
  have h : (∫ t : ℝ in Ioi 0, heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi) t) =
      GapP.φ (L41.qser (fun n => actualQuadraticCharacter136 (n : ZMod 136) * B257.linkE32 n)) 0 := by
    unfold GapP.φ
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simpa using actual_heat_eq_ray t
  rw [h,twisted_ray_zero,zero_mul]

end E34Central
#print axioms E34Central.boundary_period_zero
#print axioms E34Central.twisted_ray_zero
#print axioms E34Central.actual_heat_eq_ray
#print axioms E34Central.actual_E34_central_zero
