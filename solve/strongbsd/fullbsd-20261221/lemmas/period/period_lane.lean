import Mathlib

/-! period_lane (/solve run 2, 12-22): RS59b's rank-0 goal `0 < period E`, on plain Mathlib d13f23b7.
The definitions below are the frozen statement's own (Frozen_fullBSD_Q.lean lines 25-64, FormalConjectures
3858303e), copied verbatim so the lemma drops into the whole proof unchanged. -/

noncomputable section

namespace WeierstrassCurve

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

noncomputable def minimalDiscriminantExponent (W : WeierstrassCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
    (v.adicCompletion K) ((W⁄(v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat

noncomputable def minimalDiscriminant (W : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ W.minimalDiscriminantExponent v

end WeierstrassCurve

namespace WeierstrassCurve

section Real
variable (W : WeierstrassCurve ℝ)
def realPeriodIntegrand (x : ℝ) : ℝ := (√(W.Ψ₂Sq.eval x))⁻¹
def realPeriod : ℝ := 2 * ∫ x, W.realPeriodIntegrand x
end Real

section Complex
variable (W : WeierstrassCurve ℂ)
def complexPeriodIntegrand (x : ℂ) : ℝ := ‖W.Ψ₂Sq.eval x‖⁻¹
def complexPeriod : ℝ := 4 * ∫ x : ℂ, W.complexPeriodIntegrand x
end Complex

section NumberField
open scoped Classical in
def period {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) : ℝ :=
  (|(Algebra.norm ℚ E.Δ : ℝ)| / E.minimalDiscriminant.absNorm) ^ (1 / 12 : ℝ) *
    ∏ v : NumberField.InfinitePlace K,
      if hv : v.IsReal then (E.map <| NumberField.InfinitePlace.embedding_of_isReal hv).realPeriod
        else (E.map v.embedding).complexPeriod
end NumberField

end WeierstrassCurve

namespace PeriodLane

open WeierstrassCurve NumberField

/-- The minimal discriminant ideal is never zero: a finite product of powers of nonzero primes (and `1` if the
support were infinite, by the `finprod` convention). -/
theorem minimalDiscriminant_ne_bot {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.minimalDiscriminant ≠ ⊥ := by
  unfold WeierstrassCurve.minimalDiscriminant
  exact finprod_ne_zero fun v => pow_ne_zero _ v.ne_bot

/-- The discriminant-ratio factor of the global period is positive. -/
theorem period_disc_factor_pos (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    0 < (|(Algebra.norm ℚ E.Δ : ℝ)| / E.minimalDiscriminant.absNorm) ^ (1 / 12 : ℝ) := by
  apply Real.rpow_pos_of_pos
  apply div_pos
  · have hΔ : E.Δ ≠ 0 := ‹E.IsElliptic›.isUnit.ne_zero
    rw [abs_pos]
    first
      | simpa [Algebra.norm_self] using hΔ
      | exact_mod_cast (by simpa [Algebra.norm_self] using hΔ)
  · have h : E.minimalDiscriminant.absNorm ≠ 0 := fun h0 =>
      minimalDiscriminant_ne_bot E (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.pos_of_ne_zero h

/-- The integrand of the real period is nonnegative. -/
theorem realPeriodIntegrand_nonneg (W : WeierstrassCurve ℝ) (x : ℝ) : 0 ≤ W.realPeriodIntegrand x := by
  unfold WeierstrassCurve.realPeriodIntegrand
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- The integrand of the real period is nonzero on a whole ray: `Ψ₂² = 4x³ + …` has leading coefficient 4, so it
tends to `+∞`, and past some `R` its square root is positive. Hence the support has infinite (so positive) measure. -/
theorem realPeriod_support_pos (W : WeierstrassCurve ℝ) :
    0 < MeasureTheory.volume (Function.support W.realPeriodIntegrand) := by
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hdeg : 0 < W.Ψ₂Sq.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (W.natDegree_Ψ₂Sq_pos h4)
  have ht : Filter.Tendsto (fun x => W.Ψ₂Sq.eval x) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hdeg (by rw [W.leadingCoeff_Ψ₂Sq h4]; norm_num)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_gt_atTop 0))
  have hsub : Set.Ioi R ⊆ Function.support W.realPeriodIntegrand := fun x hx => by
    show W.realPeriodIntegrand x ≠ 0
    unfold WeierstrassCurve.realPeriodIntegrand
    exact inv_ne_zero (Real.sqrt_pos.mpr (hR x (le_of_lt hx))).ne'
  calc (0 : ENNReal) < MeasureTheory.volume (Set.Ioi R) := by
        rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
    _ ≤ MeasureTheory.volume (Function.support W.realPeriodIntegrand) := MeasureTheory.measure_mono hsub

/-- Past `M = 1 + |b₂| + 2|b₄| + |b₆|` the cubic dominates `x³`: `Ψ₂²(x) = 4x³ + b₂x² + 2b₄x + b₆ ≥ x³`. -/
theorem Ψ₂Sq_ge_cube (W : WeierstrassCurve ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x, M ≤ x → x ^ 3 ≤ W.Ψ₂Sq.eval x := by
  refine ⟨1 + |W.b₂| + 2 * |W.b₄| + |W.b₆|, by
    linarith [abs_nonneg W.b₂, abs_nonneg W.b₄, abs_nonneg W.b₆], fun x hx => ?_⟩
  have hS : |W.b₂| + 2 * |W.b₄| + |W.b₆| ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith [abs_nonneg W.b₂, abs_nonneg W.b₄, abs_nonneg W.b₆]
  have hx0 : 0 ≤ x := by linarith
  have hxx : x ≤ x ^ 2 := by nlinarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have e2 : -(|W.b₂| * x ^ 2) ≤ W.b₂ * x ^ 2 := by
    have := neg_abs_le W.b₂; nlinarith [sq_nonneg x]
  have e4 : -(2 * |W.b₄| * x ^ 2) ≤ 2 * W.b₄ * x := by
    have h1 := neg_abs_le W.b₄
    have h2 : 0 ≤ |W.b₄| := abs_nonneg _
    nlinarith
  have e6 : -(|W.b₆| * x ^ 2) ≤ W.b₆ := by
    have h1 := neg_abs_le W.b₆
    have h2 : 0 ≤ |W.b₆| := abs_nonneg _
    nlinarith
  have hmain : (|W.b₂| + 2 * |W.b₄| + |W.b₆|) * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right hS (by positivity)
  have hev : W.Ψ₂Sq.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
    simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hev]
  nlinarith

/-- The real-period integrand is integrable on the tail `(M, ∞)`: there it is at most `x ^ (-3/2)`. -/
theorem realPeriodIntegrand_integrableOn_tail (W : WeierstrassCurve ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ MeasureTheory.IntegrableOn W.realPeriodIntegrand (Set.Ioi M) := by
  obtain ⟨M, hM1, hM⟩ := Ψ₂Sq_ge_cube W
  refine ⟨M, hM1, ?_⟩
  have hpow : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Set.Ioi M) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
  refine hpow.mono' ?_ ?_
  · exact ((Real.continuous_sqrt.comp (Polynomial.continuous _)).measurable.inv).aestronglyMeasurable.restrict
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx : M < x := hx
    have hx0 : 0 < x := by linarith
    have hc : x ^ 3 ≤ W.Ψ₂Sq.eval x := hM x hx.le
    have hpos : 0 < Real.sqrt (x ^ 3) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (realPeriodIntegrand_nonneg W x)]
    unfold WeierstrassCurve.realPeriodIntegrand
    calc (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ ≤ (Real.sqrt (x ^ 3))⁻¹ :=
          inv_anti₀ hpos (Real.sqrt_le_sqrt hc)
      _ = x ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.rpow_neg hx0.le]
          norm_num

/-- The explicit cutoff `M = 1 + |b₂| + 2|b₄| + |b₆|` used on both sides. -/
def bigM (W : WeierstrassCurve ℝ) : ℝ := 1 + |W.b₂| + 2 * |W.b₄| + |W.b₆|

theorem one_le_bigM (W : WeierstrassCurve ℝ) : 1 ≤ bigM W := by
  unfold bigM; linarith [abs_nonneg W.b₂, abs_nonneg W.b₄, abs_nonneg W.b₆]

theorem Ψ₂Sq_eval (W : WeierstrassCurve ℝ) (x : ℝ) :
    W.Ψ₂Sq.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- `Ψ₂²(x) ≥ x³` from the explicit cutoff `bigM` on. -/
theorem Ψ₂Sq_ge_cube_bigM (W : WeierstrassCurve ℝ) (x : ℝ) (hx : bigM W ≤ x) : x ^ 3 ≤ W.Ψ₂Sq.eval x := by
  unfold bigM at hx
  have hS : |W.b₂| + 2 * |W.b₄| + |W.b₆| ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith [abs_nonneg W.b₂, abs_nonneg W.b₄, abs_nonneg W.b₆]
  have hxx : x ≤ x ^ 2 := by nlinarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have e2 : -(|W.b₂| * x ^ 2) ≤ W.b₂ * x ^ 2 := by
    have := neg_abs_le W.b₂; nlinarith [sq_nonneg x]
  have e4 : -(2 * |W.b₄| * x ^ 2) ≤ 2 * W.b₄ * x := by
    have h1 := neg_abs_le W.b₄
    have h2 : 0 ≤ |W.b₄| := abs_nonneg _
    nlinarith
  have e6 : -(|W.b₆| * x ^ 2) ≤ W.b₆ := by
    have h1 := neg_abs_le W.b₆
    have h2 : 0 ≤ |W.b₆| := abs_nonneg _
    nlinarith
  have hmain : (|W.b₂| + 2 * |W.b₄| + |W.b₆|) * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right hS (by positivity)
  rw [Ψ₂Sq_eval]
  nlinarith

/-- Left of `-M` the cubic is negative (`Ψ₂²(x) ≤ 3x³ < 0`), so the real-period integrand is `0` there. -/
theorem Ψ₂Sq_neg_left (W : WeierstrassCurve ℝ) (x : ℝ) (hx : x ≤ -bigM W) : W.Ψ₂Sq.eval x < 0 := by
  have hM := one_le_bigM W
  unfold bigM at hx
  set y := -x with hy
  have hS : |W.b₂| + 2 * |W.b₄| + |W.b₆| ≤ y := by linarith
  have hy1 : 1 ≤ y := by linarith [abs_nonneg W.b₂, abs_nonneg W.b₄, abs_nonneg W.b₆]
  have hyy : y ≤ y ^ 2 := by nlinarith
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have e2 : W.b₂ * y ^ 2 ≤ |W.b₂| * y ^ 2 := by
    have := le_abs_self W.b₂; nlinarith [sq_nonneg y]
  have e4 : -(2 * W.b₄ * y) ≤ 2 * |W.b₄| * y ^ 2 := by
    have h1 := neg_abs_le W.b₄
    have h2 : 0 ≤ |W.b₄| := abs_nonneg _
    nlinarith
  have e6 : W.b₆ ≤ |W.b₆| * y ^ 2 := by
    have h1 := le_abs_self W.b₆
    have h2 : 0 ≤ |W.b₆| := abs_nonneg _
    nlinarith
  have hmain : (|W.b₂| + 2 * |W.b₄| + |W.b₆|) * y ^ 2 ≤ y * y ^ 2 :=
    mul_le_mul_of_nonneg_right hS (by positivity)
  have hx' : x = -y := by rw [hy]; ring
  rw [Ψ₂Sq_eval, hx']
  nlinarith

theorem realPeriodIntegrand_eq_zero_left (W : WeierstrassCurve ℝ) (x : ℝ) (hx : x ≤ -bigM W) :
    W.realPeriodIntegrand x = 0 := by
  unfold WeierstrassCurve.realPeriodIntegrand
  rw [Real.sqrt_eq_zero'.mpr (Ψ₂Sq_neg_left W x hx).le, inv_zero]

/-- Integrability of the real-period integrand reduces to the bounded interval `(-M, M]`: it is `0` on
`(-∞, -M]` and at most `x ^ (-3/2)` on `(M, ∞)`. -/
theorem realPeriodIntegrand_integrable_of_compact (W : WeierstrassCurve ℝ)
    (h : MeasureTheory.IntegrableOn W.realPeriodIntegrand (Set.Ioc (-bigM W) (bigM W))) :
    MeasureTheory.Integrable W.realPeriodIntegrand := by
  have hM := one_le_bigM W
  have hleft : MeasureTheory.IntegrableOn W.realPeriodIntegrand (Set.Iic (-bigM W)) :=
    (MeasureTheory.integrableOn_zero).congr_fun
      (fun x hx => (realPeriodIntegrand_eq_zero_left W x hx).symm) measurableSet_Iic
  have hright : MeasureTheory.IntegrableOn W.realPeriodIntegrand (Set.Ioi (bigM W)) := by
    have hpow : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Set.Ioi (bigM W)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
    refine hpow.mono' ?_ ?_
    · exact ((Real.continuous_sqrt.comp (Polynomial.continuous _)).measurable.inv).aestronglyMeasurable.restrict
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hx : bigM W < x := hx
      have hx0 : 0 < x := by linarith
      have hc : x ^ 3 ≤ W.Ψ₂Sq.eval x := Ψ₂Sq_ge_cube_bigM W x hx.le
      have hpos : 0 < Real.sqrt (x ^ 3) := Real.sqrt_pos.mpr (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (realPeriodIntegrand_nonneg W x)]
      unfold WeierstrassCurve.realPeriodIntegrand
      calc (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ ≤ (Real.sqrt (x ^ 3))⁻¹ :=
            inv_anti₀ hpos (Real.sqrt_le_sqrt hc)
        _ = x ^ (-(3 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.rpow_neg hx0.le]
            norm_num
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := bigM W),
    ← Set.Iic_union_Ioc_eq_Iic (show -bigM W ≤ bigM W by linarith)]
  exact (hleft.union h).union hright

/-- The derivative of `x ↦ Ψ₂²(x)`: `12x² + 2b₂x + 2b₄`. -/
def dΨ₂Sq (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ := 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄

theorem hasDerivAt_Ψ₂Sq (W : WeierstrassCurve ℝ) (x : ℝ) :
    HasDerivAt (fun t => W.Ψ₂Sq.eval t) (dΨ₂Sq W x) x := by
  have h : (fun t => W.Ψ₂Sq.eval t) = fun t => 4 * t ^ 3 + W.b₂ * t ^ 2 + 2 * W.b₄ * t + W.b₆ := by
    funext t; exact Ψ₂Sq_eval W t
  rw [h]
  have := ((((hasDerivAt_pow 3 x).const_mul 4).add ((hasDerivAt_pow 2 x).const_mul W.b₂)).add
    ((hasDerivAt_id x).const_mul (2 * W.b₄))).add_const W.b₆
  convert this using 1
  · funext t; simp
  · unfold dΨ₂Sq; simp; ring

/-- **Simple roots.** On an elliptic curve over ℝ every real root of `Ψ₂²` is simple: at a root `x₀` the point
`(x₀, -(a₁x₀ + a₃)/2)` lies on the curve, so it is nonsingular; its `y`-partial vanishes, so its `x`-partial does not,
and `Ψ₂²'(x₀) = -4 · W_X(x₀, y₀)`. -/
theorem dΨ₂Sq_ne_zero_of_root (W : WeierstrassCurve ℝ) [W.IsElliptic] (x₀ : ℝ) (h : W.Ψ₂Sq.eval x₀ = 0) :
    dΨ₂Sq W x₀ ≠ 0 := by
  set y₀ : ℝ := -(W.a₁ * x₀ + W.a₃) / 2 with hy₀
  have hΨ := h
  rw [Ψ₂Sq_eval] at hΨ
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hΨ
  have heq : W.toAffine.Equation x₀ y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff']
    rw [hy₀]
    linear_combination (-1 / 4 : ℝ) * hΨ
  have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular (W := W.toAffine)).mp heq
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hns
  have hY : 2 * y₀ + W.toAffine.a₁ * x₀ + W.toAffine.a₃ = 0 := by
    show 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0
    rw [hy₀]; ring
  rcases hns.2 with hX | hY'
  · intro hd
    apply hX
    unfold dΨ₂Sq at hd
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hd
    show W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄) = 0
    rw [hy₀]
    linear_combination (-1 / 4 : ℝ) * hd
  · exact absurd hY hY'

/-- Near a simple root the cubic grows at least linearly: `|Ψ₂²(x)| ≥ (|d|/2)·|x - x₀|` on a neighbourhood. -/
theorem abs_Ψ₂Sq_ge_near_root (W : WeierstrassCurve ℝ) (x₀ : ℝ) (h : W.Ψ₂Sq.eval x₀ = 0)
    (hd : dΨ₂Sq W x₀ ≠ 0) :
    ∀ᶠ x in nhds x₀, |dΨ₂Sq W x₀| / 2 * |x - x₀| ≤ |W.Ψ₂Sq.eval x| := by
  have hlo := (hasDerivAt_iff_isLittleO.mp (hasDerivAt_Ψ₂Sq W x₀))
  have hc : 0 < |dΨ₂Sq W x₀| / 2 := by positivity
  filter_upwards [hlo.def hc] with x hx
  rw [h, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hx
  have h1 : |(x - x₀) * dΨ₂Sq W x₀| = |x - x₀| * |dΨ₂Sq W x₀| := abs_mul _ _
  have h2 := abs_sub_abs_le_abs_sub ((x - x₀) * dΨ₂Sq W x₀) (W.Ψ₂Sq.eval x)
  rw [abs_sub_comm] at h2
  nlinarith [abs_nonneg (x - x₀), abs_nonneg (dΨ₂Sq W x₀)]

theorem measurable_realPeriodIntegrand (W : WeierstrassCurve ℝ) : Measurable W.realPeriodIntegrand :=
  (Real.continuous_sqrt.comp (Polynomial.continuous _)).measurable.inv

/-- `|x - x₀| ^ r` is integrable on `(x₀ - 1, x₀ + 1)` for `-1 < r` (shift of `y ^ r` on `(0, 1)`, both sides). -/
theorem integrableOn_abs_sub_rpow (x₀ r : ℝ) (hr : -1 < r) :
    MeasureTheory.IntegrableOn (fun x => |x - x₀| ^ r) (Set.Ioo (x₀ - 1) (x₀ + 1)) := by
  have h1 : IntervalIntegrable (fun y : ℝ => y ^ r) MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hR : MeasureTheory.IntegrableOn (fun x => |x - x₀| ^ r) (Set.Ioc x₀ (x₀ + 1)) := by
    have h2 := h1.comp_sub_right x₀
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at h2
    have hs : Set.Ioc (0 + x₀) (1 + x₀) = Set.Ioc x₀ (x₀ + 1) := by rw [zero_add, add_comm]
    rw [hs] at h2
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp only
    rw [abs_of_pos (by linarith [hx.1])]
  have hL : MeasureTheory.IntegrableOn (fun x => |x - x₀| ^ r) (Set.Ioc (x₀ - 1) x₀) := by
    have h2 := (h1.comp_sub_left x₀).symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at h2
    have hs : Set.Ioc (x₀ - 1) (x₀ - 0) = Set.Ioc (x₀ - 1) x₀ := by rw [sub_zero]
    rw [hs] at h2
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp only
    rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
  have hU : Set.Ioo (x₀ - 1) (x₀ + 1) ⊆ Set.Ioc (x₀ - 1) x₀ ∪ Set.Ioc x₀ (x₀ + 1) := by
    intro x hx
    rcases le_or_gt x x₀ with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  exact (hL.union hR).mono_set hU

/-- **Local integrability at every point** of the real line, for an elliptic curve over ℝ: where `Ψ₂² < 0` the
integrand is `0`; where `Ψ₂² > 0` it is bounded; at a (simple) root it is `≤ C·|x - x₀|^(-1/2)`. -/
theorem realPeriodIntegrand_locallyIntegrable (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    MeasureTheory.LocallyIntegrable W.realPeriodIntegrand := by
  intro x₀
  have hcont : Continuous fun t => W.Ψ₂Sq.eval t := Polynomial.continuous _
  have hmeas := measurable_realPeriodIntegrand W
  rcases lt_trichotomy (W.Ψ₂Sq.eval x₀) 0 with hneg | hzero | hpos
  · -- negative: the integrand vanishes on the open set {Ψ₂² < 0}
    refine ⟨{x | W.Ψ₂Sq.eval x < 0}, (isOpen_lt hcont continuous_const).mem_nhds hneg, ?_⟩
    refine (MeasureTheory.integrableOn_zero).congr_fun (fun x hx => ?_)
      (isOpen_lt hcont continuous_const).measurableSet
    show (0 : ℝ) = W.realPeriodIntegrand x
    unfold WeierstrassCurve.realPeriodIntegrand
    rw [Real.sqrt_eq_zero'.mpr (le_of_lt hx), inv_zero]
  · -- a root: simple, so the integrand is at most C·|x - x₀|^(-1/2) nearby
    have hd := dΨ₂Sq_ne_zero_of_root W x₀ hzero
    set c := |dΨ₂Sq W x₀| / 2 with hc
    have hc0 : 0 < c := by positivity
    have hev := abs_Ψ₂Sq_ge_near_root W x₀ hzero hd
    have hU : {x | c * |x - x₀| ≤ |W.Ψ₂Sq.eval x|} ∩ Set.Ioo (x₀ - 1) (x₀ + 1) ∈ nhds x₀ :=
      Filter.inter_mem hev (Ioo_mem_nhds (by linarith) (by linarith))
    refine ⟨_, hU, ?_⟩
    have hbig : MeasureTheory.IntegrableOn (fun x => c ^ (-(1 / 2 : ℝ)) * |x - x₀| ^ (-(1 / 2 : ℝ)))
        (Set.Ioo (x₀ - 1) (x₀ + 1)) :=
      (integrableOn_abs_sub_rpow x₀ _ (by norm_num)).const_mul _
    refine (hbig.mono_set Set.inter_subset_right).mono' hmeas.aestronglyMeasurable.restrict ?_
    refine (MeasureTheory.ae_restrict_iff' ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      measurableSet_Ioo)).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (realPeriodIntegrand_nonneg W x)]
    unfold WeierstrassCurve.realPeriodIntegrand
    rcases le_or_gt (W.Ψ₂Sq.eval x) 0 with hle | hgt
    · rw [Real.sqrt_eq_zero'.mpr hle, inv_zero]; positivity
    · have hx1 : c * |x - x₀| ≤ W.Ψ₂Sq.eval x := by
        have h1 : c * |x - x₀| ≤ |W.Ψ₂Sq.eval x| := hx.1
        rwa [abs_of_pos hgt] at h1
      have hxne : x ≠ x₀ := fun h => by rw [h, hzero] at hgt; exact lt_irrefl _ hgt
      have hpos : 0 < c * |x - x₀| := mul_pos hc0 (abs_pos.mpr (sub_ne_zero.mpr hxne))
      calc (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ ≤ (Real.sqrt (c * |x - x₀|))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hx1)
        _ = c ^ (-(1 / 2 : ℝ)) * |x - x₀| ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.mul_rpow hc0.le (abs_nonneg _)]
  · -- positive: the integrand is bounded by (√(Ψ₂²(x₀)/2))⁻¹ near x₀
    set m := W.Ψ₂Sq.eval x₀ / 2 with hm
    have hm0 : 0 < m := by positivity
    have hU : {x | m < W.Ψ₂Sq.eval x} ∩ Set.Ioo (x₀ - 1) (x₀ + 1) ∈ nhds x₀ :=
      Filter.inter_mem ((isOpen_lt continuous_const hcont).mem_nhds (by show m < _; linarith))
        (Ioo_mem_nhds (by linarith) (by linarith))
    refine ⟨_, hU, ?_⟩
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (Real.sqrt m)⁻¹) (Set.Ioo (x₀ - 1) (x₀ + 1)) :=
      MeasureTheory.integrableOn_const (by simp)
    refine (hconst.mono_set Set.inter_subset_right).mono' hmeas.aestronglyMeasurable.restrict ?_
    refine (MeasureTheory.ae_restrict_iff' ((isOpen_lt continuous_const hcont).measurableSet.inter
      measurableSet_Ioo)).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (realPeriodIntegrand_nonneg W x)]
    unfold WeierstrassCurve.realPeriodIntegrand
    exact inv_anti₀ (Real.sqrt_pos.mpr hm0) (Real.sqrt_le_sqrt hx.1.le)

/-- **The real-period integrand is integrable** for every elliptic curve over ℝ. -/
theorem realPeriodIntegrand_integrable (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    MeasureTheory.Integrable W.realPeriodIntegrand :=
  realPeriodIntegrand_integrable_of_compact W
    (((realPeriodIntegrand_locallyIntegrable W).integrableOn_isCompact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self)

/-- The global period of an elliptic curve over ℚ is positive, given positivity of the real period of its
real model (the remaining analytic input: the integrand is integrable, `x ^ (-3/2)` at infinity and
`1/√` at the simple real roots of `Ψ₂²`, and positive on a ray). -/
theorem period_pos_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] : 0 < E.period := by
  unfold WeierstrassCurve.period
  apply mul_pos (period_disc_factor_pos E)
  apply Finset.prod_pos
  intro v _
  have hv : v.IsReal := Subsingleton.elim Rat.infinitePlace v ▸ Rat.isReal_infinitePlace
  rw [dif_pos hv]
  unfold WeierstrassCurve.realPeriod
  apply mul_pos two_pos
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (realPeriodIntegrand_nonneg _)
    (realPeriodIntegrand_integrable _)]
  exact realPeriod_support_pos _

end PeriodLane

#print axioms PeriodLane.period_pos_rat
#print axioms PeriodLane.realPeriodIntegrand_integrable
#print axioms PeriodLane.dΨ₂Sq_ne_zero_of_root
