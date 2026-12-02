import FormalConjectures.Millennium.BSD
import Mathlib
/-!
Coefficient-one normalization of an Euler product of arbitrary
arithmetic functions, assuming factor-one normalization only.
-/
namespace GPT6WeakBSD

open Filter

variable {ι : Type*}

local instance : UniformSpace (ArithmeticFunction ℤ) :=
  letI : UniformSpace ℤ := ⊥
  .comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance

private theorem tendsto_one_coeff_iff
    {f : ι → ArithmeticFunction ℤ} {F : Filter ι} {g : ArithmeticFunction ℤ} :
    Tendsto f F (nhds g) ↔ ∀ n, ∀ᶠ i in F, f i n = g n := by
  let : UniformSpace ℤ := ⊥
  have h : Topology.IsInducing ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) := ⟨rfl⟩
  simp [h.tendsto_nhds_iff, tendsto_pi_nhds]

theorem eulerProduct_coeff_one_of_factors_one
    (f : ι → ArithmeticFunction ℤ) (hf : ∀ i, (f i) 1 = 1) :
    (ArithmeticFunction.eulerProduct f) 1 = 1 := by
  classical
  have hfin (s : Finset ι) : (∏ i ∈ s, f i) 1 = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply_one, hf a, ih, one_mul]
  by_cases hm : Multipliable f
  · have key := (tendsto_one_coeff_iff.mp hm.hasProd) 1
    simp_rw [hfin] at key
    exact (Filter.eventually_const.mp key).symm
  · change (∏' i, f i) 1 = 1
    rw [tprod_eq_one_of_not_multipliable hm]
    simp

theorem elliptic_LFunction_coeff_one
    {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) : W.LFunction 1 = 1 := by
  unfold WeierstrassCurve.LFunction
  apply eulerProduct_coeff_one_of_factors_one
  intro p
  simp [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries]

open scoped Topology

theorem elliptic_finite_analytic_order
    {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (L : ℂ → ℂ)
    (hL : HasseWeil.HasAnalyticContinuation W L)
    (hs : LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) < ⊤) :
    ∃ r : ℕ, analyticOrderAt L 1 = r := by
  let a : ℕ → ℂ := ((↑) ∘ W.LFunction)
  have ha : a 1 ≠ 0 := by
    change (W.LFunction 1 : ℂ) ≠ 0
    rw [elliptic_LFunction_coeff_one]
    norm_num
  have hagree : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s := by
    intro s hRe
    simpa [a, WeierstrassCurve.LSeries] using hL.2 s hRe
  have hn : analyticOrderAt L 1 ≠ ⊤ := by
    intro ht
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hL.1).mp ht
    have hev : (fun t : ℝ => LSeries a (t : ℂ)) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with t ht
      rw [← hagree (t : ℂ) (by simpa using ht), hz]
      rfl
    have hlim := LSeries.tendsto_atTop hs
    have hzlim : Tendsto (fun t : ℝ => LSeries a (t : ℂ)) atTop (nhds 0) :=
      tendsto_const_nhds.congr' hev.symm
    exact ha (tendsto_nhds_unique hlim hzlim)
  cases h : analyticOrderAt L 1 with
  | top => exact False.elim (hn h)
  | coe n => exact ⟨n, rfl⟩

#print axioms GPT6WeakBSD.eulerProduct_coeff_one_of_factors_one
#print axioms GPT6WeakBSD.elliptic_finite_analytic_order
#print axioms GPT6WeakBSD.elliptic_LFunction_coeff_one

/-- A meromorphic continuation of a normalized elliptic Euler product cannot
    have infinite meromorphic order at the central point, assuming a finite
    abscissa of absolute convergence; no global analyticity is required. -/
theorem elliptic_finite_meromorphic_order
    {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation W L)
    (hs : LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) < ⊤) :
    meromorphicOrderAt L 1 ≠ ⊤ := by
  let a : ℕ → ℂ := ((↑) ∘ W.LFunction)
  have ha : a 1 = 1 := by
    change (W.LFunction 1 : ℂ) = 1
    rw [elliptic_LFunction_coeff_one]
    norm_num
  obtain ⟨B, hB, _⟩ := EReal.exists_between_coe_real hs
  have hNonzeroEvent : ∀ᶠ t : ℝ in atTop, LSeries a (t : ℂ) ≠ 0 := by
    have hane : a 1 ≠ 0 := by rw [ha]; norm_num
    exact (LSeries.tendsto_atTop hs).eventually_ne hane
  have hEvent : ∀ᶠ t : ℝ in atTop,
      (3/2 : ℝ) < t ∧ B < t ∧ LSeries a (t : ℂ) ≠ 0 :=
    (eventually_gt_atTop (3/2 : ℝ)).and
      ((eventually_gt_atTop B).and hNonzeroEvent)
  obtain ⟨t, htRight, htB, htNonzero⟩ := hEvent.exists
  have habs : LSeries.abscissaOfAbsConv a < (t : ℂ).re := by
    exact hB.trans (by exact_mod_cast htB)
  have hA : AnalyticAt ℂ (LSeries a) (t : ℂ) :=
    (LSeries_analyticOnNhd a) (t : ℂ) habs
  have hloc : L =ᶠ[nhds (t : ℂ)] LSeries a := by
    filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds
      (by simpa using htRight)] with z hz
    simpa [a, WeierstrassCurve.LSeries] using hL.2 z hz
  have horder0 : meromorphicOrderAt L (t : ℂ) = 0 := by
    rw [meromorphicOrderAt_congr (hloc.filter_mono nhdsWithin_le_nhds),
      hA.meromorphicOrderAt_eq, hA.analyticOrderAt_eq_zero.mpr htNonzero]
    rfl
  have hsnot : meromorphicOrderAt L (t : ℂ) ≠ ⊤ := by
    rw [horder0]
    exact WithTop.coe_ne_top
  exact (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall).mp
    ⟨(t : ℂ), hsnot⟩ 1

#print axioms elliptic_finite_meromorphic_order
end GPT6WeakBSD
