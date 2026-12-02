import FormalConjectures.WeakBSDPriv.E32Close
/-! E9L: the completed L-function of y^2 = x^3 - 9x (conductor 288) as the χ12-twist of the 32a1 CM form,
built from 18 scaled CM theta blocks, matched to Mathlib's L-series on Re s > 3/2. Reuses the E32 close
(cached module) and the 36a1 scaled-pair machinery (copied verbatim below). -/
set_option linter.style.longLine false
set_option linter.unusedVariables false

open HurwitzZeta
set_option maxHeartbeats 1000000

theorem theta_product_hasSumS (a b α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * (α * t)) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * (β * t))))
      (evenKernel (a : UnitAddCircle) (α * t) * oddKernel (b : UnitAddCircle) (β * t)) := by
  have h1 := hasSum_int_evenKernel a (mul_pos hα ht)
  have h2 := hasSum_int_oddKernel b (mul_pos hβ ht)
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * (α * t))‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * (β * t))‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

theorem theta_product_mellinS (a b α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + b : ℝ) : ℂ)‖ /
      (Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2)) ^ s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * (((mn.2 : ℝ) + b : ℝ) : ℂ) /
        ((Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2) : ℝ) : ℂ) ^ s)
      (mellin (fun t => ((evenKernel (a : UnitAddCircle) (α * t) *
        oddKernel (b : UnitAddCircle) (β * t) : ℝ) : ℂ)) s) := by
  refine hasSum_mellin (a := fun mn : ℤ × ℤ => (((mn.2 : ℝ) + b : ℝ) : ℂ))
    (p := fun mn : ℤ × ℤ => Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2)) ?_ hs ?_ hsum
  · intro mn
    by_cases h : ((mn.2 : ℝ) + b) = 0
    · left; simp [h]
    · right
      have : 0 < ((mn.2 : ℝ) + b) ^ 2 := by positivity
      have : 0 ≤ ((mn.1 : ℝ) + a) ^ 2 := sq_nonneg _
      positivity
  · intro t ht
    have h := (theta_product_hasSumS a b α β hα hβ (t := t) ht)
    have h' := (Complex.ofRealCLM.hasSum h)
    convert h' using 1
    funext mn
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [show (-((Real.pi : ℂ) * ((α : ℂ) * ((mn.1 : ℂ) + a) ^ 2 + (β : ℂ) * ((mn.2 : ℂ) + b) ^ 2)) * (t : ℂ)) =
      (-(Real.pi : ℂ) * ((mn.1 : ℂ) + a) ^ 2 * ((α : ℂ) * (t : ℂ))) +
        (-(Real.pi : ℂ) * ((mn.2 : ℂ) + b) ^ 2 * ((β : ℂ) * (t : ℂ))) by ring,
      Complex.exp_add]
    ring
    all_goals first | rfl | simp



open HurwitzZeta Filter Asymptotics

lemma isBigO_comp_mul {h : ℝ → ℝ} {c p : ℝ} (hc : 0 < c)
    (H : h =O[atTop] fun x => Real.exp (-p * x)) :
    (fun x => h (c * x)) =O[atTop] fun x => Real.exp (-(p * c) * x) := by
  have ht : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have := H.comp_tendsto ht
  simpa [Function.comp_def, mul_assoc, neg_mul] using this

lemma isBigO_sub_comp_mul {h : ℝ → ℝ} {c p d : ℝ} (hc : 0 < c)
    (H : (fun x => h x - d) =O[atTop] fun x => Real.exp (-p * x)) :
    (fun x => h (c * x) - d) =O[atTop] fun x => Real.exp (-(p * c) * x) :=
  isBigO_comp_mul (h := fun x => h x - d) hc H

noncomputable def cmFEPairS (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) : WeakFEPair ℂ where
  f x := ((evenKernel a (α * x) * oddKernel b (β * x) : ℝ) : ℂ)
  g x := ((α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2) *
      (cosKernel a (α⁻¹ * x) * sinKernel b (β⁻¹ * x)) : ℝ) : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_evenKernel a).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos hα hx)).mul
      ((continuousOn_oddKernel b).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos hβ hx)))).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul
      (((continuousOn_cosKernel a).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos (inv_pos.2 hα) hx)).mul
      ((continuousOn_sinKernel b).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos (inv_pos.2 hβ) hx))))).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    simp only [one_mul]
    have e1 : α * (1 / x) = 1 / (α⁻¹ * x) := by field_simp
    have e2 : β * (1 / x) = 1 / (β⁻¹ * x) := by field_simp
    rw [e1, e2, evenKernel_functional_equation, oddKernel_functional_equation, one_div_one_div,
      one_div_one_div]
    have ha : 0 < α⁻¹ * x := by positivity
    have hb : 0 < β⁻¹ * x := by positivity
    have key : 1 / (1 / (α⁻¹ * x)) ^ ((1 : ℝ) / 2) * (1 / (1 / (β⁻¹ * x)) ^ ((3 : ℝ) / 2)) =
        x ^ (2 : ℝ) * (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2)) := by
      rw [Real.div_rpow zero_le_one ha.le, Real.div_rpow zero_le_one hb.le, Real.one_rpow, Real.one_rpow, one_div_one_div, one_div_one_div, Real.mul_rpow (by positivity) hx'.le,
        Real.mul_rpow (by positivity) hx'.le, Real.inv_rpow hα.le, Real.inv_rpow hβ.le,
        ← Real.rpow_neg hα.le, ← Real.rpow_neg hβ.le]
      have : x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) = x ^ (2 : ℝ) := by
        rw [← Real.rpow_add hx']; norm_num
      rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring, show -((3 : ℝ) / 2) = -(3 : ℝ) / 2 by ring]
      calc _ = (x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2)) * (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2)) := by ring
        _ = _ := by rw [this]
    push_cast
    rw [smul_eq_mul]
    have : (1 / (1 / (α⁻¹ * x)) ^ ((1 : ℝ) / 2) * cosKernel a (α⁻¹ * x)) *
        (1 / (1 / (β⁻¹ * x)) ^ ((3 : ℝ) / 2) * sinKernel b (β⁻¹ * x)) =
        x ^ (2 : ℝ) * (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2) *
          (cosKernel a (α⁻¹ * x) * sinKernel b (β⁻¹ * x))) := by
      calc _ = (1 / (1 / (α⁻¹ * x)) ^ ((1 : ℝ) / 2) * (1 / (1 / (β⁻¹ * x)) ^ ((3 : ℝ) / 2))) *
            (cosKernel a (α⁻¹ * x) * sinKernel b (β⁻¹ * x)) := by ring
        _ = _ := by rw [key]; ring
    exact_mod_cast this
  hf_top r := by
    obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub a
    obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel b
    exact decay_mul (bounded_of_sub_exp (mul_pos hp hα) (isBigO_sub_comp_mul hα hE))
      (mul_pos hq hβ) (isBigO_comp_mul hβ hO) r
  hg_top r := by
    obtain ⟨p, hp, hC⟩ := isBigO_atTop_cosKernel_sub a
    obtain ⟨q, hq, hS⟩ := isBigO_atTop_sinKernel b
    have hu := bounded_of_sub_exp (mul_pos hp (inv_pos.2 hα)) (isBigO_sub_comp_mul (inv_pos.2 hα) hC)
    have hv := isBigO_comp_mul (inv_pos.2 hβ) hS
    have hv' := hv.const_mul_left (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2))
    have := decay_mul hu (mul_pos hq (inv_pos.2 hβ)) hv' r
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

theorem cmFEPairS_differentiable (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (s : ℂ) :
    DifferentiableAt ℂ (cmFEPairS a b α β hα hβ).Λ s :=
  (cmFEPairS a b α β hα hβ).differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)



/-- SUM-OF-BLOCKS template for a character-twisted CM L-function: a finite family of scaled CM pairs,
    block i with shifts (a i, b i) and complex weight w i (e.g. χ_n of the residue class). -/
noncomputable def blockLambda {ι : Type*} (S : Finset ι) (w : ι → ℂ) (a b : ι → UnitAddCircle)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (s : ℂ) : ℂ :=
  ∑ i ∈ S, w i * (cmFEPairS (a i) (b i) α β hα hβ).Λ s

/-- Every block sum is entire (the first analytic wall of the twisted close, for ANY weights and shifts). -/
theorem blockLambda_differentiable {ι : Type*} (S : Finset ι) (w : ι → ℂ) (a b : ι → UnitAddCircle)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Differentiable ℂ (blockLambda S w a b α β hα hβ) := by
  intro s
  unfold blockLambda
  exact DifferentiableAt.fun_sum (fun i _ =>
    (differentiableAt_const _).mul (cmFEPairS_differentiable _ _ _ _ _ _ s))

open IsDedekindDomain WithZero IsDiscreteValuationRing



theorem pow12_ne_exp_n (x : ℤᵐ⁰) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n) : x ^ 12 ≠ exp n := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := n)).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    apply hn
    refine ⟨WithZero.log x, ?_⟩
    rw [← this, nsmul_eq_mul]
    push_cast
    ring

section redC
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem val_Δ_vc_ne_one_gen (W : WeierstrassCurve K) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n))
    (C : WeierstrassCurve.VariableChange K) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ ≠ 1 := by
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hW]
  intro h
  apply pow12_ne_exp_n (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ)) n hn
  have h6 : exp (-n) * exp n = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 12 *
        (exp (-n) * exp n) := by rw [h6, mul_one]
    _ = exp n := by rw [← mul_assoc, h, one_mul]

theorem not_good_minimal_gen (W : WeierstrassCurve K) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n)) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  exact val_Δ_vc_ne_one_gen R W n hn hW _ h.goodReduction

theorem not_mult_c4_zero_vc (W : WeierstrassCurve K) (hc : W.c₄ = 0)
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) : False := by
  rw [WeierstrassCurve.variableChange_c₄, hc, mul_zero, map_zero] at hc'
  exact zero_ne_one hc'

theorem not_mult_minimal_c4 (W : WeierstrassCurve K) (hc : W.c₄ = 0) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := fun h =>
  not_mult_c4_zero_vc R W hc _ h.multiplicativeReduction
end redC

theorem dvr_val_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 3) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((3 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((3 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((3 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((3 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

/-! ## E9 (y^2 = x^3 - 9x): the χ12-twisted Gaussian-lattice L-function as 18 scaled CM blocks. -/

namespace E9L
open HurwitzZeta Filter Asymptotics

/-- χ12 = Kronecker symbol (12/·) = (3/·) on odd n, as a function of n mod 12. -/
def chi12Z (n : ℤ) : ℤ :=
  if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0

def chi12 (n : ℕ) : ℤ := chi12Z (n : ℤ)

lemma chi12Z_add12 (a k : ℤ) : chi12Z (a + 12 * k) = chi12Z a := by
  unfold chi12Z; rw [Int.add_mul_emod_self_left]

/-- block weight: residue class (r, q) of (x mod 12, y mod 12). -/
def W9 (r q : ℤ) : ℤ := if Normd r q then chi12Z (r ^ 2 + q ^ 2) else 0

/-- the twisted coefficient c9 n = χ12(n) · c32(n). -/
def c9 (n : ℕ) : ℤ := chi12 n * hc n

/-- the twisted lattice summand. -/
noncomputable def lat9 (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then ((chi12Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℂ) /
    (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) ^ s else 0

lemma c9_zero : c9 0 = 0 := by simp [c9, chi12, chi12Z]

theorem c9_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), lat9 s b = LSeries.term (fun m => (c9 m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (lat9 s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (lat9 s) b
        = ∑ b ∈ hcS n, ((chi12Z (n : ℤ) * b.1 : ℤ) : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold lat9
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c9 n : ℤ) : ℂ) = ∑ b ∈ hcS n, ((chi12Z (n : ℤ) * b.1 : ℤ) : ℂ) := by
      rw [c9, chi12, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c9_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold lat9
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c9_eq {s : ℂ} (hs : Summable (lat9 s)) :
    LSeries (fun m => (c9 m : ℂ)) s = ∑' ab, lat9 s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [c9_fiber_tsum] at h
  exact h.tsum_eq

/-! ### one scaled block, generic in the residue class (r, q), r odd -/

theorem blk_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r q : ℤ) :
    Summable fun mn : ℤ × ℤ => |((12 * mn.2 + r : ℤ) : ℝ)| /
      ((((12 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((12 * mn.1 + q : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![12 * mn.2 + r, 12 * mn.1 + q]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem blk_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 12 : ℝ) : ℂ) / ((Real.pi * (144 * (y / 12) ^ 2 + 144 * (x / 12) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (144 * (y / 12) ^ 2 + 144 * (x / 12) ^ 2) = Real.pi * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma blk_norm_term (m n r q : ℤ) (hr : r % 2 = 1) {σ : ℝ} :
    ‖(((n : ℝ) + (r : ℝ) / 12 : ℝ) : ℂ)‖ /
        (Real.pi * (144 * ((m : ℝ) + (q : ℝ) / 12) ^ 2 + 144 * ((n : ℝ) + (r : ℝ) / 12) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 12 *
        (|((12 * n + r : ℤ) : ℝ)| / ((((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (144 * ((m : ℝ) + (q : ℝ) / 12) ^ 2 + 144 * ((n : ℝ) + (r : ℝ) / 12) ^ 2) =
      Real.pi * ((((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + (r : ℝ) / 12 : ℝ) : ℂ)‖ = |((12 * n + r : ℤ) : ℝ)| / 12 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + (r : ℝ) / 12 = (12 * n + r) / 12 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((12 * n + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (12 * n + r : ℤ) ≠ 0 by omega)
    have : 0 < (((12 * n + r : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((12 * m + q : ℤ) : ℝ))]
  · have h2 : ((((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

/-- the block kernel: evenKernel in y (shift q/12), oddKernel in x (shift r/12), both scaled by 144. -/
noncomputable def blkK (r q : ℤ) (t : ℝ) : ℂ :=
  ((evenKernel ((((q : ℝ) / 12 : ℝ)) : UnitAddCircle) (144 * t) *
    oddKernel ((((r : ℝ) / 12 : ℝ)) : UnitAddCircle) (144 * t) : ℝ) : ℂ)

theorem blk_mellin (r q : ℤ) (hr : r % 2 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((12 * mn.2 + r : ℤ) : ℝ) : ℂ) /
          (((((12 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((12 * mn.1 + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (blkK r q) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (r : ℝ) / 12 : ℝ) : ℂ)‖ /
      (Real.pi * (144 * ((mn.1 : ℝ) + (q : ℝ) / 12) ^ 2 + 144 * ((mn.2 : ℝ) + (r : ℝ) / 12) ^ 2)) ^ s.re := by
    have := ((blk_summable hs r q).mul_left (Real.pi ^ (-s.re) / 12))
    refine this.congr fun mn => ?_
    rw [blk_norm_term _ _ _ _ hr]
  have h := theta_product_mellinS ((q : ℝ) / 12) ((r : ℝ) / 12) 144 144 (by norm_num) (by norm_num)
    (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((12 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((12 * mn.1 + q : ℤ) : ℝ)) ^ 2 := by
    have : ((12 * mn.2 + r : ℤ) : ℝ) ≠ 0 := by
      have : (12 * mn.2 + r : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := blk_term_scale (((12 * mn.2 + r : ℤ) : ℝ)) (((12 * mn.1 + q : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (r : ℝ) / 12) = ((12 * mn.2 + r : ℤ) : ℝ) / 12 := by push_cast; ring
  have e2 : Real.pi * (144 * ((mn.1 : ℝ) + (q : ℝ) / 12) ^ 2 + 144 * (((12 * mn.2 + r : ℤ) : ℝ) / 12) ^ 2) =
      Real.pi * (144 * (((12 * mn.1 + q : ℤ) : ℝ) / 12) ^ 2 + 144 * (((12 * mn.2 + r : ℤ) : ℝ) / 12) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! ### the residue-class split -/

/-- the 18 residue classes (x mod 12, y mod 12) carrying Normd (two of them have weight 0). -/
def S9 : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 12 ×ˢ Finset.Ico (0 : ℤ) 12).filter (fun i => Normd i.1 i.2)

lemma mem_S9 {i : ℤ × ℤ} : i ∈ S9 ↔ (0 ≤ i.1 ∧ i.1 < 12) ∧ (0 ≤ i.2 ∧ i.2 < 12) ∧ Normd i.1 i.2 := by
  unfold S9
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, and_assoc]

noncomputable def blkF (s : ℂ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℂ :=
  if (ab.1 % 12, ab.2 % 12) = i then lat9 s ab else 0

theorem lat9_eq_sum (s : ℂ) (ab : ℤ × ℤ) : lat9 s ab = ∑ i ∈ S9, blkF s i ab := by
  unfold blkF
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold lat9
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S9]
    unfold Normd at *
    simp only
    omega

lemma lat9_block (s : ℂ) (r q : ℤ) (hr : 0 ≤ r ∧ r < 12) (hq : 0 ≤ q ∧ q < 12) (m n : ℤ) :
    lat9 s (12 * n + r, 12 * m + q) = (W9 r q : ℂ) *
      ((((12 * n + r : ℤ) : ℝ) : ℂ) /
        (((((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s) := by
  have hN : Normd (12 * n + r) (12 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi12Z ((12 * n + r) ^ 2 + (12 * m + q) ^ 2) = chi12Z (r ^ 2 + q ^ 2) := by
    rw [show (12 * n + r) ^ 2 + (12 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 12 * (12 * n ^ 2 + 2 * n * r + 12 * m ^ 2 + 2 * m * q) by ring, chi12Z_add12]
  unfold lat9 W9
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

theorem blkF_hasSum {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ) (hi : i ∈ S9) :
    HasSum (blkF s i) ((W9 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S9] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  have hr2 : r % 2 = 1 := hN.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (12 * mn.2 + r, 12 * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hoff : ∀ ab ∉ Set.range e, blkF s (r, q) ab = 0 := by
    intro ab hab
    unfold blkF
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / 12, ab.1 / 12), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := ((blk_mellin r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (W9 r q : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkF s (r, q) (12 * mn.2 + r, 12 * mn.1 + q) = _
  unfold blkF
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), lat9_block s r q hr hq mn.1 mn.2]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]

theorem lat9_hasSum {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (lat9 s) (∑ i ∈ S9, (W9 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => blkF_hasSum hs i hi)
  convert h using 1
  funext ab
  exact lat9_eq_sum s ab

/-! ### the completed L-function: 18 weighted scaled CM pairs (blockLambda), times an entire normalizer -/

noncomputable def Lam9 (s : ℂ) : ℂ :=
  blockLambda S9 (fun i => (W9 i.1 i.2 : ℂ)) (fun i => ((((i.2 : ℝ) / 12 : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / 12 : ℝ)) : UnitAddCircle)) 144 144 (by norm_num) (by norm_num) s

theorem Lam9_differentiable : Differentiable ℂ Lam9 :=
  blockLambda_differentiable _ _ _ _ _ _ _ _

theorem Lam9_eq (s : ℂ) : Lam9 s = ∑ i ∈ S9, (W9 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s := by
  unfold Lam9 blockLambda
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

noncomputable def G9 (s : ℂ) : ℂ := 12 * Gnorm (Complex.log ((Real.pi : ℝ) : ℂ)) s

theorem G9_differentiable : Differentiable ℂ G9 :=
  (differentiable_const _).mul (Gnorm_differentiable _)

theorem E9_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    Lam9 s * G9 s = LSeries (fun n => (c9 n : ℂ)) s := by
  have H := lat9_hasSum hs
  rw [lseries_c9_eq H.summable, H.tsum_eq, Lam9_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  unfold G9 Gnorm
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

/-- THE ANALYTIC MATCH (no arithmetic input): an entire function equal to the χ12-twisted 32a Dirichlet
    series on Re s > 3/2. -/
theorem E9_analytic : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((chi12 n * hc n : ℤ) : ℂ)) s :=
  ⟨fun s => Lam9 s * G9 s, Lam9_differentiable.mul G9_differentiable, fun s hs => E9_hB hs⟩

end E9L


/-! ## E9 arithmetic: Mathlib's coefficients of y^2 = x^3 - 9x are χ12 · c32. -/

namespace E9L
open IsDedekindDomain IsDiscreteValuationRing WithZero

/-! ### χ12 is completely multiplicative -/

def chi12N (a : ℕ) : ℤ := if a = 1 ∨ a = 11 then 1 else if a = 5 ∨ a = 7 then -1 else 0

lemma chi12_eq (n : ℕ) : chi12 n = chi12N (n % 12) := by
  unfold chi12 chi12Z chi12N
  split_ifs <;> omega

lemma chi12N_mul : ∀ a b : Fin 12, chi12N ((a.val * b.val) % 12) = chi12N a.val * chi12N b.val := by
  decide

lemma chi12_mul (m n : ℕ) : chi12 (m * n) = chi12 m * chi12 n := by
  rw [chi12_eq, chi12_eq, chi12_eq, Nat.mul_mod]
  exact chi12N_mul ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨n % 12, Nat.mod_lt _ (by norm_num)⟩

lemma prime_mod12 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2' : ¬ 2 ∣ p := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd).symm
  have h3' : ¬ 3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm
  omega

lemma chi12_prime_pm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : chi12 p = 1 ∨ chi12 p = -1 := by
  rw [chi12_eq]
  rcases prime_mod12 p hp h2 h3 with h | h | h | h <;> rw [h] <;> decide

lemma chi12_pow_succ_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (j : ℕ) : chi12 (p ^ (j + 1)) = 0 := by
  rw [pow_succ, chi12_mul]
  rcases hp with rfl | rfl <;> simp [chi12_eq, chi12N]

/-! ### χ12(p) = (3/p), the Legendre symbol, at every prime p ≥ 5 -/

lemma qc3_11 : quadraticChar (ZMod 3) (((1 : ℤ) : ZMod 3) * ((1 : ℕ) : ZMod 3)) = 1 := by decide
lemma qc3_12 : quadraticChar (ZMod 3) (((1 : ℤ) : ZMod 3) * ((2 : ℕ) : ZMod 3)) = -1 := by decide
lemma qc3_m1 : quadraticChar (ZMod 3) (((-1 : ℤ) : ZMod 3) * ((1 : ℕ) : ZMod 3)) = -1 := by decide
lemma qc3_m2 : quadraticChar (ZMod 3) (((-1 : ℤ) : ZMod 3) * ((2 : ℕ) : ZMod 3)) = 1 := by decide

theorem q3 (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) :
    quadraticChar (ZMod p) 3 = if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h := quadraticChar_odd_prime hch (p := 3) (by norm_num) (by rw [ZMod.ringChar_zmod_n]; omega)
  rw [ZMod.card] at h
  have h3c : ((3 : ℕ) : ZMod p) = 3 := by norm_num
  rw [h3c] at h
  rw [h]
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h <;> omega
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : p.Prime)).1 hd; omega
    omega
  have hp3 : ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  rw [hp3]
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [if_pos (by omega)]; exact qc3_11
    · rw [if_neg (by omega)]; exact qc3_12
  · rw [ZMod.χ₄_nat_three_mod_four h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [if_neg (by omega)]; exact qc3_m1
    · rw [if_pos (by omega)]; exact qc3_m2

theorem chi12_eq_legendre (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    chi12 p = quadraticChar (ZMod p) 3 := by
  rw [q3 p h5, chi12_eq]
  rcases prime_mod12 p hp.out (by omega) (by omega) with h | h | h | h <;> rw [h] <;> decide

/-! ### the point count of y^2 = x^3 - 9x over F_p is the 3-twist of the 32a count -/

open Finset in
theorem card_affine_E9 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 9 * x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - 9 * x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 - 9 * x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 - 9 * x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - 9 * x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

theorem count_twist (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    (p : ℤ) - ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1)).card : ℤ)
      = chi12 p * hc p := by
  have hp2 : p ≠ 2 := by omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 h0
    omega
  have hS9 : S p 9 = quadraticChar (ZMod p) 3 * S p 1 := by
    have := S_congruent_twist p 3 h3
    norm_num at this
    exact this
  have hhc : hc p = - S p 1 := by
    have a := hcA6_odd_prime p hp2
    have b := card_affine_E32_jacobsthal p hp2
    rw [show hcA6 p = hc p from rfl] at a
    unfold S
    simp only [one_mul]
    linarith
  have hcnt := card_affine_E9 p hp2
  have hS : S p 9 = ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 9 * x) := rfl
  rw [hcnt, ← hS, hS9, hhc, chi12_eq_legendre p h5]
  ring

/-! ### E9 over ℚ: discriminant 2^6 3^6, c4 = 2^4 3^3 -/

def E9Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -9, 0⟩

theorem E9Q_Δ : E9Q.Δ = 46656 := by
  simp only [E9Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem E9Q_c₄ : E9Q.c₄ = 432 := by
  simp only [E9Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

instance E9_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (E9Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -9, 0⟩, by
    ext <;> simp [E9Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> first | rfl | (congr 1; norm_num) | norm_num | (simp only [map_neg, map_ofNat]) | (rw [map_ofNat]) | (rw [map_ofNat, map_ofNat]) | norm_cast⟩⟩

theorem not_in_of_23 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((46656 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
  intro h
  have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6
      ∈ w.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
  rcases w.isPrime.mem_or_mem h' with h2' | h3'
  · exact h2 (w.isPrime.mem_of_pow_mem 6 h2')
  · exact h3 (w.isPrime.mem_of_pow_mem 6 h3')

theorem E9_good_away_from_6 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hΔ6 : ((46656 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((E9Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (E9Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ]
    have := dvr_val_unit w hΔ6
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

open WeierstrassCurve in
theorem E9_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E9Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hΔ6 := not_in_of_23 w hodd h3n
  have hgood := E9_good_away_from_6 w hΔ6
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -9, 0⟩
  have hEq : W'.baseChange K = E9Q.baseChange K := by
    ext <;> simp [W', E9Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> first | rfl | (rw [map_ofNat]) | (congr 1; norm_num) | norm_num | (simp only [map_neg, map_ofNat]) | (rw [map_ofNat, map_ofNat]) | norm_cast
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -9, 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map] <;> first | rfl | (rw [map_ofNat, map_ofNat]) | (rw [map_ofNat]) | (simp only [map_neg, map_ofNat]) | norm_num | norm_cast
  have h64p : (46656 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 6 * 3 ^ 6 : ℕ) : ZMod p) = 0 := by
      push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = 46656 := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E9Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ]
    simpa using dvr_val_unit w hΔ6
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E9Q.baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
  try (constructor <;> intro h <;> linear_combination h)

/-! ### Mathlib's a_p(E9) = χ12(p) · c32(p) at every prime p ≥ 5 -/

theorem E9_hprime_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) : E9Q.LFunction p = chi12 p * hc p := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2 := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3 := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E9Q v (E9_good_away_from_6 v (not_in_of_23 v h2 h3))
  rw [hpv] at h
  have hc := E9_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc, ← count_twist p hp5]
  push_cast
  ring

/-! ### bad primes 2 and 3: additive reduction, so a(p^k) = 0 -/

theorem pow4_ne_exp3 (x : ℤᵐ⁰) : x ^ 4 ≠ exp (3 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (3 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    rw [nsmul_eq_mul] at this
    push_cast at this
    omega

section red3
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem not_mult_c4_val3_vc (W : WeierstrassCurve K)
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-3 : ℤ))
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) : False := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  apply pow4_ne_exp3 (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ))
  have e : exp (-3 : ℤ) * exp (3 : ℤ) = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 4 *
        (exp (-3 : ℤ) * exp (3 : ℤ)) := by rw [e, mul_one]
    _ = exp (3 : ℤ) := by rw [← mul_assoc, hc', one_mul]

theorem not_mult_minimal_c4_val3 (W : WeierstrassCurve K)
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-3 : ℤ)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := fun h =>
  not_mult_c4_val3_vc R W hc _ h.multiplicativeReduction
end red3

theorem val_two_at3 (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
  have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
  simpa using this

theorem val_three_at2 (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
  have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
  simpa using this

theorem E9_vals_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).Δ = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).c₄ = exp (-4 : ℤ) := by
  have h3 := val_three_at2 v hv
  have h2 := dvr_val_two v hv
  constructor
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ, map_ofNat]
    rw [show (46656 : v.adicCompletion ℚ) = 2 ^ 6 * 3 ^ 6 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, E9Q_c₄, map_ofNat]
    rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem E9_vals_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).Δ = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).c₄ = exp (-3 : ℤ) := by
  have h2 := val_two_at3 v hv
  have h3 := dvr_val_three v hv
  constructor
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ, map_ofNat]
    rw [show (46656 : v.adicCompletion ℚ) = 2 ^ 6 * 3 ^ 6 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, E9Q_c₄, map_ofNat]
    rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num

theorem LFunction_ppow_of_local (W : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (W.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : W.LFunction (p ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · have := hloc k hk
    rwa [hcard v, hpv] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => W.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpv.symm)))

theorem E9_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    E9Q.LFunction (p ^ k) = 0 := by
  have hq1 : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := fun v => by
    rw [card_residueField_adicCompletionIntegers_rat]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    have hvals := E9_vals_two v hv
    have hg := not_good_minimal_gen (v.adicCompletionIntegers ℚ) _ 6 (by decide) hvals.1
    have hm := not_hasMultiplicativeReduction_minimal (v.adicCompletionIntegers ℚ) _ hvals.1 hvals.2
    exact LFunction_ppow_of_local E9Q 2 Nat.prime_two v hp2
      (fun j hj => WeierstrassCurve.localEulerFactor_ppow_of_additive _ _ hg hm
        (fun h => hm h.toHasMultiplicativeReduction) (hq1 v) j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    have hvals := E9_vals_three v hv
    have hg := not_good_minimal_gen (v.adicCompletionIntegers ℚ) _ 6 (by decide) hvals.1
    have hm := not_mult_minimal_c4_val3 (v.adicCompletionIntegers ℚ) _ hvals.2
    exact LFunction_ppow_of_local E9Q 3 Nat.prime_three v hp3
      (fun j hj => WeierstrassCurve.localEulerFactor_ppow_of_additive _ _ hg hm
        (fun h => hm h.toHasMultiplicativeReduction) (hq1 v) j hj) k hk

/-! ### the Hecke recursion on both sides, and wall A -/

theorem E9_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    E9Q.LFunction (p ^ (k + 2)) =
      E9Q.LFunction p * E9Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * E9Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, E9_LFunction_bad p hb (k + 2) (by omega), E9_LFunction_bad p hb (k + 1) (by omega)]; simp
  · rw [if_neg hb]
    push_neg at hb
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro q hq hqp hd
      rw [int_mem_place_iff, hpv] at hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)).symm
    have h2 := hnot 2 Nat.prime_two (Ne.symm hb.1)
    have h3 := hnot 3 Nat.prime_three (Ne.symm hb.2)
    have := WeierstrassCurve.LFunction_rec_of_good E9Q v (E9_good_away_from_6 v (not_in_of_23 v h2 h3)) k
    simpa only [hpv] using this

theorem quadratic_twist_hecke_rec' (c : ℕ → ℤ) (χ : ℕ → ℤ) (hχ : ∀ m n, χ (m * n) = χ m * χ n)
    (p : ℕ) (w : ℤ) (hq : χ p = 1 ∨ χ p = -1)
    (hrec : ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - w * c (p ^ k)) (k : ℕ) :
    χ (p ^ (k + 2)) * c (p ^ (k + 2)) =
      (χ p * c p) * (χ (p ^ (k + 1)) * c (p ^ (k + 1))) - w * (χ (p ^ k) * c (p ^ k)) := by
  have hsq : χ p ^ 2 = 1 := by rcases hq with h | h <;> rw [h] <;> norm_num
  have e1 : χ (p ^ (k + 2)) = χ p * χ (p ^ (k + 1)) := by
    rw [show p ^ (k + 2) = p * p ^ (k + 1) by ring, hχ]
  have e2 : χ (p ^ (k + 1)) = χ p * χ (p ^ k) := by
    rw [show p ^ (k + 1) = p * p ^ k by ring, hχ]
  rw [hrec k, e1, e2]
  linear_combination (-w * χ (p ^ k) * c (p ^ k)) * hsq

theorem c9_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    c9 (p ^ (k + 2)) = c9 p * c9 (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c9 (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb]
    have h1 : chi12 p = 0 := by simpa using chi12_pow_succ_bad p hb 0
    have h2 : chi12 (p ^ (k + 2)) = 0 := chi12_pow_succ_bad p hb (k + 1)
    unfold c9
    rw [h1, h2]; ring
  · rw [if_neg hb]
    push_neg at hb
    have hp2 : p ≠ 2 := hb.1
    exact quadratic_twist_hecke_rec' hc chi12 chi12_mul p p (chi12_prime_pm p hp hb.1 hb.2)
      (hc_rec_odd p hp hp2) k

def c9A : ArithmeticFunction ℤ := ⟨fun n => c9 n, c9_zero⟩

theorem c9A_apply (n : ℕ) : c9A n = c9 n := rfl

theorem c9A_isMultiplicative : c9A.IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · rw [c9A_apply]; unfold c9; rw [hc_one]; decide
  · rw [c9A_apply, c9A_apply, c9A_apply]
    unfold c9
    rw [chi12_mul, hc_mul hmn]; ring

theorem E9_wallA (n : ℕ) : E9Q.LFunction n = c9 n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative E9Q) c9A_isMultiplicative
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) ?_ (fun p hp k => E9_LFunction_rec p hp k)
    (fun p hp k => by simp only [c9A_apply]; exact c9_rec p hp k)
  · rw [h]; rfl
  · intro p hp
    rw [c9A_apply]
    by_cases hb : p = 2 ∨ p = 3
    · have e := E9_LFunction_bad p hb 1 le_rfl
      rw [pow_one] at e
      rw [e]
      have h1 : chi12 p = 0 := by simpa using chi12_pow_succ_bad p hb 0
      unfold c9; rw [h1]; ring
    · push_neg at hb
      haveI : Fact p.Prime := ⟨hp⟩
      have h5 : 5 ≤ p := by
        have := hp.two_le
        rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
        · exact absurd h hb.1
        · exact absurd h hb.2
        · exfalso; subst h; exact absurd hp (by decide)
        · exact h
      exact E9_hprime_ge5 p h5

/-- Mathlib's L-series of E9 IS the χ12-twisted 32a Dirichlet series. -/
theorem E9_LSeries_eq (s : ℂ) :
    (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries s =
      LSeries (fun n => ((chi12 n * hc n : ℤ) : ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  show ((E9Q.LFunction n : ℤ) : ℂ) = _
  rw [E9_wallA n]
  rfl

end E9L

/-- THE TARGET: the completed L-function of y^2 = x^3 - 9x, entire, equal to Mathlib's L-series on Re s > 3/2. -/
theorem E9_LFunction_match : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries s := by
  obtain ⟨L, hd, hm⟩ := E9L.E9_analytic
  exact ⟨L, hd, fun s hs => by rw [hm s hs, E9L.E9_LSeries_eq s]⟩


open WeierstrassCurve WeierstrassCurve.Affine

namespace E9D

theorem sqc {a b c : ℤ} (h : IsCoprime a b) (e : a * b = c ^ 2) : ∃ a0, a = a0 ^ 2 ∨ a = -a0 ^ 2 :=
  Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) e

theorem not_both3 {a b : ℤ} (h : IsCoprime a b) (ha : (3:ℤ) ∣ a) (hb : (3:ℤ) ∣ b) : False := by
  have := Int.isUnit_iff.mp (h.isUnit_of_dvd' ha hb)
  omega

theorem sq_eq_sq_nonneg {a b : ℤ} (h : (a ^ 2) ^ 2 = (b ^ 2) ^ 2) : a ^ 2 = b ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · nlinarith [sq_nonneg a, sq_nonneg b]

theorem H4 {a b f : ℤ} (hc : IsCoprime a b) (hf : f ≠ 0) (h : a * b = f ^ 4) :
    ∃ r s, IsCoprime r s ∧ f ^ 2 = r ^ 2 * s ^ 2 ∧
      ((a = r ^ 4 ∧ b = s ^ 4) ∨ (a = -r ^ 4 ∧ b = -s ^ 4)) := by
  have hf4 : 0 < f ^ 4 := by positivity
  obtain ⟨a0, ha⟩ := sqc hc (c := f ^ 2) (by rw [h]; ring)
  obtain ⟨b0, hb⟩ := sqc hc.symm (c := f ^ 2) (by rw [mul_comm, h]; ring)
  have hab0 : IsCoprime a0 b0 := by
    apply IsCoprime.of_isCoprime_of_dvd_right (IsCoprime.of_isCoprime_of_dvd_left hc _)
    · rcases hb with hb | hb <;> rw [hb] <;> simp [pow_two]
    · rcases ha with ha | ha <;> rw [ha] <;> simp [pow_two]
  have key : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a = ε * a0 ^ 2 ∧ b = ε * b0 ^ 2 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ⟨1, Or.inl rfl, by rw [ha]; ring, by rw [hb]; ring⟩
    · exfalso; rw [ha, hb] at h; nlinarith [sq_nonneg a0, sq_nonneg b0, mul_nonneg (sq_nonneg a0) (sq_nonneg b0)]
    · exfalso; rw [ha, hb] at h; nlinarith [sq_nonneg a0, sq_nonneg b0, mul_nonneg (sq_nonneg a0) (sq_nonneg b0)]
    · exact ⟨-1, Or.inr rfl, by rw [ha]; ring, by rw [hb]; ring⟩
  obtain ⟨ε, hε, ha', hb'⟩ := key
  have hp : (a0 * b0) ^ 2 = (f ^ 2) ^ 2 := by
    have : a * b = ε ^ 2 * (a0 * b0) ^ 2 := by rw [ha', hb']; ring
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [hε2, one_mul, h] at this; rw [← this]; ring
  obtain ⟨c0, hc0, hcb⟩ : ∃ c0 : ℤ, a0 * c0 = (f) ^ 2 ∧ (c0 = b0 ∨ c0 = -b0) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with h1 | h1
    · exact ⟨b0, by linear_combination h1, Or.inl rfl⟩
    · exact ⟨-b0, by linear_combination -h1, Or.inr rfl⟩
  have hcop2 : IsCoprime a0 c0 := by
    rcases hcb with rfl | rfl
    · exact hab0
    · exact hab0.neg_right
  obtain ⟨r, hr⟩ := sqc hcop2 hc0
  obtain ⟨s, hs⟩ := sqc hcop2.symm (c := f) (by rw [mul_comm]; exact hc0)
  have hr4 : a0 ^ 2 = r ^ 4 := by rcases hr with hr | hr <;> rw [hr] <;> ring
  have hs4 : b0 ^ 2 = s ^ 4 := by
    have : c0 ^ 2 = b0 ^ 2 := by rcases hcb with rfl | rfl <;> ring
    rw [← this]; rcases hs with hs | hs <;> rw [hs] <;> ring
  have hrs : IsCoprime r s := by
    refine (hcop2.of_isCoprime_of_dvd_left ?_).of_isCoprime_of_dvd_right ?_
    · rcases hr with hr | hr <;> rw [hr] <;> simp [pow_two]
    · rcases hs with hs | hs <;> rw [hs] <;> simp [pow_two]
  refine ⟨r, s, hrs, ?_, ?_⟩
  · have : (a0 * b0) ^ 2 = (r * s) ^ 4 := by rw [mul_pow, mul_pow, hr4, hs4]
    rw [this] at hp
    rw [← mul_pow]
    exact sq_eq_sq_nonneg (by linear_combination -hp)
  · rcases hε with rfl | rfl
    · left; constructor <;> [rw [ha', hr4]; rw [hb', hs4]] <;> ring
    · right; constructor <;> [rw [ha', hr4]; rw [hb', hs4]] <;> ring

theorem H4pos {a b f : ℤ} (hc : IsCoprime a b) (hf : f ≠ 0) (ha : 0 < a) (h : a * b = f ^ 4) :
    ∃ r s, IsCoprime r s ∧ f ^ 2 = r ^ 2 * s ^ 2 ∧ a = r ^ 4 ∧ b = s ^ 4 := by
  obtain ⟨r, s, hrs, hf2, hh⟩ := H4 hc hf h
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨r, s, hrs, hf2, h1, h2⟩
  · exfalso
    have : 0 ≤ r ^ 4 := by positivity
    linarith

theorem pull {u v c f : ℤ} (p : ℤ) (hp : Prime p) (hc : IsCoprime u v) (h : u * v = p ^ 2 * c * f) :
    (∃ u', u = p ^ 2 * u' ∧ u' * v = c * f) ∨ (∃ v', v = p ^ 2 * v' ∧ u * v' = c * f) := by
  have hd : p ∣ u * v := ⟨p * c * f, by rw [h]; ring⟩
  rcases hp.dvd_or_dvd hd with ⟨u1, rfl⟩ | ⟨v1, rfl⟩
  · have hpv : ¬ p ∣ v := fun hv => hp.not_unit (hc.isUnit_of_dvd' (dvd_mul_right p u1) hv)
    have h1 : u1 * v = p * (c * f) := by
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h
    rcases hp.dvd_or_dvd (⟨c * f, h1⟩ : p ∣ u1 * v) with ⟨u2, rfl⟩ | hv
    · left; refine ⟨u2, by ring, ?_⟩
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h1
    · exact absurd hv hpv
  · have hpu : ¬ p ∣ u := fun hu => hp.not_unit (hc.isUnit_of_dvd' hu (dvd_mul_right p v1))
    have h1 : u * v1 = p * (c * f) := by
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h
    rcases hp.dvd_or_dvd (⟨c * f, h1⟩ : p ∣ u * v1) with hu | ⟨v2, rfl⟩
    · exact absurd hu hpu
    · right; refine ⟨v2, by ring, ?_⟩
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h1

theorem H9 {u v E : ℤ} (hc : IsCoprime u v) (hE : E ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (h : u * v = 9 * E ^ 4) :
    ∃ a b, IsCoprime a b ∧ E ^ 2 = a ^ 2 * b ^ 2 ∧
      ((u = 9 * a ^ 4 ∧ v = b ^ 4) ∨ (u = a ^ 4 ∧ v = 9 * b ^ 4)) := by
  rcases pull 3 Int.prime_three hc (c := 1) (f := E ^ 4) (by rw [h]; ring) with
    ⟨u', rfl, h'⟩ | ⟨v', rfl, h'⟩
  · have hu' : 0 < u' := by linarith [show (3:ℤ) ^ 2 * u' = 9 * u' by ring]
    obtain ⟨a, b, hab, hE2, h1, h2⟩ := H4pos hc.of_mul_left_right hE hu' (by rw [h']; ring)
    exact ⟨a, b, hab, hE2, Or.inl ⟨by rw [h1]; ring, h2⟩⟩
  · obtain ⟨a, b, hab, hE2, h1, h2⟩ := H4pos hc.of_mul_right_right hE hu (by rw [h']; ring)
    exact ⟨a, b, hab, hE2, Or.inr ⟨h1, by rw [h2]; ring⟩⟩

theorem H36 {u v f : ℤ} (hc : IsCoprime u v) (hf : f ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (h : u * v = 36 * f ^ 4) :
    ∃ a b, IsCoprime a b ∧ f ^ 2 = a ^ 2 * b ^ 2 ∧
      ((u = a ^ 4 ∧ v = 36 * b ^ 4) ∨ (u = 4 * a ^ 4 ∧ v = 9 * b ^ 4) ∨
       (u = 9 * a ^ 4 ∧ v = 4 * b ^ 4) ∨ (u = 36 * a ^ 4 ∧ v = b ^ 4)) := by
  rcases pull 2 Int.prime_two hc (c := 9) (f := f ^ 4) (by rw [h]; ring) with
    ⟨u1, rfl, h1⟩ | ⟨v1, rfl, h1⟩
  · have hc1 : IsCoprime u1 v := hc.of_mul_left_right
    have hu1 : 0 < u1 := by linarith [show (2:ℤ) ^ 2 * u1 = 4 * u1 by ring]
    rcases pull 3 Int.prime_three hc1 (c := 1) (f := f ^ 4) (by rw [h1]; ring) with
      ⟨u2, rfl, h2⟩ | ⟨v2, rfl, h2⟩
    · have hu2 : 0 < u2 := by linarith [show (3:ℤ) ^ 2 * u2 = 9 * u2 by ring]
      obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_left_right hf hu2 (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inr (Or.inr (Or.inr ⟨by rw [e1]; ring, e2⟩))⟩
    · obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_right_right hf hu1 (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inr (Or.inl ⟨by rw [e1]; ring, by rw [e2]; ring⟩)⟩
  · have hc1 : IsCoprime u v1 := hc.of_mul_right_right
    rcases pull 3 Int.prime_three hc1 (c := 1) (f := f ^ 4) (by rw [h1]; ring) with
      ⟨u2, rfl, h2⟩ | ⟨v2, rfl, h2⟩
    · have hu2 : 0 < u2 := by linarith [show (3:ℤ) ^ 2 * u2 = 9 * u2 by ring]
      obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_left_right hf hu2 (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inr (Or.inr (Or.inl ⟨by rw [e1]; ring, by rw [e2]; ring⟩))⟩
    · obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_right_right hf hu (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inl ⟨e1, by rw [e2]; ring⟩⟩

theorem dvd3 {a : ℤ} (h : (a : ZMod 3) = 0) : (3:ℤ) ∣ a := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 h
  exact_mod_cast this

theorem z3 : ∀ x y z : ZMod 3, x ^ 2 = 9 * z ^ 4 - y ^ 4 → x = 0 ∧ y = 0 := by decide

theorem p16a : ∀ k : ZMod 16, (2 * k) ^ 4 = 0 := by decide
theorem p16b : ∀ k : ZMod 16, (2 * k + 1) ^ 4 = 1 := by decide
theorem p16c : ∀ c : ZMod 16, c ^ 2 ≠ 7 ∧ c ^ 2 ≠ 8 := by decide

theorem pos_pair {u v : ℤ} (hs : 0 < u + v) (hp : 0 < u * v) : 0 < u ∧ 0 < v := by
  constructor
  · by_contra hu; push_neg at hu; nlinarith [sq_nonneg u]
  · by_contra hv; push_neg at hv; nlinarith [sq_nonneg v]

theorem r1_not3 {m e n : ℤ} (hme : IsCoprime m e) (h : n ^ 2 = m ^ 4 - 9 * e ^ 4) :
    ¬ (3:ℤ) ∣ m := by
  rintro ⟨m', rfl⟩
  have h3n : (3:ℤ) ∣ n :=
    Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨27 * m' ^ 4 - 3 * e ^ 4, by rw [h]; ring⟩
  obtain ⟨n', rfl⟩ := h3n
  have h2 : n' ^ 2 = 9 * m' ^ 4 - e ^ 4 := by
    have : 9 * n' ^ 2 = 9 * (9 * m' ^ 4 - e ^ 4) := by linear_combination h
    exact mul_left_cancel₀ (by norm_num) this
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h2
  push_cast at hz
  exact not_both3 hme (dvd_mul_right 3 m') (dvd3 (z3 _ _ _ hz).2)

theorem r1_even {m e n : ℤ} (hme : IsCoprime m e) (h : n ^ 2 = m ^ 4 - 9 * e ^ 4) :
    (∃ f, e = 2 * f) ∧ ¬ (2:ℤ) ∣ m := by
  rcases Int.even_or_odd' e with ⟨k, rfl | rfl⟩
  · refine ⟨⟨k, rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    have := Int.isUnit_iff.mp (hme.isUnit_of_dvd' (dvd_mul_right 2 j) (dvd_mul_right 2 k))
    omega
  · exfalso
    have hz := congrArg (Int.cast : ℤ → ZMod 16) h
    push_cast at hz
    rw [p16b] at hz
    rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
    · push_cast at hz
      rw [p16a] at hz
      exact (p16c n).1 (by rw [hz]; decide)
    · push_cast at hz
      rw [p16b] at hz
      exact (p16c n).2 (by rw [hz]; decide)

theorem r1_step {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0) (h : n ^ 2 = m ^ 4 - 9 * e ^ 4) :
    ∃ M E q : ℤ, IsCoprime M E ∧ M ≠ 0 ∧ E ≠ 0 ∧ q ^ 2 = M ^ 4 + 36 * E ^ 4 ∧
      (M * E) ^ 2 ≤ e ^ 2 := by
  have hm3 := r1_not3 hme h
  obtain ⟨⟨f, rfl⟩, hm2⟩ := r1_even hme h
  have hf : f ≠ 0 := by rintro rfl; simp at he
  have hm0 : m ≠ 0 := by rintro rfl; exact hm2 (dvd_zero 2)
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 - 9 * (2 * b) ^ 4 → c = a ^ 2 := by decide
  have h2 : ((n : ℤ) : ZMod 2) = ((m ^ 2 : ℤ) : ZMod 2) := by
    push_cast; exact key _ _ _ hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = m ^ 2 - n := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + n)) = 4 * (36 * f ^ 4) := by
    linear_combination (2 * k + n + m ^ 2) * e1 - h
  have huv : k * (k + n) = 36 * f ^ 4 := mul_left_cancel₀ (by norm_num) hp4
  have hsum : k + (k + n) = m ^ 2 := by linarith
  have hf4 : 0 < f ^ 4 := by positivity
  have hm2p : 0 < m ^ 2 := by positivity
  obtain ⟨hu, hv⟩ := pos_pair (u := k) (v := k + n) (by linarith) (by rw [huv]; positivity)
  have h2c : IsCoprime (2:ℤ) m := (Int.prime_two.irreducible.coprime_iff_not_dvd).2 hm2
  have h3c : IsCoprime (3:ℤ) m := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 hm3
  have h36c : IsCoprime (36:ℤ) m := by
    have := (h2c.pow_left (m := 2)).mul_left (h3c.pow_left (m := 2))
    have e36 : (2:ℤ) ^ 2 * 3 ^ 2 = 36 := by norm_num
    rw [e36] at this; exact this
  have hcop : IsCoprime k (k + n) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h0, _⟩; linarith
    · intro p hp hpu hpv
      have hpm : p ∣ m := hp.dvd_of_dvd_pow (n := 2) (hsum ▸ dvd_add hpu hpv)
      have hp36 : p ∣ 36 * f ^ 4 := huv ▸ dvd_mul_of_dvd_left hpu (k + n)
      rcases hp.dvd_or_dvd hp36 with h36 | hf4'
      · exact hp.not_unit (h36c.isUnit_of_dvd' h36 hpm)
      · exact hp.not_unit (hme.isUnit_of_dvd' hpm
          (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hf4') 2))
  obtain ⟨a, b, hab, hf2, hc⟩ := H36 hcop hf hu hv huv
  have ha0 : a ≠ 0 := by rintro rfl; apply hf; simpa using hf2
  have hb0 : b ≠ 0 := by rintro rfl; apply hf; simpa using hf2
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨a, b, m, hab, ha0, hb0, by linear_combination h1 + h2 - hsum, ?_⟩
    rw [mul_pow, ← hf2]; nlinarith [sq_nonneg f]
  · have hcc := hcop
    rw [h2, h1] at hcc
    have h2b : IsCoprime (2:ℤ) b :=
      (hcc.of_isCoprime_of_dvd_left ⟨2 * a ^ 4, by ring⟩).of_isCoprime_of_dvd_right ⟨9 * b ^ 3, by ring⟩
    refine ⟨2 * a, b, 2 * m, h2b.mul_left hab, by positivity, hb0,
      by linear_combination 4 * (h1 + h2 - hsum), (by linear_combination (-4) * hf2 : _ = _).le⟩
  · have hcc := hcop
    rw [h2, h1] at hcc
    have h2a : IsCoprime (2:ℤ) a :=
      (hcc.symm.of_isCoprime_of_dvd_left ⟨2 * b ^ 4, by ring⟩).of_isCoprime_of_dvd_right ⟨9 * a ^ 3, by ring⟩
    refine ⟨2 * b, a, 2 * m, h2a.mul_left hab.symm, by positivity, ha0,
      by linear_combination 4 * (h1 + h2 - hsum), (by linear_combination (-4) * hf2 : _ = _).le⟩
  · refine ⟨b, a, m, hab.symm, hb0, ha0, by linear_combination h1 + h2 - hsum, ?_⟩
    rw [mul_pow, mul_comm, ← hf2]; nlinarith [sq_nonneg f]

theorem r2_step {M E q : ℤ} (hME : IsCoprime M E) (hE : E ≠ 0) (h3 : ¬ (3:ℤ) ∣ M)
    (h : q ^ 2 = M ^ 4 + 36 * E ^ 4) :
    ∃ b a, IsCoprime b a ∧ a ≠ 0 ∧ E ^ 2 = a ^ 2 * b ^ 2 ∧ M ^ 2 = b ^ 4 - 9 * a ^ 4 := by
  obtain ⟨q, hq0, h⟩ : ∃ q' : ℤ, 0 ≤ q' ∧ q' ^ 2 = M ^ 4 + 36 * E ^ 4 :=
    ⟨|q|, abs_nonneg q, by rw [sq_abs]; exact h⟩
  have hE4 : 0 < E ^ 4 := by positivity
  have hM4 : 0 ≤ M ^ 4 := by positivity
  have hq : 0 < q := by
    refine lt_of_le_of_ne hq0 ?_
    intro h0; subst h0
    linarith [show (0:ℤ) ^ 2 = 0 by norm_num]
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 + 36 * b ^ 4 → c = a ^ 2 := by decide
  have h2 : ((M ^ 2 : ℤ) : ZMod 2) = ((q : ℤ) : ZMod 2) := by
    push_cast; exact (key _ _ _ hz).symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = q - M ^ 2 := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + M ^ 2)) = 4 * (9 * E ^ 4) := by
    linear_combination (2 * k + M ^ 2 + q) * e1 + h
  have huv : k * (k + M ^ 2) = 9 * E ^ 4 := mul_left_cancel₀ (by norm_num) hp4
  obtain ⟨hu, hv⟩ := pos_pair (u := k) (v := k + M ^ 2) (by linarith) (by rw [huv]; positivity)
  have h9c : IsCoprime (9:ℤ) M := by
    have := ((Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3).pow_left (m := 2)
    have e9 : (3:ℤ) ^ 2 = 9 := by norm_num
    rw [e9] at this; exact this
  have hcop : IsCoprime k (k + M ^ 2) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h0, _⟩; linarith
    · intro p hp hpu hpv
      have hpM : p ∣ M := hp.dvd_of_dvd_pow (n := 2) (by simpa using dvd_sub hpv hpu)
      have hp9 : p ∣ 9 * E ^ 4 := huv ▸ dvd_mul_of_dvd_left hpu (k + M ^ 2)
      rcases hp.dvd_or_dvd hp9 with h9 | hE4'
      · exact hp.not_unit (h9c.isUnit_of_dvd' h9 hpM)
      · exact hp.not_unit (hME.isUnit_of_dvd' hpM (hp.dvd_of_dvd_pow hE4'))
  obtain ⟨a, b, hab, hE2, hc⟩ := H9 hcop hE hu hv huv
  have ha0 : a ≠ 0 := by rintro rfl; apply hE; simpa using hE2
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨b, a, hab.symm, ha0, hE2, by linear_combination h2 - h1⟩
  · exfalso
    have hM' : M ^ 2 = 9 * b ^ 4 - a ^ 4 := by linear_combination h2 - h1
    have hz3 := congrArg (Int.cast : ℤ → ZMod 3) hM'
    push_cast at hz3
    exact h3 (dvd3 (z3 _ _ _ hz3).1)

theorem r2_none : ∀ K : ℕ, ∀ M E q : ℤ, (M * E).natAbs = K → M ≠ 0 → E ≠ 0 → IsCoprime M E →
    q ^ 2 = M ^ 4 + 36 * E ^ 4 → False := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  intro M E q hK hM hE hME h
  have hlt : ∀ M' E' q' : ℤ, (M' * E') ^ 2 < (M * E) ^ 2 → M' ≠ 0 → E' ≠ 0 → IsCoprime M' E' →
      q' ^ 2 = M' ^ 4 + 36 * E' ^ 4 → False := by
    intro M' E' q' hl h1 h2 h3 h4
    exact ih _ (by rw [← hK]; exact Int.natAbs_lt_iff_sq_lt.2 hl) M' E' q' rfl h1 h2 h3 h4
  by_cases h3 : (3:ℤ) ∣ M
  · obtain ⟨M1, rfl⟩ := h3
    have hq3 : (3:ℤ) ∣ q :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨27 * M1 ^ 4 + 12 * E ^ 4, by rw [h]; ring⟩
    obtain ⟨q1, rfl⟩ := hq3
    have h1 : q1 ^ 2 = 9 * M1 ^ 4 + 4 * E ^ 4 := by
      have : 9 * q1 ^ 2 = 9 * (9 * M1 ^ 4 + 4 * E ^ 4) := by linear_combination h
      exact mul_left_cancel₀ (by norm_num) this
    rcases Int.even_or_odd' M1 with ⟨j, rfl | rfl⟩
    · have hq2 : (2:ℤ) ∣ q1 :=
        Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨72 * j ^ 4 + 2 * E ^ 4, by rw [h1]; ring⟩
      obtain ⟨q2, rfl⟩ := hq2
      have h2 : q2 ^ 2 = E ^ 4 + 36 * j ^ 4 := by
        have : 4 * q2 ^ 2 = 4 * (E ^ 4 + 36 * j ^ 4) := by linear_combination h1
        exact mul_left_cancel₀ (by norm_num) this
      have hj0 : j ≠ 0 := by rintro rfl; simp at hM
      have hcop : IsCoprime E j := hME.symm.of_mul_right_right.of_mul_right_right
      have hpos : 0 < (E * j) ^ 2 := by positivity
      apply hlt E j q2 _ hE hj0 hcop h2
      have e : (3 * (2 * j) * E) ^ 2 = 36 * (E * j) ^ 2 := by ring
      rw [e]; linarith
    · have hj0 : 2 * j + 1 ≠ 0 := by omega
      have h2j : IsCoprime (2:ℤ) (2 * j + 1) := ⟨-j, 1, by ring⟩
      have hcop : IsCoprime (2 * E) (2 * j + 1) := h2j.mul_left hME.symm.of_mul_right_right
      have hpos : 0 < (E * (2 * j + 1)) ^ 2 := by positivity
      apply hlt (2 * E) (2 * j + 1) (2 * q1) _ (by positivity) hj0 hcop
        (by linear_combination 4 * h1)
      have e1 : (2 * E * (2 * j + 1)) ^ 2 = 4 * (E * (2 * j + 1)) ^ 2 := by ring
      have e2 : (3 * (2 * j + 1) * E) ^ 2 = 9 * (E * (2 * j + 1)) ^ 2 := by ring
      rw [e1, e2]; linarith
  · obtain ⟨b, a, hab, ha0, hE2, hR1⟩ := r2_step hME hE h3 h
    obtain ⟨M2, E2, q2, hc2, hM2, hE2', hq2, hbd⟩ := r1_step hab ha0 hR1
    apply hlt M2 E2 q2 _ hM2 hE2' hc2 hq2
    have ha1 : 1 ≤ a ^ 2 := (by positivity : 0 < a ^ 2)
    have hb0 : b ≠ 0 := by rintro rfl; apply hE; simpa using hE2
    have hb2 : 2 ≤ b ^ 2 := by
      by_contra hc
      push_neg at hc
      have hb1 : b ^ 2 ≤ 1 := by linarith
      have hb4 : b ^ 4 ≤ 1 := by nlinarith [sq_nonneg b]
      have ha4 : 1 ≤ a ^ 4 := by nlinarith
      nlinarith [sq_nonneg M]
    have s1 : a ^ 2 < E ^ 2 := by rw [hE2]; nlinarith
    have hM1 : 1 ≤ M ^ 2 := (by positivity : 0 < M ^ 2)
    have s2 : E ^ 2 ≤ (M * E) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg E]
    linarith

theorem r2_rat (s r : ℚ) (hs : s ≠ 0) (h : s ^ 4 + 36 = r ^ 2) : False := by
  set M : ℤ := s.num with hMdef
  set E : ℤ := (s.den : ℤ) with hEdef
  have hE0 : E ≠ 0 := by simp [E]
  have hM0 : M ≠ 0 := by simpa [M] using hs
  have hsE : s * (E : ℚ) = (M : ℚ) := by
    simp only [E, M]; push_cast; exact Rat.mul_den_eq_num s
  have hkey : (r * (E : ℚ) ^ 2) ^ 2 = (s * E) ^ 4 + 36 * (E : ℚ) ^ 4 := by
    linear_combination (-(E : ℚ) ^ 4) * h
  rw [hsE] at hkey
  have hden : (r * (E : ℚ) ^ 2).den = 1 := by
    have h1 : ((r * (E : ℚ) ^ 2) ^ 2).den = 1 := by
      have hc : (((M ^ 4 + 36 * E ^ 4 : ℤ)) : ℚ) = (M : ℚ) ^ 4 + 36 * (E : ℚ) ^ 4 := by
        push_cast; ring
      rw [hkey, ← hc]; exact Rat.den_intCast _
    rw [Rat.den_pow] at h1
    rcases Nat.pow_eq_one.1 h1 with h2 | h2
    · exact h2
    · norm_num at h2
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℚ) = r * (E : ℚ) ^ 2 :=
    ⟨(r * (E : ℚ) ^ 2).num, (Rat.den_eq_one_iff _).1 hden⟩
  have hint : n ^ 2 = M ^ 4 + 36 * E ^ 4 := by
    have : ((n ^ 2 : ℤ) : ℚ) = ((M ^ 4 + 36 * E ^ 4 : ℤ) : ℚ) := by
      push_cast; rw [hn, hkey]
    exact_mod_cast this
  have hcop : IsCoprime M E := Int.isCoprime_iff_gcd_eq_one.mpr s.reduced
  exact r2_none _ M E n rfl hM0 hE0 hcop hint

end E9D

namespace E9

theorem E9_rat_x (x y : ℚ) (h : y ^ 2 = x ^ 3 - 9 * x) : x = 0 ∨ x = 3 ∨ x = -3 := by
  by_cases hy : y = 0
  · subst hy
    have : x * ((x - 3) * (x + 3)) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h0 | h0
    · left; exact h0
    · rcases mul_eq_zero.1 h0 with h1 | h1
      · right; left; linarith
      · right; right; linarith
  · by_cases hx : x = 0
    · left; exact hx
    exfalso
    exact E9D.r2_rat (y / x) ((x ^ 2 + 9) / x) (div_ne_zero hy hx) (by
      rw [div_pow, div_pow, show y ^ 4 = (y ^ 2) ^ 2 by ring, h]
      field_simp; ring)

theorem rank_zero_of_finite_fibers (W : WeierstrassCurve ℚ) (S : Type) [Finite S]
    (g : W.toAffine.Point → S) (hg : ∀ s, (g ⁻¹' {s}).Finite) :
    Module.finrank ℤ W.toAffine.Point = 0 := by
  haveI : Finite W.toAffine.Point := by
    have h : (Set.univ : Set W.toAffine.Point) = ⋃ s, g ⁻¹' {s} := by
      ext P; simp
    exact Set.finite_univ_iff.mp (h ▸ Set.finite_iUnion hg)
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P

theorem rank_zero_of_finite_x (A B : ℚ) (X : Finset ℚ)
    (hX : ∀ x y : ℚ, y ^ 2 = x ^ 3 + A * x + B → x ∈ X) :
    Module.finrank ℤ (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 := by
  classical
  let g : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).toAffine.Point → Option ({x // x ∈ X} × Bool) :=
    fun P => match P with
    | .zero => none
    | @Point.some _ _ _ x y h => some (⟨x, hX x y (by
        have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
        simp at he; linear_combination he)⟩, decide (0 ≤ y))
  refine rank_zero_of_finite_fibers _ _ g (fun s => ?_)
  apply Set.Subsingleton.finite
  intro P hP Q hQ
  have hPQ : g P = g Q := (Set.mem_singleton_iff.1 hP).trans (Set.mem_singleton_iff.1 hQ).symm
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · simp [g] at hPQ
  · simp [g] at hPQ
  · simp only [g, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq, decide_eq_decide] at hPQ
    obtain ⟨rfl, hb⟩ := hPQ
    have e1 := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
    have e2 := (WeierstrassCurve.Affine.equation_iff _ _).1 h'.1
    simp at e1 e2
    have hsq : y ^ 2 = y' ^ 2 := by linear_combination e1 - e2
    have hyy : y = y' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
      · exact h1
      · by_cases hy : 0 ≤ y
        · have := hb.1 hy; linarith
        · have : ¬ 0 ≤ y' := fun h2 => hy (hb.2 h2)
          exfalso; linarith
    subst hyy
    rfl

/-- y^2 = x^3 - 9x (3 is not a congruent number) has rank 0 over Q. -/
theorem E9_rank_zero :
    Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 :=
  rank_zero_of_finite_x (-9) 0 {0, 3, -3} (fun x y h => by
    rcases E9_rat_x x y (by linear_combination h) with rfl | rfl | rfl <;> norm_num)

end E9


theorem weakBSD_of_entire_ne' (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) (hd : Differentiable ℂ L)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → L s = W.toAffine.LSeries s) (h1 : L 1 ≠ 0)
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine ⟨L, ⟨fun z => (hd.analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  rw [meromorphicOrderAt_eq_zero_of_analytic (L := L) (hd.analyticAt 1) h1, hr]
  rfl

open HurwitzZeta Filter

namespace E9G

lemma two_exp_lt {A B : ℝ} (h : A + 1 ≤ B) : 2 * Real.exp (-B) < Real.exp (-A) := by
  have h1 : Real.exp (-B) ≤ Real.exp (-A) * Real.exp (-1) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h2 : 2 * Real.exp (-1) < 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg]
    have hp := Real.exp_pos 1
    rw [mul_inv_lt_iff₀ hp]; linarith
  have hA := Real.exp_pos (-A)
  nlinarith

theorem D_pos_large {x : ℝ} (hx : 4 ≤ x) :
    0 < evenKernel ((1 / 6 : ℝ) : UnitAddCircle) x - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  have hx0 : 0 < x := by linarith
  have h := ((hasSum_int_evenKernel (1 / 6) hx0).sub (hasSum_int_evenKernel (1 / 3) hx0)).nat_add_neg_add_one
  have hterm : ∀ j : ℕ, 0 < (Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 6) ^ 2 * x) - Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 3) ^ 2 * x))
      + (Real.exp (-Real.pi * (((-((j : ℤ) + 1) : ℤ) : ℝ) + 1 / 6) ^ 2 * x) - Real.exp (-Real.pi * (((-((j : ℤ) + 1) : ℤ) : ℝ) + 1 / 3) ^ 2 * x)) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    have hpi := Real.pi_gt_three
    have k1 := two_exp_lt (A := Real.pi * ((j : ℝ) + 1 / 6) ^ 2 * x) (B := Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x)
      (by nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hj) hx0.le])
    have k2 : Real.exp (-(Real.pi * ((j : ℝ) + 2 / 3) ^ 2 * x)) ≤ Real.exp (-(Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hj) hx0.le, mul_pos Real.pi_pos hx0]
    have k3 := Real.exp_pos (-(Real.pi * ((j : ℝ) + 5 / 6) ^ 2 * x))
    have e1 : -Real.pi * ((j : ℝ) + 1 / 6) ^ 2 * x = -(Real.pi * ((j : ℝ) + 1 / 6) ^ 2 * x) := by ring
    have e2 : -Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x = -(Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x) := by ring
    have e3 : -Real.pi * (-((j : ℝ) + 1) + 1 / 6) ^ 2 * x = -(Real.pi * ((j : ℝ) + 5 / 6) ^ 2 * x) := by ring
    have e4 : -Real.pi * (-((j : ℝ) + 1) + 1 / 3) ^ 2 * x = -(Real.pi * ((j : ℝ) + 2 / 3) ^ 2 * x) := by ring
    rw [e1, e2, e3, e4]
    linarith
  rw [← h.tsum_eq]
  exact lt_of_lt_of_le (hterm 0) (h.summable.le_tsum 0 (fun j _ => (hterm j).le))

theorem cosK_hasSum (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => Real.cos (2 * Real.pi * a * n) * Real.exp (-Real.pi * n ^ 2 * y))
      (cosKernel (a : UnitAddCircle) y) := by
  have h := (hasSum_int_cosKernel a hy).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  convert h using 1
  funext n
  have e : 2 * ↑Real.pi * Complex.I * (a : ℂ) * (n : ℂ) = ((2 * Real.pi * a * n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem int_even_odd {f : ℤ → ℝ} {a b : ℝ} (he : HasSum (fun k : ℤ => f (2 * k)) a)
    (ho : HasSum (fun k : ℤ => f (2 * k + 1)) b) : HasSum f (a + b) := by
  have i1 : Function.Injective (fun k : ℤ => 2 * k) := fun x y h => by simp only at h; omega
  have i2 : Function.Injective (fun k : ℤ => 2 * k + 1) := fun x y h => by simp only at h; omega
  have hc : IsCompl (Set.range (fun k : ℤ => 2 * k)) (Set.range (fun k : ℤ => 2 * k + 1)) := by
    constructor
    · rw [Set.disjoint_left]; rintro x ⟨u, rfl⟩ ⟨v, hv⟩; simp only at hv; omega
    · rw [codisjoint_iff_le_sup]; intro x _
      rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
  exact HasSum.add_isCompl hc ((i1.hasSum_range_iff).mpr he) ((i2.hasSum_range_iff).mpr ho)

theorem int_mod3 {f : ℤ → ℝ} {a b c : ℝ} (h0 : HasSum (fun k : ℤ => f (3 * k)) a)
    (h1 : HasSum (fun k : ℤ => f (3 * k + 1)) b) (h2 : HasSum (fun k : ℤ => f (3 * k + 2)) c) :
    HasSum f (a + b + c) := by
  have i0 : Function.Injective (fun k : ℤ => 3 * k) := fun x y h => by simp only at h; omega
  have i1 : Function.Injective (fun k : ℤ => 3 * k + 1) := fun x y h => by simp only at h; omega
  have i2 : Function.Injective (fun k : ℤ => 3 * k + 2) := fun x y h => by simp only at h; omega
  have hd : Disjoint (Set.range (fun k : ℤ => 3 * k)) (Set.range (fun k : ℤ => 3 * k + 1)) := by
    rw [Set.disjoint_left]; rintro x ⟨u, rfl⟩ ⟨v, hv⟩; simp only at hv; omega
  have h01 := HasSum.add_disjoint hd ((i0.hasSum_range_iff).mpr h0) ((i1.hasSum_range_iff).mpr h1)
  have hc : IsCompl (Set.range (fun k : ℤ => 3 * k) ∪ Set.range (fun k : ℤ => 3 * k + 1))
      (Set.range (fun k : ℤ => 3 * k + 2)) := by
    constructor
    · rw [Set.disjoint_left]; rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩) ⟨v, hv⟩ <;> simp only at hv <;> omega
    · rw [codisjoint_iff_le_sup]; intro x _
      have h3 : x = 3 * (x / 3) ∨ x = 3 * (x / 3) + 1 ∨ x = 3 * (x / 3) + 2 := by omega
      rcases h3 with h | h | h
      · exact Or.inl (Or.inl ⟨x / 3, h.symm⟩)
      · exact Or.inl (Or.inr ⟨x / 3, h.symm⟩)
      · exact Or.inr ⟨x / 3, h.symm⟩
  exact HasSum.add_isCompl hc h01 ((i2.hasSum_range_iff).mpr h2)

noncomputable def phiC (y : ℝ) (n : ℤ) : ℝ :=
  (Real.cos (2 * Real.pi * (1 / 6) * n) - Real.cos (2 * Real.pi * (1 / 3) * n)) * Real.exp (-Real.pi * n ^ 2 * y)

lemma cos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma phiC_even (y : ℝ) (k : ℤ) : phiC y (2 * k) = 0 := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 3) * ((2 * k : ℤ) : ℝ) = -(2 * Real.pi * (1 / 6) * ((2 * k : ℤ) : ℝ)) + k * (2 * Real.pi) by
    push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  ring

lemma phiC_1 (y : ℝ) (m : ℤ) : phiC y (2 * (3 * m) + 1) = Real.exp (-Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 6) * ((2 * (3 * m) + 1 : ℤ) : ℝ) = Real.pi / 3 + m * (2 * Real.pi) by push_cast; ring,
    show 2 * Real.pi * (1 / 3) * ((2 * (3 * m) + 1 : ℤ) : ℝ) = 2 * Real.pi / 3 + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_three, cos23]
  push_cast; ring_nf

lemma phiC_3 (y : ℝ) (m : ℤ) : phiC y (2 * (3 * m + 1) + 1) = -(2 * Real.exp (-Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)) := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 6) * ((2 * (3 * m + 1) + 1 : ℤ) : ℝ) = Real.pi + m * (2 * Real.pi) by push_cast; ring,
    show 2 * Real.pi * (1 / 3) * ((2 * (3 * m + 1) + 1 : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_int_mul_two_pi, Real.cos_pi]
  push_cast; ring_nf

lemma phiC_5 (y : ℝ) (m : ℤ) : phiC y (2 * (3 * m + 2) + 1) = Real.exp (-Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 6) * ((2 * (3 * m + 2) + 1 : ℤ) : ℝ) = -(Real.pi / 3) + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 2 * Real.pi * (1 / 3) * ((2 * (3 * m + 2) + 1 : ℤ) : ℝ) = -(2 * Real.pi / 3) + ((2 * m + 2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_neg, Real.cos_pi_div_three, cos23]
  push_cast; ring_nf

lemma gpos {y : ℝ} (hy : 1 / 4 ≤ y) (m : ℤ) :
    0 < Real.exp (-Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) - 2 * Real.exp (-Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)
      + Real.exp (-Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 < y := by linarith
  have hpy : 0 < Real.pi * y := mul_pos Real.pi_pos hy0
  have r1 : -Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y = -(Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) := by ring
  have r3 : -Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y = -(Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y) := by ring
  have r5 : -Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y = -(Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) := by ring
  rw [r1, r3, r5]
  have p1 := Real.exp_pos (-(Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y))
  have p5 := Real.exp_pos (-(Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y))
  rcases le_or_gt 0 m with h | h
  · have hm : (0 : ℝ) ≤ m := by exact_mod_cast h
    have k := two_exp_lt (A := Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) (B := Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)
      (by nlinarith [mul_nonneg hpy.le hm])
    linarith
  · have hm : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have k := two_exp_lt (A := Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) (B := Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)
      (by nlinarith [mul_nonneg hpy.le (show (0 : ℝ) ≤ -1 - m by linarith)])
    linarith

theorem C_pos {y : ℝ} (hy : 1 / 4 ≤ y) :
    0 < cosKernel ((1 / 6 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 3 : ℝ) : UnitAddCircle) y := by
  have hy0 : 0 < y := by linarith
  have hφ : HasSum (phiC y) (cosKernel ((1 / 6 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 3 : ℝ) : UnitAddCircle) y) := by
    have := (cosK_hasSum (1 / 6) hy0).sub (cosK_hasSum (1 / 3) hy0)
    have e : phiC y = fun n : ℤ => Real.cos (2 * Real.pi * (1 / 6) * n) * Real.exp (-Real.pi * n ^ 2 * y)
        - Real.cos (2 * Real.pi * (1 / 3) * n) * Real.exp (-Real.pi * n ^ 2 * y) := by
      funext n; unfold phiC; ring
    rw [e]; exact this
  have inj : ∀ r : ℤ, Function.Injective (fun m : ℤ => 2 * (3 * m + r) + 1) := fun r x z h => by simp only at h; omega
  have inj0 : Function.Injective (fun m : ℤ => 2 * (3 * m) + 1) := fun x z h => by simp only at h; omega
  have s0 : Summable (fun m : ℤ => phiC y (2 * (3 * m) + 1)) := hφ.summable.comp_injective inj0
  have s1 : Summable (fun m : ℤ => phiC y (2 * (3 * m + 1) + 1)) := hφ.summable.comp_injective (inj 1)
  have s2 : Summable (fun m : ℤ => phiC y (2 * (3 * m + 2) + 1)) := hφ.summable.comp_injective (inj 2)
  have hodd := int_mod3 (f := fun k : ℤ => phiC y (2 * k + 1)) s0.hasSum s1.hasSum s2.hasSum
  have heven : HasSum (fun k : ℤ => phiC y (2 * k)) 0 := by
    have : (fun k : ℤ => phiC y (2 * k)) = fun _ => 0 := funext (phiC_even y)
    rw [this]; exact hasSum_zero
  have hall := int_even_odd heven hodd
  rw [hφ.unique hall, zero_add]
  have hg := (s0.hasSum.add s1.hasSum).add s2.hasSum
  rw [← hg.tsum_eq]
  have hterm : ∀ m : ℤ, 0 < phiC y (2 * (3 * m) + 1) + phiC y (2 * (3 * m + 1) + 1) + phiC y (2 * (3 * m + 2) + 1) := by
    intro m; rw [phiC_1, phiC_3, phiC_5]; have := gpos hy m; linarith
  exact lt_of_lt_of_le (hterm 0) (hg.summable.le_tsum 0 (fun j _ => (hterm j).le))

theorem D_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((1 / 6 : ℝ) : UnitAddCircle) x - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  rcases le_or_gt 4 x with h | h
  · exact D_pos_large h
  · rw [evenKernel_functional_equation, evenKernel_functional_equation (x := x), ← mul_sub]
    exact mul_pos (by positivity) (C_pos (one_div_le_one_div_of_le hx h.le))



open E9L MeasureTheory Set

theorem odd_split3 {x : ℝ} (hx : 0 < x) :
    oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (x / 9) = 3 * (oddKernel ((1 / 12 : ℝ) : UnitAddCircle) x
      + oddKernel ((5 / 12 : ℝ) : UnitAddCircle) x + oddKernel ((3 / 4 : ℝ) : UnitAddCircle) x) := by
  have hx9 : 0 < x / 9 := by positivity
  have hG := hasSum_int_oddKernel (1 / 4) hx9
  have h0 : HasSum (fun k : ℤ => (((3 * k : ℤ) : ℝ) + 1 / 4) * Real.exp (-Real.pi * (((3 * k : ℤ) : ℝ) + 1 / 4) ^ 2 * (x / 9)))
      (3 * oddKernel ((1 / 12 : ℝ) : UnitAddCircle) x) := by
    have := (hasSum_int_oddKernel (1 / 12) hx).mul_left 3
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (3 * (k : ℝ) + 1 / 4) ^ 2 * (x / 9) = -Real.pi * ((k : ℝ) + 1 / 12) ^ 2 * x by ring]; ring
  have h1 : HasSum (fun k : ℤ => (((3 * k + 1 : ℤ) : ℝ) + 1 / 4) * Real.exp (-Real.pi * (((3 * k + 1 : ℤ) : ℝ) + 1 / 4) ^ 2 * (x / 9)))
      (3 * oddKernel ((5 / 12 : ℝ) : UnitAddCircle) x) := by
    have := (hasSum_int_oddKernel (5 / 12) hx).mul_left 3
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (3 * (k : ℝ) + 1 + 1 / 4) ^ 2 * (x / 9) = -Real.pi * ((k : ℝ) + 5 / 12) ^ 2 * x by ring]; ring
  have h2 : HasSum (fun k : ℤ => (((3 * k + 2 : ℤ) : ℝ) + 1 / 4) * Real.exp (-Real.pi * (((3 * k + 2 : ℤ) : ℝ) + 1 / 4) ^ 2 * (x / 9)))
      (3 * oddKernel ((3 / 4 : ℝ) : UnitAddCircle) x) := by
    have := (hasSum_int_oddKernel (3 / 4) hx).mul_left 3
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (3 * (k : ℝ) + 2 + 1 / 4) ^ 2 * (x / 9) = -Real.pi * ((k : ℝ) + 3 / 4) ^ 2 * x by ring]; ring
  have := int_mod3 (f := fun n : ℤ => ((n : ℝ) + 1 / 4) * Real.exp (-Real.pi * ((n : ℝ) + 1 / 4) ^ 2 * (x / 9))) h0 h1 h2
  rw [hG.unique this]; ring

lemma ek_refl (a x : ℝ) : evenKernel ((1 - a : ℝ) : UnitAddCircle) x = evenKernel (a : UnitAddCircle) x := by
  rw [show (1 - a : ℝ) = -a + 1 by ring, AddCircle.coe_add_period, AddCircle.coe_neg, evenKernel_neg]

lemma ok_refl (a x : ℝ) : oddKernel ((1 - a : ℝ) : UnitAddCircle) x = -oddKernel (a : UnitAddCircle) x := by
  rw [show (1 - a : ℝ) = -a + 1 by ring, AddCircle.coe_add_period, AddCircle.coe_neg, oddKernel_neg]

lemma ek23 (x : ℝ) : evenKernel ((2 / 3 : ℝ) : UnitAddCircle) x = evenKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, ek_refl]
lemma ek56 (x : ℝ) : evenKernel ((5 / 6 : ℝ) : UnitAddCircle) x = evenKernel ((1 / 6 : ℝ) : UnitAddCircle) x := by
  rw [show (5 / 6 : ℝ) = 1 - 1 / 6 by norm_num, ek_refl]
lemma ok712 (x : ℝ) : oddKernel ((7 / 12 : ℝ) : UnitAddCircle) x = -oddKernel ((5 / 12 : ℝ) : UnitAddCircle) x := by
  rw [show (7 / 12 : ℝ) = 1 - 5 / 12 by norm_num, ok_refl]
lemma ok1112 (x : ℝ) : oddKernel ((11 / 12 : ℝ) : UnitAddCircle) x = -oddKernel ((1 / 12 : ℝ) : UnitAddCircle) x := by
  rw [show (11 / 12 : ℝ) = 1 - 1 / 12 by norm_num, ok_refl]
lemma ok34 (x : ℝ) : oddKernel ((3 / 4 : ℝ) : UnitAddCircle) x = -oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, ok_refl]

lemma S9_eq : S9 = {(1, 0), (1, 4), (1, 8), (5, 0), (5, 4), (5, 8), (9, 0), (9, 4), (9, 8),
    (3, 2), (3, 6), (3, 10), (7, 2), (7, 6), (7, 10), (11, 2), (11, 6), (11, 10)} := by
  first | rfl | decide

/-- the real weighted block kernel. -/
noncomputable def gK (i : ℤ × ℤ) (x : ℝ) : ℝ :=
  evenKernel ((((i.2 : ℝ) / 12 : ℝ)) : UnitAddCircle) (144 * x) * oddKernel ((((i.1 : ℝ) / 12 : ℝ)) : UnitAddCircle) (144 * x)

theorem K9_eq (x : ℝ) : ∑ i ∈ S9, (W9 i.1 i.2 : ℝ) * gK i x =
    (oddKernel ((1 / 12 : ℝ) : UnitAddCircle) (144 * x) + oddKernel ((5 / 12 : ℝ) : UnitAddCircle) (144 * x)
        - oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (144 * x)) *
      ((evenKernel ((0 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (144 * x))
        + 2 * (evenKernel ((1 / 6 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) (144 * x)))
    + oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (144 * x) *
      ((evenKernel ((0 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (144 * x))
        + 4 * (evenKernel ((1 / 6 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) (144 * x))) := by
  rw [S9_eq]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Prod.mk.injEq,
    gK, W9, Normd, chi12Z]
  norm_num
  rw [ek23, ek56, ok712, ok1112, ok34]
  ring

theorem K9_pos {x : ℝ} (hx : 0 < x) : 0 < ∑ i ∈ S9, (W9 i.1 i.2 : ℝ) * gK i x := by
  rw [K9_eq]
  have hy : 0 < 144 * x := by positivity
  have hsp := odd_split3 hy
  rw [ok34] at hsp
  have hG := oddKernel_quarter_pos_all (by positivity : 0 < 144 * x / 9)
  have hU := oddKernel_quarter_pos_all hy
  have hR := even_diff_pos hy
  have hD := D_pos hy
  have hP : 0 < oddKernel ((1 / 12 : ℝ) : UnitAddCircle) (144 * x) + oddKernel ((5 / 12 : ℝ) : UnitAddCircle) (144 * x)
      - oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (144 * x) := by linarith
  have h1 := mul_pos hP (by linarith : (0 : ℝ) < (evenKernel ((0 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (144 * x))
        + 2 * (evenKernel ((1 / 6 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) (144 * x)))
  have h2 := mul_pos hU (by linarith : (0 : ℝ) < (evenKernel ((0 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (144 * x))
        + 4 * (evenKernel ((1 / 6 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) (144 * x)))
  linarith

theorem weighted_integral_pos {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, IntegrableOn (f i) (Ioi 0))
    (hpos : ∀ x : ℝ, 0 < x → 0 < ∑ i ∈ S, w i * f i x) :
    0 < ∑ i ∈ S, w i * ∫ x in Ioi (0 : ℝ), f i x := by
  have hsum : ∑ i ∈ S, w i * ∫ x in Ioi (0 : ℝ), f i x = ∫ x in Ioi (0 : ℝ), ∑ i ∈ S, w i * f i x := by
    rw [integral_finset_sum S (fun i hiS => (hi i hiS).const_mul (w i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]
  have hint : IntegrableOn (fun x => ∑ i ∈ S, w i * f i x) (Ioi 0) :=
    integrable_finset_sum S (fun i hiS => (hi i hiS).const_mul (w i))
  rw [hsum]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (hpos x hx).le)) hint).mpr ?_
  have : Function.support (fun x => ∑ i ∈ S, w i * f i x) ∩ Ioi 0 = Ioi 0 := by
    ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨(hpos x h).ne', h⟩⟩
  rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top

lemma cmFEPairS_strong9 (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    IsStrongFEPair (cmFEPairS a b α β hα hβ) := ⟨rfl, rfl⟩

theorem Lam9_one_ne_zero : Lam9 1 ≠ 0 := by
  rw [Lam9_eq]
  have hw : ∀ (F : ℝ → ℂ), mellin F 1 = ∫ x in Ioi (0 : ℝ), F x := by
    intro F; unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp
  have hint : ∀ i : ℤ × ℤ, IntegrableOn (gK i) (Ioi 0) := by
    intro i
    have h1 := (cmFEPairS_strong9 ((((i.2 : ℝ) / 12 : ℝ)) : UnitAddCircle) ((((i.1 : ℝ) / 12 : ℝ)) : UnitAddCircle)
      144 144 (by norm_num) (by norm_num)).hasMellin 1
    have hc := h1.1; unfold MellinConvergent at hc
    have : IntegrableOn (fun x => ((gK i x : ℝ) : ℂ)) (Ioi 0) :=
      hc.congr_fun (fun x hx => by simp [gK, cmFEPairS]) measurableSet_Ioi
    exact this.re
  have hblk : ∀ i : ℤ × ℤ, mellin (blkK i.1 i.2) 1 = ((∫ x in Ioi (0 : ℝ), gK i x : ℝ) : ℂ) := by
    intro i; rw [hw, ← integral_complex_ofReal]; rfl
  simp_rw [hblk]
  have hpos := weighted_integral_pos S9 (fun i => (W9 i.1 i.2 : ℝ)) gK (fun i _ => hint i) (fun x hx => K9_pos hx)
  have : ∑ i ∈ S9, (W9 i.1 i.2 : ℂ) * ((∫ x in Ioi (0 : ℝ), gK i x : ℝ) : ℂ)
      = ((∑ i ∈ S9, (W9 i.1 i.2 : ℝ) * ∫ x in Ioi (0 : ℝ), gK i x : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact_mod_cast hpos.ne'

end E9G

/-- THE FROZEN TARGET v4: weak BSD for y^2 = x^3 - 9x, with L = Lam9 · G9 made explicit.
    Rank 0 CLEAN, normalization CLEAN, G9(1) ≠ 0 CLEAN. OPEN at exactly GAP′: Lam9 1 ≠ 0
    (= Σ W9_i ∫ blkK_i, positive once the weighted twisted kernel is positive: weighted_integral_pos). -/
theorem E9_weakBSD_v4 (W : WeierstrassCurve ℚ) (hW : W = ⟨0, 0, 0, -9, 0⟩) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  subst hW
  have hm : ∀ s : ℂ, 3 / 2 < s.re →
      E9L.Lam9 s * E9L.G9 s = (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries s := by
    intro s hs
    rw [E9L.E9_hB hs]
    first
      | exact E9L.E9_LSeries_eq s
      | exact (E9L.E9_LSeries_eq s).symm
  have hG : E9L.G9 1 ≠ 0 := by
    unfold E9L.G9
    exact mul_ne_zero (by norm_num) (Gnorm_one_ne_zero _)
  have hLam : E9L.Lam9 1 ≠ 0 := by
    -- GAP′: the 18-block χ12 kernel Σ W9_i blkK_i is positive on (0,∞) (numerically: e^{2πy} f(iy) ≥ 1
    -- on [1/√288, 3]; FE covers the rest), then weighted_integral_pos.
    exact E9G.Lam9_one_ne_zero
  exact weakBSD_of_entire_ne' _ (fun s => E9L.Lam9 s * E9L.G9 s)
    (E9L.Lam9_differentiable.mul E9L.G9_differentiable) hm (mul_ne_zero hLam hG) E9.E9_rank_zero

#print axioms E9_weakBSD_v4


/-- THE WEAK-BSD TEMPLATE both closes run on, any curve W over ℚ: an entire factor Λ·G matching the L-series past
    Re s = 3/2, G 1 ≠ 0, Λ 1 equal to a real weighted block integral whose weighted kernel is positive on (0,∞),
    and rank 0 ⇒ WeakBSD. Per curve the only inputs are its blocks and their positivity. -/
theorem weakBSD_of_positive_blocks (W : WeierstrassCurve ℚ) (Λ G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hGd : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = W.toAffine.LSeries s) (hG : G 1 ≠ 0)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0))
    (hpos : ∀ x : ℝ, 0 < x → 0 < ∑ i ∈ S, w i * g i x)
    (hval : Λ 1 = ((∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x : ℝ) : ℂ))
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hreal : 0 < ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x := E9G.weighted_integral_pos S w g hi hpos
  have hΛ1 : Λ 1 ≠ 0 := by
    rw [hval]; exact_mod_cast hreal.ne'
  exact weakBSD_of_entire_ne' W (fun s => Λ s * G s) (hΛ.mul hGd) hmatch (mul_ne_zero hΛ1 hG) hr

#print axioms weakBSD_of_positive_blocks


/-- THE FACTORED TEMPLATE (the shape that closed y^2 = x^3 - 9x), any curve W over ℚ: if the weighted block kernel
    equals A·B + C·E with all four factors positive on (0,∞), plus Λ·G = L-series, G 1 ≠ 0, Λ 1 = the weighted block
    integral and rank 0, then WeakBSD. Per curve: one kernel identity + four sign facts. -/
theorem weakBSD_of_factored_blocks (W : WeierstrassCurve ℚ) (Λ G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hGd : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = W.toAffine.LSeries s) (hG : G 1 ≠ 0)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0))
    (A B C E : ℝ → ℝ)
    (hid : ∀ x : ℝ, 0 < x → ∑ i ∈ S, w i * g i x = A x * B x + C x * E x)
    (hA : ∀ x : ℝ, 0 < x → 0 < A x) (hB : ∀ x : ℝ, 0 < x → 0 < B x)
    (hC : ∀ x : ℝ, 0 < x → 0 < C x) (hE : ∀ x : ℝ, 0 < x → 0 < E x)
    (hval : Λ 1 = ((∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x : ℝ) : ℂ))
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_positive_blocks W Λ G hΛ hGd hmatch hG S w g hi
    (fun x hx => by
      rw [hid x hx]
      exact add_pos (mul_pos (hA x hx) (hB x hx)) (mul_pos (hC x hx) (hE x hx)))
    hval hr

#print axioms weakBSD_of_factored_blocks

theorem tsum_pair_pos (u v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (huv : ∀ n, 2 * v n < u n)
    (hu : Summable u) (hvs : Summable v) :
    0 < ∑' n, (u n - 2 * v n) := by
  have hs : Summable (fun n => u n - 2 * v n) := hu.sub (hvs.mul_left 2)
  have hpos : ∀ n, 0 < u n - 2 * v n := fun n => by linarith [huv n]
  exact hs.tsum_pos (fun n => (hpos n).le) 0 (hpos 0)


/-- NEXT-CURVE CLOSE TEMPLATE, any W over ℚ: the factored template with its hardest factor (the D-type theta difference)
    given only TERMWISE: B x = Σ' (u x n - 2 v x n) with 0 ≤ 2 v x n < u x n. Per curve: kernel identity, three
    positive factors, a termwise pairing, Λ·G = L-series, G 1 ≠ 0, rank 0 ⇒ WeakBSD. -/
theorem weakBSD_of_paired_factors (W : WeierstrassCurve ℚ) (Λ G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hGd : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = W.toAffine.LSeries s) (hG : G 1 ≠ 0)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0))
    (A C E : ℝ → ℝ) (u v : ℝ → ℕ → ℝ)
    (hid : ∀ x : ℝ, 0 < x →
      ∑ i ∈ S, w i * g i x = A x * (∑' n, (u x n - 2 * v x n)) + C x * E x)
    (hA : ∀ x : ℝ, 0 < x → 0 < A x)
    (hv : ∀ x : ℝ, 0 < x → ∀ n, 0 ≤ v x n) (huv : ∀ x : ℝ, 0 < x → ∀ n, 2 * v x n < u x n)
    (hu : ∀ x : ℝ, 0 < x → Summable (u x)) (hvs : ∀ x : ℝ, 0 < x → Summable (v x))
    (hC : ∀ x : ℝ, 0 < x → 0 < C x) (hE : ∀ x : ℝ, 0 < x → 0 < E x)
    (hval : Λ 1 = ((∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x : ℝ) : ℂ))
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_factored_blocks W Λ G hΛ hGd hmatch hG S w g hi A (fun x => ∑' n, (u x n - 2 * v x n)) C E
    hid hA (fun x hx => tsum_pair_pos (u x) (v x) (hv x hx) (huv x hx) (hu x hx) (hvs x hx)) hC hE hval hr

#print axioms weakBSD_of_paired_factors
