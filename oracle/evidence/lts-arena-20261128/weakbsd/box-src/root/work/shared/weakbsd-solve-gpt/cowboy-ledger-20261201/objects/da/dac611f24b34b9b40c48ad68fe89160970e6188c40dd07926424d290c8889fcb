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


theorem C36Q_c₄ : C36Q.c₄ = 0 := by
  simp [C36Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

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

#print axioms E9L.E9_analytic
