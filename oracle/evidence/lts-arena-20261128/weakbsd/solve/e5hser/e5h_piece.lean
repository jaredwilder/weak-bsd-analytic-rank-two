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
/-! ## E9 (y^2 = x^3 - 9x): the χ20-twisted Gaussian-lattice L-function as 18 scaled CM blocks. -/

namespace E5L
open HurwitzZeta Filter Asymptotics

/-- χ20 = Kronecker symbol (20/·) = (3/·) on odd n, as a function of n mod 20. -/
def chi5Z (n : ℤ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0

def chi5 (n : ℕ) : ℤ := chi5Z (n : ℤ)

lemma chi5Z_add20 (a k : ℤ) : chi5Z (a + 20 * k) = chi5Z a := by
  unfold chi5Z; rw [show a + 20 * k = a + 5 * (4 * k) by ring, Int.add_mul_emod_self_left]

/-- block weight: residue class (r, q) of (x mod 20, y mod 20). -/
def W5 (r q : ℤ) : ℤ := if Normd r q then chi5Z (r ^ 2 + q ^ 2) else 0

/-- the twisted coefficient c5 n = χ20(n) · c32(n). -/
def c5 (n : ℕ) : ℤ := chi5 n * hc n

/-- the twisted lattice summand. -/
noncomputable def lat5 (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then ((chi5Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℂ) /
    (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) ^ s else 0

lemma c5_zero : c5 0 = 0 := by simp [c5, chi5, chi5Z]

theorem c5_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), lat5 s b = LSeries.term (fun m => (c5 m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (lat5 s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (lat5 s) b
        = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold lat5
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c5 n : ℤ) : ℂ) = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℂ) := by
      rw [c5, chi5, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c5_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold lat5
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c5_eq {s : ℂ} (hs : Summable (lat5 s)) :
    LSeries (fun m => (c5 m : ℂ)) s = ∑' ab, lat5 s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [c5_fiber_tsum] at h
  exact h.tsum_eq

/-! ### one scaled block, generic in the residue class (r, q), r odd -/

theorem blk_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r q : ℤ) :
    Summable fun mn : ℤ × ℤ => |((20 * mn.2 + r : ℤ) : ℝ)| /
      ((((20 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + q : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![20 * mn.2 + r, 20 * mn.1 + q]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem blk_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 20 : ℝ) : ℂ) / ((Real.pi * (400 * (y / 20) ^ 2 + 400 * (x / 20) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (400 * (y / 20) ^ 2 + 400 * (x / 20) ^ 2) = Real.pi * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma blk_norm_term (m n r q : ℤ) (hr : r % 2 = 1) {σ : ℝ} :
    ‖(((n : ℝ) + (r : ℝ) / 20 : ℝ) : ℂ)‖ /
        (Real.pi * (400 * ((m : ℝ) + (q : ℝ) / 20) ^ 2 + 400 * ((n : ℝ) + (r : ℝ) / 20) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 20 *
        (|((20 * n + r : ℤ) : ℝ)| / ((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (400 * ((m : ℝ) + (q : ℝ) / 20) ^ 2 + 400 * ((n : ℝ) + (r : ℝ) / 20) ^ 2) =
      Real.pi * ((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + (r : ℝ) / 20 : ℝ) : ℂ)‖ = |((20 * n + r : ℤ) : ℝ)| / 20 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + (r : ℝ) / 20 = (20 * n + r) / 20 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((20 * n + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (20 * n + r : ℤ) ≠ 0 by omega)
    have : 0 < (((20 * n + r : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((20 * m + q : ℤ) : ℝ))]
  · have h2 : ((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

/-- the block kernel: evenKernel in y (shift q/20), oddKernel in x (shift r/20), both scaled by 400. -/
noncomputable def blkK (r q : ℤ) (t : ℝ) : ℂ :=
  ((evenKernel ((((q : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
    oddKernel ((((r : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) : ℝ) : ℂ)

theorem blk_mellin (r q : ℤ) (hr : r % 2 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((20 * mn.2 + r : ℤ) : ℝ) : ℂ) /
          (((((20 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (blkK r q) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (r : ℝ) / 20 : ℝ) : ℂ)‖ /
      (Real.pi * (400 * ((mn.1 : ℝ) + (q : ℝ) / 20) ^ 2 + 400 * ((mn.2 : ℝ) + (r : ℝ) / 20) ^ 2)) ^ s.re := by
    have := ((blk_summable hs r q).mul_left (Real.pi ^ (-s.re) / 20))
    refine this.congr fun mn => ?_
    rw [blk_norm_term _ _ _ _ hr]
  have h := theta_product_mellinS ((q : ℝ) / 20) ((r : ℝ) / 20) 400 400 (by norm_num) (by norm_num)
    (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((20 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + q : ℤ) : ℝ)) ^ 2 := by
    have : ((20 * mn.2 + r : ℤ) : ℝ) ≠ 0 := by
      have : (20 * mn.2 + r : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := blk_term_scale (((20 * mn.2 + r : ℤ) : ℝ)) (((20 * mn.1 + q : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (r : ℝ) / 20) = ((20 * mn.2 + r : ℤ) : ℝ) / 20 := by push_cast; ring
  have e2 : Real.pi * (400 * ((mn.1 : ℝ) + (q : ℝ) / 20) ^ 2 + 400 * (((20 * mn.2 + r : ℤ) : ℝ) / 20) ^ 2) =
      Real.pi * (400 * (((20 * mn.1 + q : ℤ) : ℝ) / 20) ^ 2 + 400 * (((20 * mn.2 + r : ℤ) : ℝ) / 20) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! ### the residue-class split -/

/-- the 18 residue classes (x mod 20, y mod 20) carrying Normd (two of them have weight 0). -/
def S5 : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 20).filter (fun i => Normd i.1 i.2)

lemma mem_S5 {i : ℤ × ℤ} : i ∈ S5 ↔ (0 ≤ i.1 ∧ i.1 < 20) ∧ (0 ≤ i.2 ∧ i.2 < 20) ∧ Normd i.1 i.2 := by
  unfold S5
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, and_assoc]

noncomputable def blkF (s : ℂ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℂ :=
  if (ab.1 % 20, ab.2 % 20) = i then lat5 s ab else 0

theorem lat5_eq_sum (s : ℂ) (ab : ℤ × ℤ) : lat5 s ab = ∑ i ∈ S5, blkF s i ab := by
  unfold blkF
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold lat5
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S5]
    unfold Normd at *
    simp only
    omega

lemma lat5_block (s : ℂ) (r q : ℤ) (hr : 0 ≤ r ∧ r < 20) (hq : 0 ≤ q ∧ q < 20) (m n : ℤ) :
    lat5 s (20 * n + r, 20 * m + q) = (W5 r q : ℂ) *
      ((((20 * n + r : ℤ) : ℝ) : ℂ) /
        (((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s) := by
  have hN : Normd (20 * n + r) (20 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi5Z ((20 * n + r) ^ 2 + (20 * m + q) ^ 2) = chi5Z (r ^ 2 + q ^ 2) := by
    rw [show (20 * n + r) ^ 2 + (20 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 20 * (20 * n ^ 2 + 2 * n * r + 20 * m ^ 2 + 2 * m * q) by ring, chi5Z_add20]
  unfold lat5 W5
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

theorem blkF_hasSum {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ) (hi : i ∈ S5) :
    HasSum (blkF s i) ((W5 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S5] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  have hr2 : r % 2 = 1 := hN.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (20 * mn.2 + r, 20 * mn.1 + q)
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
    refine ⟨(ab.2 / 20, ab.1 / 20), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := ((blk_mellin r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (W5 r q : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkF s (r, q) (20 * mn.2 + r, 20 * mn.1 + q) = _
  unfold blkF
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), lat5_block s r q hr hq mn.1 mn.2]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]

theorem lat5_hasSum {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (lat5 s) (∑ i ∈ S5, (W5 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => blkF_hasSum hs i hi)
  convert h using 1
  funext ab
  exact lat5_eq_sum s ab

/-! ### the completed L-function: 18 weighted scaled CM pairs (blockLambda), times an entire normalizer -/

noncomputable def Lam5 (s : ℂ) : ℂ :=
  blockLambda S5 (fun i => (W5 i.1 i.2 : ℂ)) (fun i => ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle)) 400 400 (by norm_num) (by norm_num) s

theorem Lam5_differentiable : Differentiable ℂ Lam5 :=
  blockLambda_differentiable _ _ _ _ _ _ _ _

theorem Lam5_eq (s : ℂ) : Lam5 s = ∑ i ∈ S5, (W5 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s := by
  unfold Lam5 blockLambda
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

noncomputable def G5 (s : ℂ) : ℂ := 20 * Gnorm (Complex.log ((Real.pi : ℝ) : ℂ)) s

theorem G5_differentiable : Differentiable ℂ G5 :=
  (differentiable_const _).mul (Gnorm_differentiable _)

theorem E5_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    Lam5 s * G5 s = LSeries (fun n => (c5 n : ℂ)) s := by
  have H := lat5_hasSum hs
  rw [lseries_c5_eq H.summable, H.tsum_eq, Lam5_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  unfold G5 Gnorm
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

/-- THE ANALYTIC MATCH (no arithmetic input): an entire function equal to the χ20-twisted 32a Dirichlet
    series on Re s > 3/2. -/
theorem E5_analytic : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((chi5 n * hc n : ℤ) : ℂ)) s :=
  ⟨fun s => Lam5 s * G5 s, Lam5_differentiable.mul G5_differentiable, fun s hs => E5_hB hs⟩


/-! ### the q-series: heat-kernel side of the same 18 blocks -/

noncomputable def latq (t : ℝ) (ab : ℤ × ℤ) : ℝ :=
  if Normd ab.1 ab.2 then ((chi5Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℝ) *
    Real.exp (-(Real.pi * (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℝ) * t)) else 0

theorem q5_fiber (t : ℝ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latq t b = (c5 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  rw [tsum_subtype (latN ⁻¹' {n}) (latq t)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (latq t) b
        = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℝ) * Real.exp (-(Real.pi * n * t)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_mul]
    have hc' : ((c5 n : ℤ) : ℝ) = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℝ) := by
      rw [c5, chi5, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

lemma latq_block (t : ℝ) (r q : ℤ) (m n : ℤ) :
    latq t (20 * n + r, 20 * m + q) = (W5 r q : ℝ) * (((20 * n + r : ℤ) : ℝ) *
      Real.exp (-(Real.pi * ((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2) * t))) := by
  have hN : Normd (20 * n + r) (20 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi5Z ((20 * n + r) ^ 2 + (20 * m + q) ^ 2) = chi5Z (r ^ 2 + q ^ 2) := by
    rw [show (20 * n + r) ^ 2 + (20 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 20 * (20 * n ^ 2 + 2 * n * r + 20 * m ^ 2 + 2 * m * q) by ring, chi5Z_add20]
  unfold latq W5
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

noncomputable def blkQ (t : ℝ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℝ :=
  if (ab.1 % 20, ab.2 % 20) = i then latq t ab else 0

theorem latq_eq_sum (t : ℝ) (ab : ℤ × ℤ) : latq t ab = ∑ i ∈ S5, blkQ t i ab := by
  unfold blkQ
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold latq
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S5]
    unfold Normd at *
    simp only
    omega

theorem blkQ_hasSum {t : ℝ} (ht : 0 < t) (i : ℤ × ℤ) (hi : i ∈ S5) :
    HasSum (blkQ t i) (20 * ((W5 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S5] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (20 * mn.2 + r, 20 * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hoff : ∀ ab ∉ Set.range e, blkQ t (r, q) ab = 0 := by
    intro ab hab
    unfold blkQ
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / 20, ab.1 / 20), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := (theta_product_hasSumS ((q : ℝ) / 20) ((r : ℝ) / 20) 400 400 (by norm_num) (by norm_num) ht).mul_left
    (20 * (W5 r q : ℝ))
  rw [← mul_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkQ t (r, q) (20 * mn.2 + r, 20 * mn.1 + q) = _
  unfold blkQ
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), latq_block t r q mn.1 mn.2]
  have hx : -Real.pi * ((mn.1 : ℝ) + (q : ℝ) / 20) ^ 2 * (400 * t) +
      -Real.pi * ((mn.2 : ℝ) + (r : ℝ) / 20) ^ 2 * (400 * t) =
      -(Real.pi * ((((20 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + q : ℤ) : ℝ)) ^ 2) * t) := by
    push_cast; ring
  rw [← hx, Real.exp_add]
  push_cast
  ring

theorem latq_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (latq t) (∑ i ∈ S5, 20 * ((W5 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))) := by
  have h := hasSum_sum (fun i hi => blkQ_hasSum ht i hi)
  convert h using 1
  funext ab
  exact latq_eq_sum t ab

theorem F5_qseries (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ S5, (W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))
      = (1 / 20) * ∑' n : ℕ, (c5 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q5_fiber] at h2
  rw [h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem F5_qseries_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (c5 n : ℝ) * Real.exp (-(Real.pi * n * t)))
      (20 * ∑ i ∈ S5, (W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t))) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q5_fiber] at h2
  rw [Finset.mul_sum]
  exact h2

theorem F5_qseries_x (x : ℝ) (hx : 0 < x) :
    (∑ i ∈ S5, (W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) x *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) x))
      = (1 / 20) * ∑' n : ℕ, (c5 n : ℝ) * Real.exp (-(Real.pi * n * x / 400)) := by
  have h := F5_qseries (x / 400) (by positivity)
  rw [show (400 : ℝ) * (x / 400) = x by ring] at h
  rw [h]
  congr 1
  refine tsum_congr (fun n => ?_)
  congr 2
  ring

end E5L

#print axioms E5L.F5_qseries
#print axioms E5L.F5_qseries_hasSum
#print axioms E5L.F5_qseries_x

/-! ### the peer link: c5 n = E5Q.LFunction n for n ≥ 1 -/

theorem E32_LFunction_eq_hc (n : ℕ) : E32Q.LFunction n = hc n := by
  have hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p := by
    intro p hp hp2
    haveI hF : Fact p.Prime := ⟨hp⟩
    rw [hcA6_odd_prime p hp2]
    have hap := E32_ap_formula p hF.out hp2
    simp only at hap
    rw [hap]
    have hcnt := E32_red_count_odd p hp2
    simp only at hcnt
    rw [hcnt]
    push_cast
    ring
  refine E32_wallA hcA6 hm6 (fun p hp => ?_) (fun p hp k => ?_) n
  · by_cases h2 : p = 2
    · subst h2
      have a := E32_LFunction_ppow_zero 1 le_rfl
      rw [pow_one] at a
      rw [a]; show (0 : ℤ) = hc 2; rw [hc_even (by decide)]
    · exact hprime p hp h2
  · by_cases h2 : p = 2
    · subst h2
      show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hc (2 ^ k)
      rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2)]
      simp
    · rw [if_neg h2]; exact hrec6 p hp h2 k

theorem chi5_bridge (n : ℕ) : χ5 n = E5L.chi5 n := by
  have h1 : χ5 n = quadraticChar (ZMod 5) ((n % 5 : ℕ) : ZMod 5) := by
    rw [ZMod.natCast_mod]; rfl
  have h2 : E5L.chi5 n = E5L.chi5Z ((n % 5 : ℕ) : ℤ) := by
    unfold E5L.chi5 E5L.chi5Z
    have : ((n % 5 : ℕ) : ℤ) % 5 = (n : ℤ) % 5 := by omega
    rw [this]
  rw [h1, h2]
  have hk : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize n % 5 = k at hk ⊢
  interval_cases k <;> first | decide | rfl | (simp [E5L.chi5Z]; decide)

theorem c5_eq_E5_LFunction (n : ℕ) (hn : n ≠ 0) : E5L.c5 n = E5Q.LFunction n := by
  rw [E5_coeff_match_final n hn, ← E32_LFunction_eq_hc, E5L.c5, chi5_bridge]

/-- the q-series with Mathlib's own E5 coefficients. -/
theorem F5_qseries_E5 (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))
      = (1 / 20) * ∑' n : ℕ, (E5Q.LFunction n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  rw [E5L.F5_qseries t ht]
  congr 1
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [E5L.c5_zero]
  · rw [c5_eq_E5_LFunction n h.ne']

#print axioms E32_LFunction_eq_hc
#print axioms chi5_bridge
#print axioms c5_eq_E5_LFunction
#print axioms F5_qseries_E5
