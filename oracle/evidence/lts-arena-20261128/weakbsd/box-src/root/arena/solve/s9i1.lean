import FormalConjectures.WeakBSDPriv.E32Close
/- 36a1 loop step: the SCALED CM functional-equation pair. f(x) = E_a(αx) O_b(βx) satisfies the
   weight-2 functional equation with g(x) = α^(-1/2) β^(-3/2) C_a(x/α) S_b(x/β). -/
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


/- 36a1 completed L-function, CORRECTED argument order (evenKernel a (12x) * oddKernel b (36x)),
   matching C36_kernel_pos and the two block Mellin identities. -/
noncomputable def LambdaC36' (s : ℂ) : ℂ :=
  (cmFEPairS ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36 (by norm_num) (by norm_num)).Λ s +
  (cmFEPairS ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36 (by norm_num) (by norm_num)).Λ s

theorem LambdaC36'_differentiable : Differentiable ℂ LambdaC36' := fun s =>
  (cmFEPairS_differentiable _ _ _ _ _ _ s).add (cmFEPairS_differentiable _ _ _ _ _ _ s)

theorem LambdaC36'_eq_mellin (s : ℂ) :
    LambdaC36' s =
      mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s +
      mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s := by
  unfold LambdaC36'
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl, WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

open HurwitzZeta Filter

theorem c36_pair3 (j : ℕ) {y : ℝ} (hy : 1 / 6 ≤ y) :
    ((3 * j + 2 : ℕ) : ℝ) * Real.exp (-Real.pi * ((3 * j + 2 : ℕ) : ℝ) ^ 2 * y)
      < ((3 * j + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((3 * j + 1 : ℕ) : ℝ) ^ 2 * y) := by
  push_cast
  set a : ℝ := 3 * j + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hsplit : Real.exp (-Real.pi * (a + 1) ^ 2 * y)
      = Real.exp (-Real.pi * a ^ 2 * y) * Real.exp (-(Real.pi * (2 * a + 1) * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : Real.exp (Real.pi / 2) ≤ Real.exp (Real.pi * (2 * a + 1) * y) := by
    apply Real.exp_le_exp.mpr
    have hp := Real.pi_pos
    have h8 : 1 / 2 ≤ (2 * a + 1) * y := by nlinarith
    have h9 := mul_le_mul_of_nonneg_left h8 hp.le
    have e : Real.pi * (2 * a + 1) * y = Real.pi * ((2 * a + 1) * y) := by ring
    rw [e]; linarith
  have hratio : (a + 1) * Real.exp (-(Real.pi * (2 * a + 1) * y)) < a := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have h3 := exp_pi_half_gt_three
    have : a + 1 ≤ 2 * a := by linarith
    nlinarith [Real.exp_pos (Real.pi / 2)]
  have hpos := Real.exp_pos (-Real.pi * a ^ 2 * y)
  rw [show (3 * (j : ℝ) + 2) = a + 1 by rw [ha]; ring, hsplit]
  calc (a + 1) * (Real.exp (-Real.pi * a ^ 2 * y) * Real.exp (-(Real.pi * (2 * a + 1) * y)))
      = ((a + 1) * Real.exp (-(Real.pi * (2 * a + 1) * y))) * Real.exp (-Real.pi * a ^ 2 * y) := by ring
    _ < a * Real.exp (-Real.pi * a ^ 2 * y) := mul_lt_mul_of_pos_right hratio hpos

theorem c36_sinKernel_third_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (n : ℝ) * Real.sin (2 * Real.pi * n / 3) * Real.exp (-Real.pi * n ^ 2 * t))
      (sinKernel ((1 / 3 : ℝ) : UnitAddCircle) t) := by
  have h := (hasSum_int_sinKernel (1 / 3) ht).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  convert h using 1
  funext n
  have e : 2 * ↑Real.pi * Complex.I * ((1 / 3 : ℝ) : ℂ) * (n : ℂ) = ((2 * Real.pi * n / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im, Complex.neg_im,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_im]
  ring

noncomputable def c36g (t : ℝ) (m : ℕ) : ℝ := (m : ℝ) * Real.sin (2 * Real.pi * m / 3) * Real.exp (-Real.pi * (m : ℝ) ^ 2 * t)
noncomputable def c36f (t : ℝ) (n : ℕ) : ℝ := c36g t n + c36g t (n + 1)

lemma c36_sin3 (k r : ℕ) : Real.sin (2 * Real.pi * ((3 * k + r : ℕ) : ℝ) / 3) = Real.sin (2 * Real.pi * r / 3) := by
  have : 2 * Real.pi * ((3 * k + r : ℕ) : ℝ) / 3 = 2 * Real.pi * r / 3 + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [this, Real.sin_add_int_mul_two_pi]

lemma c36g0 (t : ℝ) (k : ℕ) : c36g t (3 * k) = 0 := by
  unfold c36g
  have : Real.sin (2 * Real.pi * ((3 * k : ℕ) : ℝ) / 3) = 0 := by
    rw [show 2 * Real.pi * ((3 * k : ℕ) : ℝ) / 3 = ((2 * k : ℕ) : ℤ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  rw [this]; ring
lemma c36g1 (t : ℝ) (k : ℕ) : c36g t (3 * k + 1) =
    Real.sin (Real.pi / 3) * (((3 * k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((3 * k + 1 : ℕ) : ℝ) ^ 2 * t)) := by
  unfold c36g; rw [c36_sin3 k 1]
  rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring, Real.sin_pi_sub]; ring
lemma c36g2 (t : ℝ) (k : ℕ) : c36g t (3 * k + 2) =
    -(Real.sin (Real.pi / 3) * (((3 * k + 2 : ℕ) : ℝ) * Real.exp (-Real.pi * ((3 * k + 2 : ℕ) : ℝ) ^ 2 * t))) := by
  unfold c36g; rw [c36_sin3 k 2]
  rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring, Real.sin_add_pi]; ring

lemma c36_blk {t : ℝ} (ht : 1 / 6 ≤ t) (i : ℕ) :
    0 < c36f t (3 * i) + c36f t (3 * i + 1) + c36f t (3 * i + 2) := by
  unfold c36f
  rw [show 3 * i + 1 + 1 = 3 * i + 2 by ring, show 3 * i + 2 + 1 = 3 * (i + 1) by ring, c36g0, c36g0, c36g1, c36g2]
  have hS : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hd := mul_lt_mul_of_pos_left (c36_pair3 i ht) hS
  linarith

theorem c36_sinKernel_third_pos {t : ℝ} (ht : 1 / 6 ≤ t) : 0 < sinKernel ((1 / 3 : ℝ) : UnitAddCircle) t := by
  have ht0 : 0 < t := by linarith
  have h := (c36_sinKernel_third_hasSum ht0).nat_add_neg_add_one
  have hp : ∀ j : ℕ, ((j : ℤ) : ℝ) * Real.sin (2 * Real.pi * ((j : ℤ) : ℝ) / 3) * Real.exp (-Real.pi * ((j : ℤ) : ℝ) ^ 2 * t)
      + ((-((j : ℤ) + 1) : ℤ) : ℝ) * Real.sin (2 * Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) / 3)
          * Real.exp (-Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) ^ 2 * t) = c36f t j := by
    intro j; unfold c36f c36g; push_cast
    rw [show 2 * Real.pi * -((j : ℝ) + 1) / 3 = -(2 * Real.pi * ((j : ℝ) + 1) / 3) by ring, Real.sin_neg]; ring
  simp_rw [hp] at h
  have hpart : ∀ K : ℕ, (∑ n ∈ Finset.range 3, c36f t n) ≤ ∑ n ∈ Finset.range (3 * (K + 1)), c36f t n := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have e : ∑ n ∈ Finset.range (3 * (K + 1 + 1)), c36f t n
          = ∑ n ∈ Finset.range (3 * (K + 1)), c36f t n
            + (c36f t (3 * (K + 1)) + c36f t (3 * (K + 1) + 1) + c36f t (3 * (K + 1) + 2)) := by
        rw [show 3 * (K + 1 + 1) = 3 * (K + 1) + 2 + 1 by omega, Finset.sum_range_succ _ (3 * (K + 1) + 2),
          Finset.sum_range_succ _ (3 * (K + 1) + 1), Finset.sum_range_succ _ (3 * (K + 1))]
        ring
      rw [e]
      have hb := c36_blk ht (K + 1)
      linarith
  have h0 : 0 < ∑ n ∈ Finset.range 3, c36f t n := by
    have := c36_blk ht 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at *
    norm_num at this ⊢
    linarith
  have hmono : Tendsto (fun K : ℕ => 3 * (K + 1)) atTop atTop :=
    tendsto_atTop_mono (fun K => show id K ≤ 3 * (K + 1) by simp only [id]; omega) tendsto_id
  have htend := h.tendsto_sum_nat.comp hmono
  have hge : (∑ n ∈ Finset.range 3, c36f t n) ≤ sinKernel ((1 / 3 : ℝ) : UnitAddCircle) t :=
    ge_of_tendsto htend (Eventually.of_forall (fun K => hpart K))
  linarith

theorem c36_oddKernel_third_pos {x : ℝ} (hx : 3 / 2 ≤ x) : 0 < oddKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  have hx0 : 0 < x := by linarith
  have h := hasSum_int_oddKernel (1 / 3) hx0
  have hp := h.nat_add_neg_add_one
  have hy : (1 : ℝ) / 6 ≤ x / 9 := by linarith
  have hterm : ∀ j : ℕ, 0 < ((j : ℤ) + (1 / 3 : ℝ)) * Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 3) ^ 2 * x)
      + (((-(j + 1 : ℤ)) : ℝ) + 1 / 3) * Real.exp (-Real.pi * (((-(j + 1 : ℤ)) : ℤ) + (1 / 3 : ℝ)) ^ 2 * x) := by
    intro j
    have hd := c36_pair3 j hy
    push_cast at hd ⊢
    have e1 : ((j : ℝ) + 1 / 3) * Real.exp (-Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x)
        = (3 * j + 1) / 3 * Real.exp (-Real.pi * (3 * j + 1) ^ 2 * (x / 9)) := by
      congr 1 <;> [ring; (congr 1; ring)]
    have e2 : (-((j : ℝ) + 1) + 1 / 3) * Real.exp (-Real.pi * (-((j : ℝ) + 1) + 1 / 3) ^ 2 * x)
        = -((3 * j + 2) / 3 * Real.exp (-Real.pi * (3 * j + 2) ^ 2 * (x / 9))) := by
      rw [show (-((j : ℝ) + 1) + 1 / 3) = -((3 * j + 2) / 3) by ring, neg_mul]
      congr 2; congr 1; ring
    rw [e1, e2]
    linarith
  rw [← hp.tsum_eq]
  refine lt_of_lt_of_le ?_ (hp.summable.le_tsum 0 (fun j _ => ?_))
  · have := hterm 0; push_cast at this ⊢; linarith
  · have := (hterm j).le; push_cast at this ⊢; linarith

theorem c36_oddKernel_third_pos_all {x : ℝ} (hx : 0 < x) : 0 < oddKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  rcases le_or_gt (3 / 2) x with h | h
  · exact c36_oddKernel_third_pos h
  · rw [oddKernel_functional_equation]
    have h1 : 2 / 3 < 1 / x := by rw [lt_div_iff₀ hx]; linarith
    exact mul_pos (by positivity) (c36_sinKernel_third_pos (by linarith))

theorem c36_evenKernel_pos (a : ℝ) {x : ℝ} (hx : 0 < x) : 0 < evenKernel (a : UnitAddCircle) x := by
  have h := hasSum_int_evenKernel a hx
  rw [← h.tsum_eq]
  exact (Real.exp_pos _).trans_le (h.summable.le_tsum 0 (fun n _ => (Real.exp_pos _).le))

theorem c36_int_even_odd {f : ℤ → ℝ} {a b : ℝ} (he : HasSum (fun k : ℤ => f (2 * k)) a)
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

theorem c36_odd23 (x : ℝ) :
    oddKernel ((2 / 3 : ℝ) : UnitAddCircle) x = -oddKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  have e : ((2 / 3 : ℝ) : UnitAddCircle) = -((1 / 3 : ℝ) : UnitAddCircle) := by
    rw [show (2 / 3 : ℝ) = -(1 / 3) + 1 by norm_num, AddCircle.coe_add_period, AddCircle.coe_neg]
  rw [e, oddKernel_neg]

theorem c36_sixth_id {s : ℝ} (hs : 0 < s) :
    oddKernel ((1 / 3 : ℝ) : UnitAddCircle) (s / 4)
      = 2 * oddKernel ((1 / 6 : ℝ) : UnitAddCircle) s + 2 * oddKernel ((2 / 3 : ℝ) : UnitAddCircle) s := by
  have h3 := hasSum_int_oddKernel (1 / 3) (by positivity : 0 < s / 4)
  have he : HasSum (fun k : ℤ => (((2 * k : ℤ) : ℝ) + 1 / 3) * Real.exp (-Real.pi * (((2 * k : ℤ) : ℝ) + 1 / 3) ^ 2 * (s / 4)))
      (2 * oddKernel ((1 / 6 : ℝ) : UnitAddCircle) s) := by
    have := (hasSum_int_oddKernel (1 / 6) hs).mul_left 2
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (2 * (k : ℝ) + 1 / 3) ^ 2 * (s / 4) = -Real.pi * ((k : ℝ) + 1 / 6) ^ 2 * s by ring]; ring
  have ho : HasSum (fun k : ℤ => (((2 * k + 1 : ℤ) : ℝ) + 1 / 3) * Real.exp (-Real.pi * (((2 * k + 1 : ℤ) : ℝ) + 1 / 3) ^ 2 * (s / 4)))
      (2 * oddKernel ((2 / 3 : ℝ) : UnitAddCircle) s) := by
    have := (hasSum_int_oddKernel (2 / 3) hs).mul_left 2
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (2 * (k : ℝ) + 1 + 1 / 3) ^ 2 * (s / 4) = -Real.pi * ((k : ℝ) + 2 / 3) ^ 2 * s by ring]; ring
  have := c36_int_even_odd (f := fun n : ℤ => ((n : ℝ) + 1 / 3) * Real.exp (-Real.pi * ((n : ℝ) + 1 / 3) ^ 2 * (s / 4))) he ho
  exact h3.unique this

theorem C36_kernel_pos {t : ℝ} (ht : 0 < t) :
    0 < oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) * evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) +
      oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) * evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) := by
  have hs : 0 < 36 * t := by positivity
  have hB := c36_oddKernel_third_pos_all hs
  have hQ := c36_oddKernel_third_pos_all (by positivity : 0 < 36 * t / 4)
  have hid := c36_sixth_id hs
  rw [c36_odd23] at hid ⊢
  have hAB : 0 < oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) - oddKernel ((1 / 3 : ℝ) : UnitAddCircle) (36 * t) := by
    linarith
  have hE := even_diff_pos (by positivity : 0 < 12 * t)
  have hEh := c36_evenKernel_pos (1 / 2) (by positivity : 0 < 12 * t)
  have hE0 : 0 < evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) := by linarith
  have h1 := mul_pos hAB hE0
  have h2 := mul_pos hB hE
  nlinarith


/- 36a1: Lambda(1) > 0 and the conditional close (rank 0 + normalization -> WeakBSD), transplanted from E32. -/
open MeasureTheory Set

lemma cmFEPairS_strong (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    IsStrongFEPair (cmFEPairS a b α β hα hβ) := ⟨rfl, rfl⟩

noncomputable def C36K (x : ℝ) : ℝ :=
  evenKernel ((0 : ℝ) : UnitAddCircle) (12 * x) * oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * x)
    + evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * x) * oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * x)

theorem C36K_pos {x : ℝ} (hx : 0 < x) : 0 < C36K x := by
  have := C36_kernel_pos hx
  unfold C36K; linarith [mul_comm (oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * x))
    (evenKernel ((0 : ℝ) : UnitAddCircle) (12 * x)),
    mul_comm (oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * x))
    (evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * x))]

theorem LambdaC36'_one_ne_zero : LambdaC36' 1 ≠ 0 := by
  have h1 := (cmFEPairS_strong ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36
    (by norm_num) (by norm_num)).hasMellin 1
  have h2 := (cmFEPairS_strong ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36
    (by norm_num) (by norm_num)).hasMellin 1
  have hw : ∀ (F : ℝ → ℂ), mellin F 1 = ∫ x in Ioi (0 : ℝ), F x := by
    intro F; unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp
  have hc1 := h1.1; unfold MellinConvergent at hc1
  have hc1' : IntegrableOn (fun x => (cmFEPairS ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36
      (by norm_num) (by norm_num)).f x) (Ioi 0) := hc1.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hc2 := h2.1; unfold MellinConvergent at hc2
  have hc2' : IntegrableOn (fun x => (cmFEPairS ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36
      (by norm_num) (by norm_num)).f x) (Ioi 0) := hc2.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hsum : LambdaC36' 1 = ∫ x in Ioi (0 : ℝ), ((C36K x : ℝ) : ℂ) := by
    unfold LambdaC36'
    rw [← h1.2, ← h2.2, hw, hw, ← integral_add hc1' hc2']
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [cmFEPairS, C36K]; push_cast; ring
  have hint : IntegrableOn C36K (Ioi 0) := by
    have : IntegrableOn (fun x => ((C36K x : ℝ) : ℂ)) (Ioi 0) := by
      refine (hc1'.add hc2').congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, cmFEPairS, C36K]; push_cast; ring
    exact this.re
  have hpos : 0 < ∫ x in Ioi (0 : ℝ), C36K x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (f := C36K) (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun x hx => (C36K_pos hx).le)) hint).mpr ?_
    have : Function.support C36K ∩ Ioi 0 = Ioi 0 := by
      ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
      exact ⟨fun h => h.2, fun h => ⟨(C36K_pos h).ne', h⟩⟩
    rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  rw [hsum, integral_complex_ofReal]
  exact_mod_cast hpos.ne'

namespace C36R
def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).toAffine
end C36R

/-- THE 36a1 CLOSE, conditional on exactly two walls: rank 0 and the normalization identity. -/
theorem C36_weakBSD_of_walls (hrank : Module.finrank ℤ C36R.E.Point = 0) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaC36' s * G s = C36R.E.LSeries s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E := by
  have hd : Differentiable ℂ (fun s => LambdaC36' s * G s) := LambdaC36'_differentiable.mul hG
  refine ⟨fun s => LambdaC36' s * G s, ⟨fun z => (hd.analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have h0 : meromorphicOrderAt (fun s => LambdaC36' s * G s) 1 = 0 :=
    meromorphicOrderAt_eq_zero_of_analytic (L := fun s => LambdaC36' s * G s)
      ((LambdaC36'_differentiable.analyticAt 1).mul (hG.analyticAt 1))
      (mul_ne_zero LambdaC36'_one_ne_zero hG1)
  rw [h0, hrank]
  rfl

#print axioms C36_weakBSD_of_walls
