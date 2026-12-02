import FormalConjectures.Millennium.BSD
section E32Part
/-! /solve step 5 (/jspace): the CM twist-family kernel assembled into a WeakFEPair of weight 2 (k = 2, eps = 1,
f0 = g0 = 0), and its completed L-function entire. -/
open HurwitzZeta Filter Asymptotics

lemma exp_neg_isBigO_one' {p : ℝ} (hp : 0 < p) :
    (fun x : ℝ => Real.exp (-p * x)) =O[atTop] (fun _ => (1 : ℝ)) :=
  (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))).isBigO_one ℝ

lemma bounded_of_sub_exp {h : ℝ → ℝ} {c p : ℝ} (hp : 0 < p)
    (H : (fun x => h x - c) =O[atTop] fun x => Real.exp (-p * x)) : h =O[atTop] (fun _ => (1 : ℝ)) := by
  have := (H.trans (exp_neg_isBigO_one' hp)).add (isBigO_const_const c one_ne_zero atTop)
  simpa using this

lemma decay_mul {u v : ℝ → ℝ} (hu : u =O[atTop] (fun _ => (1 : ℝ))) {q : ℝ} (hq : 0 < q)
    (hv : v =O[atTop] fun x => Real.exp (-q * x)) (r : ℝ) :
    (fun x => ((u x * v x : ℝ) : ℂ) - 0) =O[atTop] fun x => x ^ r := by
  have huv : (fun x => u x * v x) =O[atTop] fun x => Real.exp (-q * x) := by simpa using hu.mul hv
  have h := huv.trans (isLittleO_exp_neg_mul_rpow_atTop hq r).isBigO
  simp only [sub_zero]
  exact (isBigO_norm_left.mp (by simpa [Complex.norm_real] using h.norm_left))

noncomputable def cmFEPair (a b : UnitAddCircle) : WeakFEPair ℂ where
  f x := ((evenKernel a x * oddKernel b x : ℝ) : ℂ)
  g x := ((cosKernel a x * sinKernel b x : ℝ) : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_evenKernel a).mul (continuousOn_oddKernel b))).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_cosKernel a).mul (continuousOn_sinKernel b))).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    simp only [one_mul]
    rw [evenKernel_functional_equation, oddKernel_functional_equation, one_div_one_div]
    have h1 : (1 / x) ^ ((1 : ℝ) / 2) * (1 / x) ^ ((3 : ℝ) / 2) = (x ^ (2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add (by positivity), Real.div_rpow zero_le_one hx'.le, Real.one_rpow,
        one_div]; norm_num
    have h2 : (0 : ℝ) < (1 / x) ^ ((1 : ℝ) / 2) := by positivity
    have h3 : (0 : ℝ) < (1 / x) ^ ((3 : ℝ) / 2) := by positivity
    have h4 : (0 : ℝ) < x ^ (2 : ℝ) := by positivity
    push_cast
    have : (1 / (1 / x) ^ ((1 : ℝ) / 2) * cosKernel a x) * (1 / (1 / x) ^ ((3 : ℝ) / 2) * sinKernel b x)
        = x ^ (2 : ℝ) * (cosKernel a x * sinKernel b x) := by
      have e : 1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2)) = x ^ (2 : ℝ) := by
        rw [div_mul_div_comm, one_mul, h1, one_div, inv_inv]
      calc _ = (1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2))) * (cosKernel a x * sinKernel b x) := by ring
        _ = _ := by rw [e]
    rw [smul_eq_mul]
    exact_mod_cast this
  hf_top r := by
    obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub a
    obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel b
    exact decay_mul (bounded_of_sub_exp hp hE) hq hO r
  hg_top r := by
    obtain ⟨p, hp, hC⟩ := isBigO_atTop_cosKernel_sub a
    obtain ⟨q, hq, hS⟩ := isBigO_atTop_sinKernel b
    exact decay_mul (bounded_of_sub_exp hp hC) hq hS r

/-- The completed CM L-function of the twist family is entire: no pole anywhere, s = 1 included. -/
theorem cmFEPair_differentiable (a b : UnitAddCircle) (s : ℂ) :
    DifferentiableAt ℂ (cmFEPair a b).Λ s :=
  (cmFEPair a b).differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)

/-- Functional equation of the completed CM L-function: Λ(2 - s) = Λ_symm(s), root number +1. -/
theorem cmFEPair_feq (a b : UnitAddCircle) (s : ℂ) :
    (cmFEPair a b).Λ (2 - s) = (cmFEPair a b).symm.Λ s := by
  have := (cmFEPair a b).functional_equation s
  simpa [cmFEPair] using this
/-! /solve#2 step 10 (/thinkbigger): the PAIR-DOMINATION lemma behind η³ > 0 (no triple product):
for every j and every y ≥ 1/16, (4j+1) e^{-π(4j+1)² y} > (4j+3) e^{-π(4j+3)² y}. -/

lemma exp_pi_half_gt_three : (3 : ℝ) < Real.exp (Real.pi / 2) := by
  have h1 : (3 : ℝ) < 1 + Real.pi / 2 + (Real.pi / 2) ^ 2 / 2 := by nlinarith [Real.pi_gt_three]
  have h2 : 1 + Real.pi / 2 + (Real.pi / 2) ^ 2 / 2 ≤ Real.exp (Real.pi / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    linarith
  linarith

theorem pair_domination (j : ℕ) {y : ℝ} (hy : 1 / 16 ≤ y) :
    ((4 * j + 3 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * j + 3 : ℕ) : ℝ) ^ 2 * y)
      < ((4 * j + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * j + 1 : ℕ) : ℝ) ^ 2 * y) := by
  push_cast
  set a : ℝ := 4 * j + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  -- e^{-π(a+2)² y} = e^{-π a² y} · e^{-4π(a+1) y}
  have hsplit : Real.exp (-Real.pi * (a + 2) ^ 2 * y)
      = Real.exp (-Real.pi * a ^ 2 * y) * Real.exp (-(4 * Real.pi * (a + 1) * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : Real.exp (Real.pi / 2) ≤ Real.exp (4 * Real.pi * (a + 1) * y) := by
    apply Real.exp_le_exp.mpr
    have h2 : (2 : ℝ) ≤ a + 1 := by linarith
    have hp := Real.pi_pos
    have h8 : 1 / 8 ≤ (a + 1) * y := by nlinarith
    have h9 := mul_le_mul_of_nonneg_left h8 (le_of_lt (by positivity : (0 : ℝ) < 4 * Real.pi))
    have e : 4 * Real.pi * (a + 1) * y = 4 * Real.pi * ((a + 1) * y) := by ring
    rw [e]; linarith
  have hratio : (a + 2) * Real.exp (-(4 * Real.pi * (a + 1) * y)) < a := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have h3 := exp_pi_half_gt_three
    have : a + 2 ≤ 3 * a := by linarith
    nlinarith [Real.exp_pos (Real.pi / 2)]
  have hpos := Real.exp_pos (-Real.pi * a ^ 2 * y)
  rw [show (4 * (j : ℝ) + 3) = a + 2 by rw [ha]; ring, hsplit]
  calc (a + 2) * (Real.exp (-Real.pi * a ^ 2 * y) * Real.exp (-(4 * Real.pi * (a + 1) * y)))
      = ((a + 2) * Real.exp (-(4 * Real.pi * (a + 1) * y))) * Real.exp (-Real.pi * a ^ 2 * y) := by ring
    _ < a * Real.exp (-Real.pi * a ^ 2 * y) := mul_lt_mul_of_pos_right hratio hpos
/-! /solve#2 step 12 (/thinkbigger): REAL form of the dual odd kernel at a = 1/4:
sinKernel (1/4) t = Σ_n n·sin(π n / 2)·e^{-π n² t}. -/
open HurwitzZeta

theorem sinKernel_quarter_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (n : ℝ) * Real.sin (Real.pi * n / 2) * Real.exp (-Real.pi * n ^ 2 * t))
      (sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t) := by
  have h := (hasSum_int_sinKernel (1 / 4) ht).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  convert h using 1
  funext n
  have e : 2 * ↑Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) * (n : ℂ) = ((Real.pi * n / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im, Complex.neg_im,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_im]
  ring

/-! /solve#2 step 13 (/kbk rapid r1): sinKernel (1/4) t > 0 for every t ≥ 1/16 (blocks of four = pair_domination). -/
open HurwitzZeta Filter

noncomputable def gq (t : ℝ) (m : ℕ) : ℝ := (m : ℝ) * Real.sin (Real.pi * m / 2) * Real.exp (-Real.pi * (m : ℝ) ^ 2 * t)

lemma sin_quarter (k : ℕ) (r : ℕ) : Real.sin (Real.pi * ((4 * k + r : ℕ) : ℝ) / 2) = Real.sin (Real.pi * r / 2) := by
  have : Real.pi * ((4 * k + r : ℕ) : ℝ) / 2 = Real.pi * r / 2 + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [this, Real.sin_add_int_mul_two_pi]

lemma gq0 (t : ℝ) (k : ℕ) : gq t (4 * k) = 0 := by
  unfold gq
  have : Real.sin (Real.pi * ((4 * k : ℕ) : ℝ) / 2) = 0 := by
    rw [show Real.pi * ((4 * k : ℕ) : ℝ) / 2 = ((2 * k : ℕ) : ℤ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  rw [this]; ring
lemma gq2 (t : ℝ) (k : ℕ) : gq t (4 * k + 2) = 0 := by
  unfold gq; rw [sin_quarter k 2]
  rw [show Real.pi * ((2 : ℕ) : ℝ) / 2 = Real.pi by push_cast; ring, Real.sin_pi]; ring
lemma gq1 (t : ℝ) (k : ℕ) : gq t (4 * k + 1) = ((4 * k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * k + 1 : ℕ) : ℝ) ^ 2 * t) := by
  unfold gq; rw [sin_quarter k 1]
  rw [show Real.pi * ((1 : ℕ) : ℝ) / 2 = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]; ring
lemma gq3 (t : ℝ) (k : ℕ) : gq t (4 * k + 3) = -(((4 * k + 3 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * k + 3 : ℕ) : ℝ) ^ 2 * t)) := by
  unfold gq; rw [sin_quarter k 3]
  rw [show Real.pi * ((3 : ℕ) : ℝ) / 2 = Real.pi / 2 + Real.pi by push_cast; ring, Real.sin_add_pi,
    Real.sin_pi_div_two]; ring

lemma blk {t : ℝ} (ht : 1 / 16 ≤ t) (i : ℕ) :
    0 < (gq t (4 * i + 3) + gq t (4 * i + 3 + 1)) + (gq t (4 * i + 2) + gq t (4 * i + 2 + 1))
      + (gq t (4 * i + 1) + gq t (4 * i + 1 + 1)) + (gq t (4 * i) + gq t (4 * i + 1)) := by
  rw [show 4 * i + 3 + 1 = 4 * (i + 1) by ring, show 4 * i + 2 + 1 = 4 * i + 3 by ring,
    show 4 * i + 1 + 1 = 4 * i + 2 by ring, gq0, gq0, gq2, gq1, gq3]
  have hd := pair_domination i ht
  push_cast at hd ⊢
  linarith

theorem sinKernel_quarter_pos {t : ℝ} (ht : 1 / 16 ≤ t) : 0 < sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t := by
  have ht0 : 0 < t := by linarith
  have h := (sinKernel_quarter_hasSum ht0).nat_add_neg_add_one
  have hp : ∀ j : ℕ, ((j : ℤ) : ℝ) * Real.sin (Real.pi * ((j : ℤ) : ℝ) / 2) * Real.exp (-Real.pi * ((j : ℤ) : ℝ) ^ 2 * t)
      + ((-((j : ℤ) + 1) : ℤ) : ℝ) * Real.sin (Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) / 2)
          * Real.exp (-Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) ^ 2 * t) = gq t j + gq t (j + 1) := by
    intro j; unfold gq; push_cast
    rw [show Real.pi * -((j : ℝ) + 1) / 2 = -(Real.pi * ((j : ℝ) + 1) / 2) by ring, Real.sin_neg]; ring
  simp_rw [hp] at h
  have hpart : ∀ K : ℕ, (∑ n ∈ Finset.range 4, (gq t n + gq t (n + 1)))
      ≤ ∑ n ∈ Finset.range (4 * (K + 1)), (gq t n + gq t (n + 1)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      set f : ℕ → ℝ := fun n => gq t n + gq t (n + 1) with hf
      set m := 4 * (K + 1) with hm
      have e : ∑ n ∈ Finset.range (4 * (K + 1 + 1)), f n
          = ∑ n ∈ Finset.range m, f n + (f m + f (m + 1) + f (m + 2) + f (m + 3)) := by
        rw [show 4 * (K + 1 + 1) = m + 3 + 1 by omega, Finset.sum_range_succ _ (m + 3),
          Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m]
        ring
      rw [e]
      have hb := blk ht (K + 1)
      have : 0 < f m + f (m + 1) + f (m + 2) + f (m + 3) := by
        simp only [hf, hm]
        rw [show 4 * (K + 1) + 2 + 1 = 4 * (K + 1) + 3 by ring, show 4 * (K + 1) + 1 + 1 = 4 * (K + 1) + 2 by ring] at hb ⊢
        linarith
      linarith
  have h0 : 0 < ∑ n ∈ Finset.range 4, (gq t n + gq t (n + 1)) := by
    have := blk ht 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at *
    norm_num at this ⊢
    linarith
  have hmono : Tendsto (fun K : ℕ => 4 * (K + 1)) atTop atTop :=
    tendsto_atTop_mono (fun K => show id K ≤ 4 * (K + 1) by simp only [id]; omega) tendsto_id
  have htend := h.tendsto_sum_nat.comp hmono
  have hge : (∑ n ∈ Finset.range 4, (gq t n + gq t (n + 1))) ≤ sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t :=
    ge_of_tendsto htend (Eventually.of_forall (fun K => hpart K))
  linarith

/-! /solve#2 step 11 (/impossible): η³ half of Λ(1) > 0 for E32 - oddKernel (1/4) x > 0 for every x ≥ 1, by
pairing n = j with n = -j-1 in the ℤ-sum and pair_domination at y = x/16. -/
open HurwitzZeta

theorem oddKernel_quarter_pos {x : ℝ} (hx : 1 ≤ x) : 0 < oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  have hx0 : 0 < x := by linarith
  have h := hasSum_int_oddKernel (1 / 4) hx0
  have hp := h.nat_add_neg_add_one
  have hy : (1 : ℝ) / 16 ≤ x / 16 := by linarith
  -- each paired term is positive
  have hterm : ∀ j : ℕ, 0 < ((j : ℤ) + (1 / 4 : ℝ)) * Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 4) ^ 2 * x)
      + (((-(j + 1 : ℤ)) : ℝ) + 1 / 4) * Real.exp (-Real.pi * (((-(j + 1 : ℤ)) : ℤ) + (1 / 4 : ℝ)) ^ 2 * x) := by
    intro j
    have hd := pair_domination j hy
    push_cast at hd ⊢
    have e1 : ((j : ℝ) + 1 / 4) * Real.exp (-Real.pi * ((j : ℝ) + 1 / 4) ^ 2 * x)
        = (4 * j + 1) / 4 * Real.exp (-Real.pi * (4 * j + 1) ^ 2 * (x / 16)) := by
      congr 1 <;> [ring; (congr 1; ring)]
    have e2 : (-((j : ℝ) + 1) + 1 / 4) * Real.exp (-Real.pi * (-((j : ℝ) + 1) + 1 / 4) ^ 2 * x)
        = -((4 * j + 3) / 4 * Real.exp (-Real.pi * (4 * j + 3) ^ 2 * (x / 16))) := by
      rw [show (-((j : ℝ) + 1) + 1 / 4) = -((4 * j + 3) / 4) by ring, neg_mul]
      congr 2; congr 1; ring
    rw [e1, e2]
    linarith
  rw [← hp.tsum_eq]
  refine lt_of_lt_of_le ?_ (hp.summable.le_tsum 0 (fun j _ => ?_))
  · have := hterm 0; push_cast at this ⊢; linarith
  · have := (hterm j).le; push_cast at this ⊢; linarith
/-! /solve#2 step 8 (/thinkbigger): two-regime positivity for L(E32,1) ≠ 0. Dual half:
cosKernel 0 y - cosKernel (1/2) y = Σ_n (1 - (-1)^n) e^{-π n² y} > 0 for every y > 0. -/
open HurwitzZeta

lemma phase_half (n : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * ↑n) = ((-1 : ℝ) ^ n : ℝ) := by
  rw [show 2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) = n * (↑Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  push_cast; rfl

theorem cos_diff_hasSum {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => (1 - (-1 : ℝ) ^ n) * Real.exp (-Real.pi * n ^ 2 * y))
      (cosKernel ((0 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y) := by
  rw [← Complex.hasSum_ofReal]
  have := (hasSum_int_cosKernel 0 hy).sub (hasSum_int_cosKernel (1 / 2) hy)
  have hf : (fun n : ℤ => (((1 - (-1 : ℝ) ^ n) * Real.exp (-Real.pi * n ^ 2 * y) : ℝ) : ℂ)) =
      fun b : ℤ => Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℝ) : ℂ) * ↑b) * ↑(Real.exp (-Real.pi * ↑b ^ 2 * y)) -
        Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * ↑b) * ↑(Real.exp (-Real.pi * ↑b ^ 2 * y)) := by
    funext n
    rw [phase_half]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    push_cast; ring
  have hv : (((cosKernel ((0 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y) : ℝ) : ℂ) =
      ↑(cosKernel ((0 : ℝ) : UnitAddCircle) y) - ↑(cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y) := by push_cast; rfl
  rw [hf, hv]; exact this

theorem cos_diff_pos {y : ℝ} (hy : 0 < y) :
    0 < cosKernel ((0 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y := by
  have h := cos_diff_hasSum hy
  have hnn : ∀ n : ℤ, 0 ≤ (1 - (-1 : ℝ) ^ n) * Real.exp (-Real.pi * n ^ 2 * y) := by
    intro n
    apply mul_nonneg _ (Real.exp_pos _).le
    rcases Int.even_or_odd n with he | ho
    · rw [he.neg_one_zpow]; norm_num
    · rw [ho.neg_one_zpow]; norm_num
  have h1 : 0 < (1 - (-1 : ℝ) ^ (1 : ℤ)) * Real.exp (-Real.pi * ((1 : ℤ) : ℝ) ^ 2 * y) := by
    apply mul_pos _ (Real.exp_pos _); norm_num
  rw [← h.tsum_eq]
  exact h1.trans_le (h.summable.le_tsum 1 (fun n _ => hnn n))

/-! /solve#2 step 9 (/jspace): the θ₄ factor of the E32 kernel is positive for EVERY x > 0, via the even functional
equation and cos_diff_pos (no triple product, no tail bound). -/
theorem even_diff_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((0 : ℝ) : UnitAddCircle) x - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x := by
  rw [evenKernel_functional_equation, evenKernel_functional_equation, ← mul_sub]
  exact mul_pos (by positivity) (cos_diff_pos (by positivity))

/-- odd symmetry: the second lattice's odd factor is minus the first's. -/
theorem oddKernel_neg_quarter (x : ℝ) :
    oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) x = - oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  have := oddKernel_neg ((1 / 4 : ℝ) : UnitAddCircle) x
  simpa using this

/-! /solve#2 step 14 (/thinkbigger): the FULL two-lattice kernel of y² = x³ - x is positive at every x > 0. -/

theorem oddKernel_quarter_pos_all {x : ℝ} (hx : 0 < x) : 0 < oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  rcases le_or_gt 1 x with h | h
  · exact oddKernel_quarter_pos h
  · rw [oddKernel_functional_equation]
    have h1 : 1 < 1 / x := by rw [lt_div_iff₀ hx]; linarith
    exact mul_pos (by positivity) (sinKernel_quarter_pos (by linarith))

/-- the E32 kernel (lattices (0, 1/4) and (1/2, -1/4)) is strictly positive for every x > 0. -/
theorem E32_kernel_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((0 : ℝ) : UnitAddCircle) x * oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x
      + evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x * oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) x := by
  rw [oddKernel_neg_quarter]
  have := mul_pos (oddKernel_quarter_pos_all hx) (even_diff_pos hx)
  linarith

/-! /solve#2 step 15 (/jspace): Λ_E32(1) > 0. Each cmFEPair is STRONG (f₀ = g₀ = 0), so Λ(s) = mellin f s for all s;
at s = 1 the sum of the two lattice pairs is ∫₀^∞ (E32 kernel) > 0. -/
open MeasureTheory Set

lemma cmFEPair_strong (a b : UnitAddCircle) : IsStrongFEPair (cmFEPair a b) := ⟨rfl, rfl⟩

/-- the real E32 kernel -/
noncomputable def E32K (x : ℝ) : ℝ :=
  evenKernel ((0 : ℝ) : UnitAddCircle) x * oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x
    + evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x * oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) x

theorem Lambda_E32_one :
    (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).Λ 1
      + (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).Λ 1
      = ((∫ x in Ioi (0 : ℝ), E32K x : ℝ) : ℂ) ∧ 0 < ∫ x in Ioi (0 : ℝ), E32K x := by
  have h1 := (cmFEPair_strong ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).hasMellin 1
  have h2 := (cmFEPair_strong ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).hasMellin 1
  -- at s = 1 the Mellin weight t^(s-1) is 1 on (0, ∞)
  have hw : ∀ (F : ℝ → ℂ), mellin F 1 = ∫ x in Ioi (0 : ℝ), F x := by
    intro F; unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp
  have hc1 : IntegrableOn (fun x => (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).f x) (Ioi 0) := by
    have := h1.1; unfold MellinConvergent at this
    refine this.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hc2 : IntegrableOn (fun x => (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).f x) (Ioi 0) := by
    have := h2.1; unfold MellinConvergent at this
    refine this.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hsum : (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).Λ 1
      + (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).Λ 1
      = ∫ x in Ioi (0 : ℝ), ((E32K x : ℝ) : ℂ) := by
    rw [← h1.2, ← h2.2, hw, hw, ← integral_add hc1 hc2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [cmFEPair, E32K]; push_cast; ring
  have hint : IntegrableOn E32K (Ioi 0) := by
    have : IntegrableOn (fun x => ((E32K x : ℝ) : ℂ)) (Ioi 0) := by
      refine (hc1.add hc2).congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, cmFEPair, E32K]; push_cast; ring
    exact this.re
  refine ⟨by rw [hsum, integral_complex_ofReal], ?_⟩
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := E32K) (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun x hx => (E32_kernel_pos hx).le)) hint).mpr ?_
  have : Function.support E32K ∩ Ioi 0 = Ioi 0 := by
    ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨(E32_kernel_pos h).ne', h⟩⟩
  rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-! /solve#2 step 16 (/thinkbigger): ORDER 0 AT s = 1 for the completed E32 L-function, and for any normalization
L = Λ·G with G analytic and nonzero at 1. -/

/-- order 0 for an analytic function that does not vanish at the point -/
theorem meromorphicOrderAt_eq_zero_of_analytic {L : ℂ → ℂ} {z : ℂ} (hL : AnalyticAt ℂ L z) (hz : L z ≠ 0) :
    meromorphicOrderAt L z = 0 := by
  first
  | exact (meromorphicOrderAt_eq_zero_iff hL.meromorphicAt).mpr hz
  | (rw [hL.meromorphicOrderAt_eq]; simp [hL.analyticOrderAt_eq_zero.mpr hz])

/-- the completed E32 L-function -/
noncomputable def LambdaE32 (s : ℂ) : ℂ :=
  (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).Λ s
    + (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).Λ s

theorem LambdaE32_differentiable : Differentiable ℂ LambdaE32 := fun s =>
  (cmFEPair_differentiable _ _ s).add (cmFEPair_differentiable _ _ s)

theorem LambdaE32_one_ne_zero : LambdaE32 1 ≠ 0 := by
  obtain ⟨h, hpos⟩ := Lambda_E32_one
  unfold LambdaE32; rw [h]
  exact_mod_cast hpos.ne'

/-- ORDER 0 at s = 1 for Λ_E32 -/
theorem LambdaE32_order_one : meromorphicOrderAt LambdaE32 1 = 0 :=
  meromorphicOrderAt_eq_zero_of_analytic (LambdaE32_differentiable.analyticAt 1) LambdaE32_one_ne_zero

/-- ORDER 0 at s = 1 for every normalization L = Λ_E32 · G with G analytic and nonzero at 1 -/
theorem normalized_order_one {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) :
    meromorphicOrderAt (fun s => LambdaE32 s * G s) 1 = 0 :=
  meromorphicOrderAt_eq_zero_of_analytic ((LambdaE32_differentiable.analyticAt 1).mul hG)
    (mul_ne_zero LambdaE32_one_ne_zero hG1)

/-! /solve run 3 step 4 (/thinkbigger): stop proving ring identities, build the DESCENT FRAME itself.
A minus-Fermat solution exists ⇒ a minimal one (least |x|) exists. This is the induction spine every
branch of the descent plugs into. -/

def FermatMinus (x y z : ℤ) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 - y ^ 4 = z ^ 2

def FermatMinus.Minimal (x y z : ℤ) : Prop :=
  FermatMinus x y z ∧ ∀ x1 y1 z1 : ℤ, FermatMinus x1 y1 z1 → x.natAbs ≤ x1.natAbs

theorem FermatMinus.exists_minimal {x y z : ℤ} (h : FermatMinus x y z) :
    ∃ x0 y0 z0, FermatMinus.Minimal x0 y0 z0 := by
  classical
  let S : Set ℕ := {n | ∃ x1 y1 z1 : ℤ, FermatMinus x1 y1 z1 ∧ x1.natAbs = n}
  have hS : S.Nonempty := ⟨x.natAbs, x, y, z, h, rfl⟩
  obtain ⟨x0, y0, z0, h0, hx0⟩ := Nat.sInf_mem hS
  refine ⟨x0, y0, z0, h0, fun x1 y1 z1 h1 => ?_⟩
  rw [hx0]
  exact Nat.sInf_le ⟨x1, y1, z1, h1, rfl⟩

/-- The close of the descent, stated: no minimal solution exists ⇒ no solution at all. -/
theorem not_fermatMinus_of_no_minimal (hno : ∀ x y z, ¬ FermatMinus.Minimal x y z)
    {x y z : ℤ} : ¬ FermatMinus x y z := fun h => by
  obtain ⟨a, b, c, hm⟩ := FermatMinus.exists_minimal h
  exact hno a b c hm

/-! /solve run 3 step 5 (/jspace): descent rung 1 - a minimal solution is coprime. -/
theorem FermatMinus.coprime_of_minimal {x y z : ℤ} (hm : FermatMinus.Minimal x y z) :
    Int.gcd x y = 1 := by
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  by_contra hne
  have hp : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left y hx
  have hn1 : 1 < Int.gcd x y := by omega
  obtain ⟨a, hax⟩ := Int.gcd_dvd_left x y
  obtain ⟨b, hby⟩ := Int.gcd_dvd_right x y
  generalize hdef : ((Int.gcd x y : ℕ) : ℤ) = d at hax hby
  have hd1 : 1 < d := by rw [← hdef]; exact_mod_cast hn1
  have hd0 : 0 < d := by omega
  subst hax hby
  have h4 : (d ^ 2) ^ 2 ∣ z ^ 2 := ⟨a ^ 4 - b ^ 4, by rw [← h]; ring⟩
  obtain ⟨c, rfl⟩ : d ^ 2 ∣ z := (Int.pow_dvd_pow_iff two_ne_zero).1 h4
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hb : b ≠ 0 := by rintro rfl; simp at hy
  have hc : c ≠ 0 := by rintro rfl; simp at hz
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero _ hd0.ne'
  have hsol : a ^ 4 - b ^ 4 = c ^ 2 := by
    apply mul_left_cancel₀ hd4
    linear_combination h
  have hle := hmin a b c ⟨ha, hb, hc, hsol⟩
  rw [Int.natAbs_mul] at hle
  have hdn : 1 < d.natAbs := by omega
  have han : 0 < a.natAbs := Int.natAbs_pos.2 ha
  nlinarith

/-! /solve run 3 step 7 kbk round 1: the triple (y², z, x²) of a coprime minus-Fermat solution is
PRIMITIVE - gcd(y², z) = 1 - the exact hypothesis PythagoreanTriple.coprime_classification' needs. -/

theorem minus_fermat_primitive {x y z : ℤ} (hc : Int.gcd x y = 1) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    Int.gcd (y ^ 2) z = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one] at hc ⊢
  have h1 : IsCoprime (y ^ 2) (x ^ 4) := (hc.symm.pow (m := 2) (n := 4))
  have h2 : IsCoprime (y ^ 2) (x ^ 4 + y ^ 2 * (-(y ^ 2))) := h1.add_mul_left_right _
  have h3 : x ^ 4 + y ^ 2 * (-(y ^ 2)) = z ^ 2 := by linear_combination h
  rw [h3] at h2
  exact IsCoprime.of_mul_right_left (by simpa [sq] using h2)

/-! /solve run 3 step 8 (/thinkbigger): the DESCENT STEP itself, branch y odd. Mathlib's coprime
classification on the primitive triple (y², z, x²) gives m, n with y² = m² - n², x² = m² + n², and then
(xy)² = m⁴ - n⁴: a NEW minus-Fermat solution (m, n, xy). -/

theorem minus_fermat_descend_y_odd {x y z : ℤ} (hc : Int.gcd (y ^ 2) z = 1)
    (hy : y ^ 2 % 2 = 1) (hx : x ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ m n : ℤ, y ^ 2 = m ^ 2 - n ^ 2 ∧ x ^ 2 = m ^ 2 + n ^ 2 ∧
      m ^ 4 - n ^ 4 = (x * y) ^ 2 := by
  have hp : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination -h
  have hpos : 0 < x ^ 2 := by positivity
  obtain ⟨m, n, h1, -, h3, -⟩ := hp.coprime_classification' hc hy hpos
  refine ⟨m, n, h1, h3, ?_⟩
  have : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
  rw [this, h1, h3]; ring

/-! /solve run 3 step 9 (/jspace): the size measure question from step 8 RESOLVED - |x| works.
x² = m² + n² with n ≠ 0 forces m² < x², hence |m| < |x|. And n = 0 is impossible because it gives
z = 0. So the y-odd descent strictly shrinks |x|. -/

theorem descent_size {x m n : ℤ} (h3 : x ^ 2 = m ^ 2 + n ^ 2) (hn : n ≠ 0) :
    m.natAbs < x.natAbs := by
  have hn2 : 0 < n ^ 2 := by positivity
  have hlt : m ^ 2 < x ^ 2 := by linarith
  by_contra hc
  push_neg at hc
  have hle : (x.natAbs : ℤ) ^ 2 ≤ (m.natAbs : ℤ) ^ 2 := by
    have := Nat.pow_le_pow_left hc 2
    exact_mod_cast this
  rw [Int.natAbs_sq, Int.natAbs_sq] at hle
  linarith

theorem descent_n_ne_zero {x y z m n : ℤ} (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2)
    (h1 : y ^ 2 = m ^ 2 - n ^ 2) (h3 : x ^ 2 = m ^ 2 + n ^ 2) : n ≠ 0 := by
  rintro rfl
  have hx : x ^ 4 = (m ^ 2) ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h3]; ring
  have hy : y ^ 4 = (m ^ 2) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, h1]; ring
  have : z ^ 2 = 0 := by rw [← h, hx, hy]; ring
  exact hz (pow_eq_zero_iff two_ne_zero |>.1 this)

/-! /solve run 3 step 10 (/thinkbigger): the y-odd branch ASSEMBLED - a minimal minus-Fermat solution
cannot have y odd. -/
theorem FermatMinus.minimal_y_even {x y z : ℤ} (hm : FermatMinus.Minimal x y z) : y % 2 = 0 := by
  have hc := FermatMinus.coprime_of_minimal hm
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  by_contra hodd
  have hy1 : y % 2 = 1 := by omega
  have hy2 : y ^ 2 % 2 = 1 := by
    have : Odd y := Int.odd_iff.mpr hy1
    exact Int.odd_iff.mp (this.pow)
  obtain ⟨m, n, h1, h3, h4⟩ :=
    minus_fermat_descend_y_odd (minus_fermat_primitive hc h) hy2 hx h
  have hn := descent_n_ne_zero hz h h1 h3
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg n]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hle := hmin m n (x * y) ⟨hm0, hn, hxy, h4⟩
  have hlt := descent_size h3 hn
  omega

/-! /solve run 3 step 11 (/impossible): the y-even wall. Rung: classify (z, y², x²) with z odd. -/

theorem minus_fermat_classify_y_even {x y z : ℤ} (hc : Int.gcd z (y ^ 2) = 1) (hz : z % 2 = 1)
    (hx : x ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ m n : ℤ, z = m ^ 2 - n ^ 2 ∧ y ^ 2 = 2 * m * n ∧ x ^ 2 = m ^ 2 + n ^ 2 ∧
      Int.gcd m n = 1 ∧ ((m % 2 = 0 ∧ n % 2 = 1) ∨ (m % 2 = 1 ∧ n % 2 = 0)) ∧ 0 ≤ m := by
  have hp : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination -h
  have hpos : 0 < x ^ 2 := by positivity
  exact hp.coprime_classification' hc hz hpos


/-! /solve run 3 step 13 kbk round 1: the FIRST square split of the y-even branch.
y = 2w, m = 2k, y² = 2mn, gcd(m,n) = 1, k,n ≥ 0  ⟹  k = a², n = b². -/

theorem sq_of_coprime_nonneg {k n w : ℤ} (hg : Int.gcd k n = 1) (h : k * n = w ^ 2) (hk : 0 ≤ k) :
    ∃ a : ℤ, k = a ^ 2 := by
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one hg h
  · exact ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
    rw [ha, this]; ring

theorem first_split {w k n : ℤ} (h : (2 * w) ^ 2 = 2 * (2 * k) * n)
    (hg : Int.gcd (2 * k) n = 1) (hk : 0 ≤ k) (hn : 0 ≤ n) :
    (∃ a : ℤ, k = a ^ 2) ∧ ∃ b : ℤ, n = b ^ 2 := by
  have hkn : k * n = w ^ 2 := by linarith [h]
  have hg' : Int.gcd k n = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one] at hg ⊢
    exact IsCoprime.of_mul_left_right hg
  exact ⟨sq_of_coprime_nonneg hg' hkn hk,
    sq_of_coprime_nonneg (by rw [Int.gcd_comm]; exact hg') (by rw [mul_comm]; exact hkn) hn⟩

/-! /solve run 3 step 14 (/thinkbigger): the SECOND triple of the y-even branch, classified.
x² = b⁴ + 4a⁴ with b odd, gcd(b², 2a²) = 1  ⟹  a² = pq, b² = p² - q², x = p² + q². -/

theorem second_triple {a b x : ℤ} (h : x ^ 2 = b ^ 4 + 4 * a ^ 4)
    (hc : Int.gcd (b ^ 2) (2 * a ^ 2) = 1) (hb : b ^ 2 % 2 = 1) (hx : 0 < x) :
    ∃ p q : ℤ, b ^ 2 = p ^ 2 - q ^ 2 ∧ a ^ 2 = p * q ∧ x = p ^ 2 + q ^ 2 ∧
      Int.gcd p q = 1 ∧ 0 ≤ p := by
  have hp : PythagoreanTriple (b ^ 2) (2 * a ^ 2) x := by
    unfold PythagoreanTriple; linear_combination -h
  obtain ⟨p, q, h1, h2, h3, hg, -, hp0⟩ := hp.coprime_classification' hc hb hx
  exact ⟨p, q, h1, by linarith, h3, hg, hp0⟩

/-! /solve run 3 step 15 (/jspace): the y-even branch's final rungs. p·q = a², coprime, nonneg ⟹
p = r², q = s²; then b² = r⁴ - s⁴ (a NEW minus-Fermat solution) and x = r⁴ + s⁴ forces |r| < |x|. -/

theorem final_descent {a b x p q : ℤ} (h1 : b ^ 2 = p ^ 2 - q ^ 2) (h2 : a ^ 2 = p * q)
    (h3 : x = p ^ 2 + q ^ 2) (hg : Int.gcd p q = 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ r s : ℤ, r ^ 4 - s ^ 4 = b ^ 2 ∧ x = r ^ 4 + s ^ 4 := by
  obtain ⟨r, hr⟩ := sq_of_coprime_nonneg hg h2.symm hp
  obtain ⟨s, hs⟩ := sq_of_coprime_nonneg (by rw [Int.gcd_comm]; exact hg)
    (by rw [mul_comm]; exact h2.symm) hq
  refine ⟨r, s, ?_, ?_⟩
  · rw [h1, hr, hs]; ring
  · rw [h3, hr, hs]; ring

theorem final_size {r s x : ℤ} (hx : x = r ^ 4 + s ^ 4) (hs : s ≠ 0) :
    r.natAbs < x.natAbs := by
  have hs4 : 0 < s ^ 4 := by positivity
  have hr : |r| ≤ r ^ 4 := by
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    · have h1 : 1 ≤ |r| := Int.one_le_abs h
      have : |r| ^ 4 = r ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
      have h4 : |r| ^ 1 ≤ |r| ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      rw [pow_one, this] at h4; exact h4
  have : |r| < |x| := by
    rw [abs_of_pos (by rw [hx]; positivity : (0:ℤ) < x)]; linarith
  zify; exact this

/-! /solve run 3 step 16 (/thinkbigger): the y-even branch ASSEMBLED, and the full theorem. -/

theorem core_step {X a b : ℤ} (hX : 0 < X) (h : X ^ 2 = b ^ 4 + 4 * a ^ 4)
    (hc : Int.gcd (b ^ 2) (2 * a ^ 2) = 1) (hb : b ^ 2 % 2 = 1) (ha : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ r s : ℤ, r ≠ 0 ∧ s ≠ 0 ∧ r ^ 4 - s ^ 4 = b ^ 2 ∧ r.natAbs < X.natAbs := by
  obtain ⟨p, q, h1, h2, h3, hg, hp⟩ := second_triple h hc hb hX
  have ha2 : 0 < a ^ 2 := by positivity
  have hp0 : 0 < p := by
    rcases eq_or_lt_of_le hp with hp' | hp'
    · rw [← hp'] at h2; simp at h2; exact absurd h2 ha
    · exact hp'
  have hq : 0 ≤ q := by nlinarith
  obtain ⟨r, s, hrs, hX'⟩ := final_descent h1 h2 h3 hg hp hq
  have hs : s ≠ 0 := by
    rintro rfl
    have hb2 : X = b ^ 2 := by rw [hX', ← hrs]; ring
    have : 4 * a ^ 4 = 0 := by rw [hb2] at h; linarith
    have ha4 : a ^ 4 = 0 := by linarith
    exact ha (pow_eq_zero_iff (n := 4) (by norm_num) |>.1 ha4)
  have hr : r ≠ 0 := by
    rintro rfl
    have : b ^ 2 + s ^ 4 = 0 := by linarith
    have : 0 < b ^ 2 := by positivity
    nlinarith [pow_two_nonneg (s ^ 2)]
  exact ⟨r, s, hr, hs, hrs, final_size hX' hs⟩

theorem FermatMinus.no_minimal (x y z : ℤ) : ¬ FermatMinus.Minimal x y z := by
  intro hm
  have hye := FermatMinus.minimal_y_even hm
  have hc := FermatMinus.coprime_of_minimal hm
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  -- x odd
  have hxo : x % 2 = 1 := by
    by_contra hxe
    have h2x : (2:ℤ) ∣ x := by omega
    have h2y : (2:ℤ) ∣ y := by omega
    have := Int.dvd_gcd h2x h2y
    rw [hc] at this; norm_num at this
  -- z odd
  have hzo : z % 2 = 1 := by
    obtain ⟨i, rfl⟩ : ∃ i, x = 2 * i + 1 := ⟨x / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, y = 2 * j := ⟨y / 2, by omega⟩
    by_contra hze
    obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩
    have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at h2
    generalize (i : ZMod 2) = a at h2
    generalize (j : ZMod 2) = b at h2
    generalize (k : ZMod 2) = c at h2
    revert a b c; decide
  have hcz : Int.gcd z (y ^ 2) = 1 := by
    rw [Int.gcd_comm]; exact minus_fermat_primitive hc h
  obtain ⟨m, n, -, hy2, hx2, hmn, hpar, hm0⟩ := minus_fermat_classify_y_even hcz hzo hx h
  have hy2pos : 0 < y ^ 2 := by positivity
  have hmpos : 0 < m := by
    rcases eq_or_lt_of_le hm0 with h' | h'
    · rw [← h'] at hy2; linarith
    · exact h'
  have hnpos : 0 < n := by nlinarith
  obtain ⟨w, rfl⟩ : ∃ w, y = 2 * w := ⟨y / 2, by omega⟩
  set X : ℤ := |x| with hXdef
  have hXpos : 0 < X := abs_pos.mpr hx
  have hXsq : X ^ 2 = x ^ 2 := sq_abs x
  have hXabs : X.natAbs = x.natAbs := Int.natAbs_abs x
  rcases hpar with ⟨hme, hno⟩ | ⟨hmo, hne⟩
  · -- m even
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := first_split hy2 hmn (by omega) hnpos.le
    have ha : a ≠ 0 := by rintro rfl; simp at hmpos
    have hb0 : b ≠ 0 := by rintro rfl; simp at hnpos
    have hXe : X ^ 2 = b ^ 4 + 4 * a ^ 4 := by rw [hXsq, hx2]; ring
    have hcc : Int.gcd (b ^ 2) (2 * a ^ 2) = 1 := by rw [Int.gcd_comm]; exact hmn
    obtain ⟨r, s, hr, hs, hrs, hlt⟩ := core_step hXpos hXe hcc hno ha hb0
    have := hmin r s b ⟨hr, hs, hb0, hrs⟩
    omega
  · -- n even
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hy2' : (2 * w) ^ 2 = 2 * (2 * k) * m := by rw [hy2]; ring
    have hg' : Int.gcd (2 * k) m = 1 := by rw [Int.gcd_comm]; exact hmn
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := first_split hy2' hg' (by omega) hmpos.le
    have ha : a ≠ 0 := by rintro rfl; simp at hnpos
    have hb0 : b ≠ 0 := by rintro rfl; simp at hmpos
    have hXe : X ^ 2 = b ^ 4 + 4 * a ^ 4 := by rw [hXsq, hx2]; ring
    obtain ⟨r, s, hr, hs, hrs, hlt⟩ := core_step hXpos hXe hmn hmo ha hb0
    have := hmin r s b ⟨hr, hs, hb0, hrs⟩
    omega

/-- **Fermat's right-triangle theorem** (minus-sign Fermat): x⁴ - y⁴ = z² has no solution in
nonzero integers. Mathlib has the plus sign (`not_fermat_42`); this is the minus sign. -/
theorem not_fermat_42_minus {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := fun h =>
  not_fermatMinus_of_no_minimal (fun a b c => FermatMinus.no_minimal a b c) ⟨hx, hy, hz, h⟩

theorem rat_sq_int_is_int (r : ℚ) (n : ℤ) (h : r ^ 2 = n) : ∃ m : ℤ, (m : ℚ) = r := by
  have h1 : (r ^ 2).den = 1 := by rw [h]; exact Rat.den_intCast n
  rw [Rat.den_pow] at h1
  have hden : r.den = 1 := by
    rcases Nat.pow_eq_one.1 h1 with h2 | h2
    · exact h2
    · norm_num at h2
  exact ⟨r.num, (Rat.den_eq_one_iff r).1 hden⟩

/-! /solve run 3 step 18 (/thinkbigger): the RATIONAL minus-Fermat quartic has only c = 0.
a⁴ - 1 = c² over ℚ  ⟹  c = 0. (Clear denominators with a = num/den, then not_fermat_42_minus.) -/
theorem rat_quartic_minus (a c : ℚ) (h : a ^ 4 - 1 = c ^ 2) : c = 0 := by
  by_contra hc
  set A : ℤ := a.num
  set D : ℤ := (a.den : ℤ)
  have hD : (D : ℚ) ≠ 0 := by simp [D]
  have ha : a = (A : ℚ) / D := (Rat.num_div_den a).symm
  have hkey : ((A : ℚ) ^ 4 - (D : ℚ) ^ 4) = (c * (D : ℚ) ^ 2) ^ 2 := by
    rw [ha] at h; field_simp at h; linear_combination h
  obtain ⟨m, hm⟩ := rat_sq_int_is_int (c * (D : ℚ) ^ 2) (A ^ 4 - D ^ 4) (by rw [← hkey]; push_cast; ring)
  have hint : A ^ 4 - D ^ 4 = m ^ 2 := by
    have : ((A ^ 4 - D ^ 4 : ℤ) : ℚ) = ((m ^ 2 : ℤ) : ℚ) := by push_cast; rw [hm, ← hkey]
    exact_mod_cast this
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hm; push_cast at hm
    exact hc (by have := hm.symm; rcases mul_eq_zero.1 this with h1 | h1; exact h1; exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1) hD)
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0] at hint
    have : (0:ℤ) ≤ m ^ 2 := sq_nonneg m
    have : 0 < D ^ 4 := by positivity
    linarith
  have hD0 : D ≠ 0 := by exact_mod_cast hD
  exact not_fermat_42_minus hA0 hD0 hm0 hint


theorem doubling_squares (x y : ℚ) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 - x) :
    ((x ^ 2 + 1) / (2 * y)) ^ 4 - 1 =
      ((x ^ 2 - 2 * x - 1) * (x ^ 2 + 2 * x - 1) / (4 * y ^ 2)) ^ 2 := by
  have h2y : (2 * y) ≠ 0 := by positivity
  field_simp
  have : (2 * y) ^ 4 = 16 * (x ^ 3 - x) ^ 2 := by rw [mul_pow, show y ^ 4 = (y ^ 2) ^ 2 by ring, h]; ring
  nlinarith [this, h, sq_nonneg y]

/-! kbk round 1/5: no rational square equals 2, and every rational point of 32a has y = 0. -/
theorem rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have hs : Real.sqrt 2 = ((|r| : ℚ) : ℝ) := by
    rw [show (2:ℝ) = ((r ^ 2 : ℚ) : ℝ) by rw [h]; norm_num]
    push_cast
    rw [Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|r|, hs.symm⟩

theorem E32_rat_point_y_eq_zero (x y : ℚ) (h : y ^ 2 = x ^ 3 - x) : y = 0 := by
  by_contra hy
  have hc := rat_quartic_minus _ _ (doubling_squares x y hy h)
  have h4 : (4 * y ^ 2) ≠ 0 := by positivity
  rw [div_eq_zero_iff] at hc
  rcases hc with hc | hc
  · rcases mul_eq_zero.1 hc with h1 | h1
    · exact rat_sq_ne_two (x - 1) (by linear_combination h1)
    · exact rat_sq_ne_two (x + 1) (by linear_combination h1)
  · exact h4 hc

/-! /solve run 3 step 20 (/thinkbigger): RANK 0 of 32a in Mathlib's own Point group. -/
namespace E32R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem neg_eq_self (P : E.Point) : -P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · have hy : y = 0 := by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      exact E32_rat_point_y_eq_zero x y (by linear_combination he)
    subst hy
    rw [Point.neg_some]
    congr 1
    simp [E, WeierstrassCurve.Affine.negY]

theorem two_smul_eq_zero (P : E.Point) : (2 : ℤ) • P = 0 := by
  rw [two_zsmul]
  nth_rewrite 2 [← neg_eq_self P]
  exact add_neg_cancel P

attribute [local instance] EllipticCurveRank.mordell_weil

/-- **Rank 0 of 32a** in Mathlib's own Point group, the quantity in the arena's WeakBSD. -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  exact ⟨2, two_ne_zero, two_smul_eq_zero P⟩
end E32R


/-! /solve run 3 step 21 (/winner): the CLOSE for 32a, with only the analytic half left as hypotheses.
The rank half is DISCHARGED (rank_zero). WeakBSD for y² = x³ - x follows from any continuation L of
its L-series with L nonvanishing-order 0 at s = 1. -/
open WeierstrassCurve.Affine HasseWeil in
theorem E32_weakBSD_of_analytic (L : ℂ → ℂ) (hL : HasMeromorphicContinuation E32R.E L)
    (h1 : meromorphicOrderAt L 1 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  refine ⟨L, hL, ?_⟩
  rw [h1, E32R.rank_zero]; rfl


/- /solve#3 step 1 (/impossible) CLOSE SHOT: WeakBSD for y² = x³ - x from ONE named wall -
   the normalized completed L-function Λ_E32 · G agrees with E.LSeries on Re s > 3/2. -/
theorem E32_weakBSD_of_normalization {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * G s = E32R.E.LSeries s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  have hd : Differentiable ℂ (fun s => LambdaE32 s * G s) := LambdaE32_differentiable.mul hG
  refine E32_weakBSD_of_analytic (fun s => LambdaE32 s * G s) ⟨?_, hmatch⟩
    (normalized_order_one (hG.analyticAt 1) hG1)
  intro z
  exact (hd.analyticAt z).meromorphicAt


/- /solve#3 step 2 (/jspace J3): the Gamma normalization family G_c(s) = e^{c s}/Γ(s) - every scale c
   (c = log(2π) - log(scale)) is entire with G_c(1) ≠ 0, so the close needs ONLY the matching identity. -/
noncomputable def Gnorm (c : ℂ) (s : ℂ) : ℂ := Complex.exp (c * s) * (Complex.Gamma s)⁻¹

theorem Gnorm_differentiable (c : ℂ) : Differentiable ℂ (Gnorm c) := by
  unfold Gnorm
  exact ((differentiable_id.const_mul c).cexp).mul Complex.differentiable_one_div_Gamma

theorem Gnorm_one_ne_zero (c : ℂ) : Gnorm c 1 ≠ 0 := by
  unfold Gnorm
  rw [Complex.Gamma_one, inv_one, mul_one]
  exact Complex.exp_ne_zero _

theorem E32_weakBSD_of_matching (c : ℂ)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = E32R.E.LSeries s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_normalization (Gnorm_differentiable c) (Gnorm_one_ne_zero c) hmatch

/-! /solve#2 step 17 (/jspace): the Hecke coefficient c(n) = Σ_{a²+b²=n, a odd, b even, a+b ≡ 1 (4)} a of y² = x³ - x:
c(even) = 0 in general (matches the peer's a(2^k) = 0), c(1) = 1, multiplicativity and p≡3 prime-square checks. -/

def hc (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem hc_even {n : ℕ} (hn : Even n) : hc n = 0 := by
  unfold hc
  rw [Finset.sum_eq_zero]
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨-, hsq, ha, hb, -⟩ := hab
  exfalso
  have hao : Odd ab.1 := Int.odd_iff.mpr ha
  have hbe : Even ab.2 := Int.even_iff.mpr hb
  have hodd : Odd (ab.1 ^ 2 + ab.2 ^ 2) := (hao.pow).add_even (hbe.pow_of_ne_zero (by norm_num))
  rw [hsq] at hodd
  exact (Int.not_even_iff_odd.mpr hodd) (by exact_mod_cast hn)

theorem hc_one : hc 1 = 1 := by decide

set_option maxRecDepth 400000 in
theorem hc_checks : hc 9 = -3 ∧ hc 3 = 0 ∧ hc 5 = -2 ∧ hc 15 = hc 3 * hc 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/- /solve#3 step 3 (/jspace #2): hmatch SPLITS into exactly two walls -
   (A) arithmetic: the official coefficients equal the Hecke coefficients hc,
   (B) analytic: Λ_E32 · e^{cs}/Γ(s) = Σ hc(n) n^{-s} on Re s > 3/2. -/
theorem E32_weakBSD_of_two_walls (c : ℂ)
    (hA : ∀ n : ℕ, E32R.E.LFunction n = hc n)
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  apply E32_weakBSD_of_matching c
  intro s hs
  rw [hB s hs]
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  simp [hA n]


/- /solve#3 step 8 (/thinkbigger): the close stated on the PEER'S curve object ⟨0,0,0,-1,0⟩, so its wall-(A)
   assembly snaps straight in. -/
theorem E32R_LFunction_eq :
    E32R.E.LFunction = (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction := rfl

theorem E32_weakBSD_of_two_walls' (c : ℂ)
    (hA : ∀ n : ℕ, (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction n = hc n)
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_two_walls c (fun n => by rw [E32R_LFunction_eq]; exact hA n) hB


/-! /solve run 5 step 4 (/thinkbigger): THE BRIDGE, every prime at once. For v = (p) in ℤ, the
maximal ideal of adicCompletionIntegers ℚ v is (p). Composes s4k19 (generalised), s5j3, s5t2. -/
open IsDedekindDomain WithZero IsDiscreteValuationRing

theorem irreducible_of_val_exp_neg_one {O : Type*} [CommRing O] [IsDomain O]
    (w : O →* ℤᵐ⁰) (hle : ∀ x, w x ≤ 1) (hunit : ∀ x, IsUnit x ↔ w x = 1)
    {ϖ : O} (h : w ϖ = exp (-1 : ℤ)) : Irreducible ϖ := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := (hunit ϖ).1 hu
    rw [h] at this
    exact absurd (exp_injective (this.trans exp_zero.symm)) (by norm_num)
  · have hm : w a * w b = exp (-1 : ℤ) := by rw [← map_mul, ← hab, h]
    have ha0 : w a ≠ 0 := by intro h0; rw [h0, zero_mul] at hm; exact exp_ne_zero hm.symm
    have hb0 : w b ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact exp_ne_zero hm.symm
    rw [← exp_log ha0, ← exp_log hb0, ← exp_add] at hm
    have hs := exp_injective hm
    have la : log (w a) ≤ 0 := by
      have := hle a; rw [← exp_log ha0, ← exp_zero] at this; exact exp_le_exp.1 this
    have lb : log (w b) ≤ 0 := by
      have := hle b; rw [← exp_log hb0, ← exp_zero] at this; exact exp_le_exp.1 this
    rcases (show log (w a) = 0 ∨ log (w b) = 0 by omega) with h0 | h0
    · left; rw [hunit, ← exp_log ha0, h0, exp_zero]
    · right; rw [hunit, ← exp_log hb0, h0, exp_zero]

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem completion_val_gen {p : ℤ} (hp : p ≠ 0) (hv : v.asIdeal = Ideal.span {(p : NumberField.RingOfIntegers ℚ)}) :
    Valued.v (p : v.adicCompletion ℚ) = exp (-1 : ℤ) := by
  have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (p : NumberField.RingOfIntegers ℚ)
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hp) hv] at h
  simpa using h

theorem completion_maximalIdeal_eq {p : ℤ} (hp : p ≠ 0) (hv : v.asIdeal = Ideal.span {(p : NumberField.RingOfIntegers ℚ)}) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {(p : v.adicCompletionIntegers ℚ)} := by
  have hI := HeightOneSpectrum.adicCompletionIntegers.integers ℚ v
  let w : v.adicCompletionIntegers ℚ →* ℤᵐ⁰ :=
    { toFun := fun x => Valued.v (x : v.adicCompletion ℚ)
      map_one' := by simp
      map_mul' := by intro x y; simp }
  refine (irreducible_of_val_exp_neg_one w (fun x => hI.2 x)
    (fun x => hI.isUnit_iff_valuation_eq_one) ?_).maximalIdeal_eq
  show Valued.v ((p : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) = _
  simpa using completion_val_gen v hp hv

/-! /solve run 5 step 5 (/jspace): Mathlib's OWN DVR valuation at the 2-adic place: v(2) = exp(-1). -/
theorem dvr_val_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 2) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((2 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((2 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((2 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((2 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

/-! /solve run 5 step 6 (/thinkbigger): the UNIT half at every prime. An integer outside v has
DVR valuation 1 in the completion - 3 at (2), 64 at every odd p. -/
theorem dvr_val_unit {s : ℤ} (hs : (s : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
  have hI := HeightOneSpectrum.adicCompletionIntegers.integers ℚ v
  have hval : Valued.v ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (s : NumberField.RingOfIntegers ℚ)
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff.2 hs] at h
    simpa using h
  have hu : IsUnit ((s : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [hI.isUnit_iff_valuation_eq_one]
    convert hval using 2
    norm_cast
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((s : ℤ) : v.adicCompletionIntegers ℚ)
  rw [HeightOneSpectrum.intValuation_eq_one_iff.2 (by
    intro hm; exact (IsLocalRing.mem_maximalIdeal _).1 hm hu)] at h
  convert h using 2
  norm_cast


/-! /solve run 4 step 17 (/jspace): E32's invariants at 2 in valuation form. For y² = x³ - x,
Δ = 64 = 2⁶ and c₄ = 48 = 2⁴·3. Any valuation with v(2) = exp(-1), v(3) = 1 gives
v(Δ) = exp(-6), v(c₄) = exp(-4): exactly the hypotheses of s4j15 / s4t16. -/

open WithZero

def E32Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

theorem E32Q_Δ : E32Q.Δ = 64 := by
  simp [E32Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem E32Q_c₄ : E32Q.c₄ = 48 := by
  simp [E32Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

theorem vals_of_two {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (h2 : v 2 = exp (-1 : ℤ))
    (h3 : v 3 = 1) : v 64 = exp (-6 : ℤ) ∧ v 48 = exp (-4 : ℤ) := by
  constructor
  · rw [show (64 : K) = 2 ^ 6 by norm_num, map_pow, h2, ← WithZero.exp_nsmul]; norm_num
  · rw [show (48 : K) = 2 ^ 4 * 3 by norm_num, map_mul, map_pow, h2, h3, mul_one,
      ← WithZero.exp_nsmul]; norm_num

section red

/-! /solve run 4 step 15 (/jspace): wire the value-group core into Mathlib's reduction types.
If v(W.Δ) = exp(-6) (E32 at 2: Δ = 64 = 2⁶), NO model C•W has unit discriminant, so Mathlib's minimal
model never has good reduction there. -/

open WithZero IsDedekindDomain IsDiscreteValuationRing

theorem pow12_ne_exp6 (x : ℤᵐ⁰) : x ^ 12 ≠ exp (6 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (6 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem valuation_Δ_variableChange_ne_one (W : WeierstrassCurve K)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (C : WeierstrassCurve.VariableChange K) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ ≠ 1 := by
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hW]
  intro h
  apply pow12_ne_exp6 (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ))
  have h6 : exp (-6 : ℤ) * exp (6 : ℤ) = (1 : ℤᵐ⁰) := by
    rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 12 *
        (exp (-6 : ℤ) * exp (6 : ℤ)) := by rw [h6, mul_one]
    _ = exp (6 : ℤ) := by rw [← mul_assoc, h, one_mul]

theorem not_hasGoodReduction_minimal (W : WeierstrassCurve K)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ)) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  exact valuation_Δ_variableChange_ne_one R W hW _ h.goodReduction

/-! /solve run 4 step 16 (/thinkbigger): NOT MULTIPLICATIVE. With v(Δ)=exp(-6), v(c₄)=exp(-4):
a unit c₄' = u⁻⁴c₄ forces v(u⁻¹)⁴ = exp 4, so v(Δ') = v(u⁻¹)¹²·exp(-6) = exp 6, never < 1. -/
theorem not_mult_of_vals (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-4 : ℤ))
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) :
    ¬ HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ < 1 := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hΔ]
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ)
  have hx4 : x ^ 4 = exp (4 : ℤ) := by
    have e : exp (-4 : ℤ) * exp (4 : ℤ) = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
    calc x ^ 4 = x ^ 4 * (exp (-4 : ℤ) * exp (4 : ℤ)) := by rw [e, mul_one]
      _ = (x ^ 4 * exp (-4 : ℤ)) * exp (4 : ℤ) := by rw [mul_assoc]
      _ = exp (4 : ℤ) := by rw [hc', one_mul]
  have hx12 : x ^ 12 = exp (12 : ℤ) := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, hx4, ← WithZero.exp_nsmul]; norm_num
  rw [hx12, ← WithZero.exp_add]
  norm_num
  rw [← WithZero.exp_zero]
  exact WithZero.exp_le_exp.2 (by norm_num)

theorem not_hasMultiplicativeReduction_minimal (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-4 : ℤ)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := by
  intro h
  exact not_mult_of_vals R W hΔ hc _ h.multiplicativeReduction h.badReduction
end red

/-! /solve run 5 step 7 kbk round 1: E32 at the 2-adic place, in Mathlib's own reduction types. -/
theorem E32_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have hv2 := vals_of_two _ (dvr_val_two v hv) h3
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E32Q_Δ, E32Q_c₄, map_ofNat]
  exact hv2

theorem E32_not_good_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((E32Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) :=
  not_hasGoodReduction_minimal _ _ (E32_vals_at_two v hv).1

theorem E32_not_mult_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((E32Q.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) :=
  not_hasMultiplicativeReduction_minimal _ _ (E32_vals_at_two v hv).1 (E32_vals_at_two v hv).2

section addv

/-! /solve run 4 step 12 (/thinkbigger): the BAD-PRIME branch. Mathlib's localPolynomial is 1 at
additive reduction (neither good nor multiplicative), so the local Euler factor is zero on q^k, k ≥ 1:
a(2^k) = 0 for E32 at 2, the recursion with c = 0. -/

open PowerSeries (invOfUnit constantCoeff)

theorem WeierstrassCurve.localPolynomial_of_additive (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hm : ¬ (W.minimal R).HasMultiplicativeReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R) :
    W.localPolynomial R = 1 := by
  unfold WeierstrassCurve.localPolynomial
  simp [hg, hm, hs]

theorem WeierstrassCurve.localEulerFactor_ppow_of_additive (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hm : ¬ (W.minimal R).HasMultiplicativeReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (k : ℕ) (hk : 1 ≤ k) :
    W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ k) = 0 := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_pow hq,
    WeierstrassCurve.localPolynomial_of_additive R W hg hm hs]
  have : invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1 = 1 := by
    rw [Polynomial.coe_one]
    have h := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    simpa using h
  rw [this, PowerSeries.coeff_one, if_neg (by omega)]
end addv

/-! /solve run 5 step 8 (/thinkbigger): E32's LOCAL EULER FACTOR at the 2-adic place vanishes on q^k. -/
theorem E32_localEulerFactor_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hq : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) (k : ℕ) (hk : 1 ≤ k) :
    (E32Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  WeierstrassCurve.localEulerFactor_ppow_of_additive _ _ (E32_not_good_at_two v hv)
    (E32_not_mult_at_two v hv) (fun h => E32_not_mult_at_two v hv h.toHasMultiplicativeReduction)
    hq k hk

theorem card_residueField_adicCompletionIntegers_rat :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv]
  haveI : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-! /solve run 5 step 10 (/thinkbigger): no hypotheses left - E32's local factor at the 2-adic place,
unconditionally, on 𝓞 ℚ. -/
theorem E32_localEulerFactor_two' (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (k : ℕ) (hk : 1 ≤ k) :
    (E32Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  E32_localEulerFactor_two v hv (by
    rw [card_residueField_adicCompletionIntegers_rat]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

section api

/-! # First API for `WeierstrassCurve.LFunction` (Mathlib: AlgebraicGeometry/EllipticCurve/LFunction.lean)
Local Euler factor lemmas: good-reduction polynomial, first coefficient = q + 1 - #W~(k), value 1 at n = 1,
vanishing off powers of q. Consolidated from /solve weakBSD shots k7r1, js9, tb10, imp11. -/

open Polynomial Classical
open PowerSeries (invOfUnit constantCoeff)

namespace WeierstrassCurve

theorem localPolynomial_of_good (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R =
      1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1
              - Nat.card ((W.minimal R).reduction R).toAffine.Point) * X
        + C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  unfold localPolynomial
  simp only [h, if_true]


theorem coeff_one_inv_quad (a q : ℤ) :
    PowerSeries.coeff 1 (invOfUnit ((1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2) 1) = a := by
  set f : PowerSeries ℤ := (1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2 with hf
  have hc : constantCoeff f = ((1 : ℤˣ) : ℤ) := by simp [hf]
  have h := PowerSeries.mul_invOfUnit f 1 hc
  set g := invOfUnit f 1
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_singleton, Finset.sum_map] at h0 h1
  simp [hf, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow] at h0 h1
  rw [h0, PowerSeries.coeff_mul_X_pow'] at h1
  simp at h1
  linarith

theorem coeff_one_inv_quad_poly (a q : ℤ) :
    PowerSeries.coeff 1 (invOfUnit (((1 : ℤ[X]) - Polynomial.C a * Polynomial.X
      + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) = a := by
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  exact coeff_one_inv_quad a q

theorem localEulerFactor_apply_card_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasGoodReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R)) =
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1
        - Nat.card ((W.minimal R).reduction R).toAffine.Point := by
  unfold localEulerFactor localPowerSeries
  have key := ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq
    (invOfUnit (↑(W.localPolynomial R) : PowerSeries ℤ) 1) 1
  rw [pow_one] at key
  rw [key]
  unfold localPolynomial
  simp only [h, if_true]
  exact coeff_one_inv_quad_poly _ _


theorem localEulerFactor_apply_one (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : W.localEulerFactor R 1 = 1 := by
  unfold localEulerFactor localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_one]
  simp


theorem localEulerFactor_apply_of_not_pow (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (n : ℕ)
    (hn : ¬ ∃ k, Nat.card (IsLocalRing.ResidueField R) ^ k = n) :
    W.localEulerFactor R n = 0 := by
  unfold localEulerFactor
  rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]
  rfl

end WeierstrassCurve

-- ===== from k14.lean =====

/-! /solve step 13, kbk rapid round 1: global half, finite core.
For arithmetic functions with value 1 at n = 1, the p-th coefficient of a finite product is the
sum of the p-th coefficients (p prime). Feeds the Euler product at p. -/

open ArithmeticFunction

theorem mul_apply_prime_of_one {f g : ArithmeticFunction ℤ} (hf : f 1 = 1) (hg : g 1 = 1)
    {p : ℕ} (hp : p.Prime) : (f * g) p = f p + g p := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.Prime.divisors hp,
    Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos, hf, hg]
  ring

theorem prod_apply_one_of_one {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (h1 : ∀ i, f i 1 = 1) : (∏ i ∈ s, f i) 1 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, mul_apply, Nat.divisorsAntidiagonal_one]; simp [h1, ih]

theorem prod_apply_prime_of_one {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) :
    (∏ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_apply_prime_of_one (h1 a) (prod_apply_one_of_one s f h1) hp,
      ih, Finset.sum_insert ha]

/-- Global step (abstract): if the Euler product is well-behaved and every factor but `i0` vanishes at
the prime `p`, the Euler product's `p`-th coefficient is the `i0` factor's. -/
theorem eulerProduct_apply_prime_single {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) (i0 : ι) (h0 : ∀ i, i ≠ i0 → f i p = 0) :
    eulerProduct f p = f i0 p := by
  classical
  obtain ⟨s, hs, hsub⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf p).and
    (Filter.eventually_ge_atTop ({i0} : Finset ι))).exists
  rw [← hs, prod_apply_prime_of_one s f h1 hp,
    Finset.sum_eq_single i0 (fun i _ hi => h0 i hi) (fun h => absurd (hsub (Finset.mem_singleton_self i0)) h)]

-- ===== from tb16.lean =====

/-! /solve step 16 (/thinkbigger) shot: the cofinite hypothesis of `tendsTo_eulerProduct_of_tendsTo`
follows from residue sizes going to infinity: if for every n only finitely many factors have q_i <= n,
and every q_i > 1, the family of local factors is cofinitely trivial at every n. -/

namespace WeierstrassCurve
theorem localEulerFactor_apply_of_lt (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (n : ℕ)
    (hn : n < Nat.card (IsLocalRing.ResidueField R)) :
    W.localEulerFactor R n = (1 : ArithmeticFunction ℤ) n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp
    · unfold localEulerFactor localPowerSeries
      rw [ArithmeticFunction.ofPowerSeries_apply_one]; simp
  · have hnp : ¬ ∃ k, Nat.card (IsLocalRing.ResidueField R) ^ k = n := by
      rintro ⟨k, rfl⟩
      rcases k with _ | k
      · simp at h
      · exact absurd hn (not_lt.mpr (Nat.le_self_pow (Nat.succ_ne_zero k) _))
    unfold localEulerFactor
    rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hnp]
    simp [ArithmeticFunction.one_apply, show n ≠ 1 by omega]


theorem cofinite_trivial_of_card_tendsto {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, IsDiscreteValuationRing (R i)] (K : ι → Type*) [∀ i, Field (K i)]
    [∀ i, Algebra (R i) (K i)] [∀ i, IsFractionRing (R i) (K i)] (W : ∀ i, WeierstrassCurve (K i))
    (hq : ∀ i, 1 < Nat.card (IsLocalRing.ResidueField (R i)))
    (hfin : ∀ n : ℕ, {i | Nat.card (IsLocalRing.ResidueField (R i)) ≤ n}.Finite) (n : ℕ) :
    ∀ᶠ i in Filter.cofinite, (W i).localEulerFactor (R i) n = (1 : ArithmeticFunction ℤ) n := by
  refine (hfin n).subset ?_ |> fun h => Filter.eventually_cofinite.mpr h
  intro i hi
  simp only [Set.mem_setOf_eq] at hi ⊢
  by_contra hlt
  exact hi (localEulerFactor_apply_of_lt (R i) (W i) (hq i) n (not_le.mp hlt))

end WeierstrassCurve

-- ===== from tb18.lean =====

/-! /solve step 18 (/thinkbigger) shot at the last wall, over ℚ: the residue field of the completed
integers at v has exactly p = primesEquiv v elements. Route: Mathlib's padicIntEquiv (v-adic integers
≃ ℤ_[p]) carries the residue field; ℤ_[p] has residue field ZMod p. -/

end api

section lift

/-! /solve run 4 step 8 (/thinkbigger): the GLOBAL lift at prime powers. If g is trivial on the
powers of p (g 1 = 1, g(p^j) = 0 for j ≥ 1), then (f * g)(p^k) = f(p^k). Iterated over the Euler
product, only the factor at p survives on powers of p. -/

open ArithmeticFunction

theorem mul_apply_ppow_of_trivial {f g : ArithmeticFunction ℤ} {p : ℕ} (hp : p.Prime)
    (hg1 : g 1 = 1) (hg : ∀ j, 1 ≤ j → g (p ^ j) = 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply, Finset.sum_eq_single (p ^ k, 1)]
  · simp [hg1]
  · rintro ⟨a, b⟩ hab hne
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have hb : b ∣ p ^ k := ⟨a, by rw [← hab.1]; ring⟩
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hb
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exfalso; apply hne; simp at hab; simp [hab.1]
    · simp [hg j hj]
  · intro h; exfalso; apply h
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by ring, pow_ne_zero _ hp.ne_zero⟩

/-! /solve run 4 step 10 (/thinkbigger): the PRODUCT lift. A finite product of functions trivial on
p-powers is trivial on p-powers; so on p^k a finite Euler product equals its p-factor. -/

theorem prod_trivial_ppow {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ) {p : ℕ}
    (hp : p.Prime) (h1 : ∀ i ∈ s, f i 1 = 1) (ht : ∀ i ∈ s, ∀ j, 1 ≤ j → f i (p ^ j) = 0) :
    (∏ i ∈ s, f i) 1 = 1 ∧ ∀ j, 1 ≤ j → (∏ i ∈ s, f i) (p ^ j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j hj => by
      simp [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt).ne']⟩
  | insert a s ha ih =>
    obtain ⟨ih1, iht⟩ := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    refine ⟨?_, fun j hj => ?_⟩
    · have := mul_apply_ppow_of_trivial (f := f a) hp ih1 iht 0
      simpa using this.trans (by simpa using h1 a (Finset.mem_insert_self a s))
    · rw [mul_apply_ppow_of_trivial hp ih1 iht j]
      exact ht a (Finset.mem_insert_self a s) j hj

theorem prod_apply_ppow_single {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) {i0 : ι} (hi0 : i0 ∈ s)
    (h1 : ∀ i, f i 1 = 1) (ht : ∀ i, i ≠ i0 → ∀ j, 1 ≤ j → f i (p ^ j) = 0) (k : ℕ) :
    (∏ i ∈ s, f i) (p ^ k) = f i0 (p ^ k) := by
  rw [← Finset.mul_prod_erase s f hi0]
  obtain ⟨t1, tt⟩ := prod_trivial_ppow (s.erase i0) f hp (fun i _ => h1 i)
    (fun i hi => ht i (Finset.ne_of_mem_erase hi))
  exact mul_apply_ppow_of_trivial hp t1 tt k

/-! /solve run 4 step 11 (/impossible): the GLOBAL Euler-product lift at prime powers. -/
theorem eulerProduct_apply_ppow_single {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) (i0 : ι)
    (ht : ∀ i, i ≠ i0 → ∀ j, 1 ≤ j → f i (p ^ j) = 0) (k : ℕ) :
    eulerProduct f (p ^ k) = f i0 (p ^ k) := by
  classical
  obtain ⟨s, hs, hsub⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf (p ^ k)).and
    (Filter.eventually_ge_atTop ({i0} : Finset ι))).exists
  rw [← hs]
  exact prod_apply_ppow_single s f hp (hsub (Finset.mem_singleton_self i0)) h1 ht k

end lift

/-! /solve run 5 step 11 (/impossible): THE GLOBAL BAD-PRIME COEFFICIENT. a(2^k) = 0 for E32, k ≥ 1,
in Mathlib's own WeierstrassCurve.LFunction. -/
theorem E32_LFunction_two_pow (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    E32Q.LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := E32_localEulerFactor_two' v hv k hk
    rwa [hcard v, hp2] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E32Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))


-- ===== tb10s2 =====

/-! /solve run 2, step 1 (/impossible) shot at the next wall: Mathlib's `minimal` is a `choose`, so to
use the a_p bridge on an explicit curve we must know when a given equation is ALREADY minimal.
Rung: an integral equation whose discriminant has valuation 1 is minimal (and so has good reduction). -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem isMinimal_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) : IsMinimal R W := by
  refine ⟨⟨by simpa using hW, fun j _ _ => ?_⟩⟩
  have h1 : valuation_Δ_aux R ((1 : VariableChange K) • W) = ⟨1, le_rfl⟩ := by
    rw [one_smul]; ext; rw [valuation_Δ_aux_eq_of_isIntegral, hΔ]
  show valuation_Δ_aux R (j • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W)
  rw [h1]
  exact (valuation_Δ_aux R (j • W)).2

theorem hasGoodReduction_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    @HasGoodReduction R _ _ _ K _ _ _ W := by
  haveI := isMinimal_of_valuation_Δ_eq_one R W hΔ
  exact ⟨hΔ⟩


/-- Mathlib's chosen minimal model of a curve whose given equation already has unit discriminant
also has unit discriminant: the `choose` cannot pick a worse model. -/
theorem valuation_Δ_minimal_eq_one (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ = 1 := by
  obtain ⟨C, hC⟩ := W.exists_isMinimal R
  have hmin : IsMinimal R (W.minimal R) := inferInstance
  have hint : IsIntegral R (W.minimal R) := inferInstance
  have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ ≤ 1 := by
    have := (valuation_Δ_aux R (W.minimal R)).2
    rwa [valuation_Δ_aux_eq_of_isIntegral] at this
  -- W itself is integral, reachable from W.minimal by the inverse change of variables
  set D := (W.exists_isMinimal R).choose with hD
  have hWm : W.minimal R = D • W := rfl
  have hback : D⁻¹ • W.minimal R = W := by rw [hWm, smul_smul, inv_mul_cancel, one_smul]
  have hge := hmin.val_Δ_maximal.2 (j := D⁻¹) (by show IsIntegral R (D⁻¹ • W.minimal R); rw [hback]; exact hW)
  have h1 : valuation_Δ_aux R ((D⁻¹) • W.minimal R) = ⟨1, le_rfl⟩ := by
    rw [hback]; ext; rw [valuation_Δ_aux_eq_of_isIntegral, hΔ]
  have h2 : valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) =
      ⟨IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ, hle⟩ := by
    rw [one_smul]; ext; rw [valuation_Δ_aux_eq_of_isIntegral]
  have key : valuation_Δ_aux R ((D⁻¹) • W.minimal R) ≤
      valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) := by
    by_contra hcon
    push_neg at hcon
    have := hge hcon.le
    exact absurd (lt_of_lt_of_le hcon this) (lt_irrefl _)
  rw [h1, h2] at key
  exact le_antisymm hle (by simpa using key)

end WeierstrassCurve

-- ===== s2r5 =====

/-! /solve run 2 step 5 (/jspace) shot at the last link. If W and C • W both have discriminant valuation 1,
the scaling u of C has valuation 1: u is a unit of R, so C reduces mod the maximal ideal and the
point-count invariance (s2r4) applies to the reductions. Driven by Mathlib's `variableChange_Δ`. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem valuation_u_eq_one_of_both_unit_disc (W : WeierstrassCurve K) (C : VariableChange K)
    (hW : valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : valuation K (maximalIdeal R) (C • W).Δ = 1) :
    valuation K (maximalIdeal R) (C.u : K) = 1 := by
  rw [variableChange_Δ, map_mul, hW, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hCW
  have h12 : (valuation K (maximalIdeal R) (C.u : K)) ^ 12 = 1 := by
    have := congrArg (·⁻¹) hCW
    simpa [inv_pow] using this
  set v := valuation K (maximalIdeal R) (C.u : K)
  rcases lt_trichotomy v 1 with h | h | h
  · exact absurd h12 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
  · exact h
  · exact absurd h12 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
end WeierstrassCurve

-- ===== tb8s2 =====

/-! /solve run 2, step 7 kbk rapid round 1: general integrality of the shift s between two integral models.
If W and C • W are both integral, v(u) = 1 and 2 is a unit (p odd), then v(s) ≤ 1.
Silverman VII.1.3(d), first coordinate, from Mathlib's `variableChange_a₁`. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

local notation "v" => valuation K (maximalIdeal R)

theorem valuation_a₁_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₁ ≤ 1 := by
  rw [← integralModel_a₁_eq R W]
  exact valuation_le_one _ _

theorem valuation_s_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.s ≤ 1 := by
  have key : (2 : K) * C.s = (C.u : K) * (C • W).a₁ - W.a₁ := by
    rw [variableChange_a₁]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₁ + 2 * C.s) * this
  have hle : v ((2 : K) * C.s) ≤ 1 := by
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (valuation_a₁_le_one R W))
    rw [map_mul, hu, one_mul]
    exact valuation_a₁_le_one R (C • W)
  rwa [map_mul, h2, one_mul] at hle


theorem valuation_a₂_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₂ ≤ 1 := by
  rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _

theorem valuation_a₃_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₃ ≤ 1 := by
  rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _

theorem valuation_r_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) : v C.r ≤ 1 := by
  have hs := valuation_s_le_one R W C hu h2
  have key : (3 : K) * C.r = (C.u : K) ^ 2 * (C • W).a₂ - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
    rw [variableChange_a₂]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K)) * this
  have hle : v ((3 : K) * C.r) ≤ 1 := by
    rw [key]
    have hA : v ((C.u : K) ^ 2 * (C • W).a₂) ≤ 1 := by
      rw [map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₂_le_one R (C • W)
    have hB : v (W.a₂) ≤ 1 := valuation_a₂_le_one R W
    have hC : v (C.s * W.a₁) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hs (valuation_a₁_le_one R W)
    have hD : v (C.s ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le' hs
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le hA hB)) hC)) hD)
  rwa [map_mul, h3, one_mul] at hle

theorem valuation_t_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) : v C.t ≤ 1 := by
  have hr := valuation_r_le_one R W C hu h2 h3
  have key : (2 : K) * C.t = (C.u : K) ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ := by
    rw [variableChange_a₃]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₃ + C.r * W.a₁ + 2 * C.t) *
      (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K) + ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 2) * this
  have hle : v ((2 : K) * C.t) ≤ 1 := by
    rw [key]
    have hA : v ((C.u : K) ^ 3 * (C • W).a₃) ≤ 1 := by
      rw [map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₃_le_one R (C • W)
    have hC : v (C.r * W.a₁) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hr (valuation_a₁_le_one R W)
    exact (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le hA (valuation_a₃_le_one R W))) hC)
  rwa [map_mul, h2, one_mul] at hle

end WeierstrassCurve

-- ===== js9s2 =====

/-! /solve run 2 step 9 (/jspace) shot. Anomaly: `integralModel` is a `choose`, but the lift of an integral
curve is UNIQUE because R → K is injective (fraction field). So the choice can never matter, and Mathlib's
`map_variableChange` carries an integral change of variables straight through reduction. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Any integral lift equals the chosen `integralModel`. -/
theorem integralModel_eq_of_baseChange (W : WeierstrassCurve K) [IsIntegral R W]
    (W' : WeierstrassCurve R) (h : W'⁄K = W) : integralModel R W = W' := by
  have hinj := IsFractionRing.injective R K
  have e := (baseChange_integralModel_eq R W).trans h.symm
  ext <;> apply hinj
  · exact congrArg WeierstrassCurve.a₁ e
  · exact congrArg WeierstrassCurve.a₂ e
  · exact congrArg WeierstrassCurve.a₃ e
  · exact congrArg WeierstrassCurve.a₄ e
  · exact congrArg WeierstrassCurve.a₆ e

/-- An integral change of variables commutes with taking integral models. -/
theorem integralModel_variableChange (W' : WeierstrassCurve R) (C' : VariableChange R)
    [IsIntegral R ((C'.map (algebraMap R K)) • (W'⁄K))] :
    integralModel R ((C'.map (algebraMap R K)) • (W'⁄K)) = C' • W' := by
  apply integralModel_eq_of_baseChange
  exact (map_variableChange W' C' (algebraMap R K)).symm

end WeierstrassCurve

-- ===== s2r2 =====

/-! /solve run 2 step 2 (/thinkbigger) shot: the counting bridge. On an elliptic curve over a finite
field, #Point = #(affine solutions of the equation) + 1 - so `decide` point counts (jspace5) are
exactly the `Nat.card ... Point` that the a_p bridge speaks about. -/

open WeierstrassCurve.Affine

theorem WeierstrassCurve.Affine.card_point_eq_card_equation_add_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  rw [Nat.card_congr W.nonsingularPointEquiv]
  have : {xy : F × F // W.Nonsingular xy.1 xy.2} ≃ {xy : F × F // W.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => (W.equation_iff_nonsingular).symm)
  change Nat.card (Option {xy : F × F // W.Nonsingular xy.1 xy.2}) = _
  classical
  rw [Nat.card_congr this.optionCongr, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

-- ===== s2r4 =====

/-! /solve run 2 step 3 (/jspace) shot. Anomaly: Mathlib's `minimal` is a `choose`, and Mathlib has NO map of
affine points under a change of variables (grep of VariableChange.lean: no `Point`). Build it at the
equation level over a field: (x, y) ↦ (u²x + r, u³y + s u² x + t) sends solutions of C • W to solutions
of W, and back. -/

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

theorem equation_variableChange_iff (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r)
        (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.equation_iff, variableChange_def, Units.val_inv_eq_inv_val]
  constructor <;> intro h
  · field_simp at h
    linear_combination h
  · field_simp
    linear_combination h

/-- The affine change of coordinates behind a change of variables, as a bijection of the plane. -/
noncomputable def VariableChange.planeEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun xy := (C.u ^ 2 * xy.1 + C.r, C.u ^ 3 * xy.2 + C.s * C.u ^ 2 * xy.1 + C.t)
  invFun XY := ((XY.1 - C.r) / C.u ^ 2,
    (XY.2 - C.s * C.u ^ 2 * ((XY.1 - C.r) / C.u ^ 2) - C.t) / C.u ^ 3)
  left_inv xy := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp <;> field_simp <;> ring
  right_inv XY := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp <;> field_simp <;> ring

theorem card_solutions_variableChange :
    Nat.card {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
  Nat.card_congr (Equiv.subtypeEquiv C.planeEquiv
    (fun xy => equation_variableChange_iff W C xy.1 xy.2))

end WeierstrassCurve

section tb14

/-! /solve run 2 step 14 (/thinkbigger) shot: the lifting lemma that packages C as a VariableChange over R.
An element of K with valuation ≤ 1 lifts to R; with valuation exactly 1 it lifts to a unit of R. -/

open IsDedekindDomain IsDiscreteValuationRing

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_lift_of_valuation_le_one (x : K)
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  exact exists_lift_of_le_one hx

theorem exists_unit_lift_of_valuation_eq_one (x : K)
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x = 1) :
    ∃ u : Rˣ, algebraMap R K u = x := by
  obtain ⟨r, hr⟩ := exists_lift_of_valuation_le_one R x hx.le
  have hval : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K r) = 1 := by rw [hr, hx]
  have hunit : IsUnit r := by
    by_contra hnu
    have hmem : r ∈ (maximalIdeal R).asIdeal := by
      simpa [maximalIdeal] using (IsLocalRing.mem_maximalIdeal r).2 hnu
    have := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) (maximalIdeal R) r).2 hmem
    rw [hval] at this
    exact lt_irrefl _ this
  exact ⟨hunit.unit, by simpa using hr⟩
end tb14

/-! ## The join, step 1: Mathlib's choose'd change of variables to the minimal model is the image of an
INTEGRAL change of variables C' over R (u unit, r s t integral), at residue characteristic >= 5. -/

section JoinLift
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_integral_variableChange (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r (valuation_r_le_one R W C hu h2 h3)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one R W C hu h2 h3)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

end JoinLift

/-! ## The join, step 2: reduction commutes with an integral change of variables. -/

section JoinReduce
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem reduction_variableChange_eq (W' : WeierstrassCurve R) (C' : VariableChange R)
    [IsMinimal R ((C'.map (algebraMap R K)) • (W'⁄K))] :
    ((C'.map (algebraMap R K)) • (W'⁄K)).reduction R =
      (C'.map (IsLocalRing.residue R)) • (W'.map (IsLocalRing.residue R)) := by
  unfold reduction
  rw [integralModel_variableChange]
  exact (map_variableChange W' C' (IsLocalRing.residue R)).symm

end JoinReduce

/-! /solve run 2 step 20 (/thinkbigger): the composition. Any minimal model C•(W'/K) of an integral
curve with unit discriminant reduces to a curve with the SAME number of affine points as W' mod p. -/
section JoinCount
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem card_reduction_minimal_eq (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        ((C • (W'⁄K)).reduction R).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W'.map (IsLocalRing.residue R)).toAffine.Equation xy.1 xy.2} := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange R (W'⁄K) C hW hCW h2 h3
  rw [reduction_variableChange_eq R W' C']
  exact card_solutions_variableChange _ _

/-! /winner push: the same equality at the level of the Point type the a_p bridge reads. -/
theorem card_point_reduction_minimal_eq (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    card_reduction_minimal_eq R W' C hW hCW h2 h3]

/-! The chosen model: Mathlib's own `(W'⁄K).minimal R`, the object inside `E.LFunction`. -/
theorem card_point_minimal_reduction (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_minimal_eq R W' (exists_isMinimal R (W'⁄K)).choose hW
    (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2 h3
end JoinCount

/-! /solve run 5 step 12 (/thinkbigger): GOOD REDUCTION AT EVERY ODD PLACE, one theorem. -/
instance E32_isIntegral :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (E32Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -1, 0⟩, by
    ext <;> simp [E32Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩

theorem E32_good_at_odd (hv : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((E32Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have h64 : ((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    apply hv
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
    exact v.isPrime.mem_of_pow_mem 6 this
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E32Q_Δ, map_ofNat]
    have := dvr_val_unit v h64
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

section rec

/-! /solve run 4 step 7 kbk round 1: the LOCAL recursion. The power series inverse of
1 - aT + qT² has coefficients c with c(k+2) = a c(k+1) - q c(k). Pushed through ofPowerSeries this is
the prime-power recursion of E.LFunction at a good prime. -/

open PowerSeries (invOfUnit constantCoeff)

theorem coeff_inv_quad_rec (a q : ℤ) (k : ℕ) :
    let g := invOfUnit ((1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2) 1
    PowerSeries.coeff (k + 2) g = a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro g
  set f : PowerSeries ℤ := (1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2 with hf
  have hc : constantCoeff f = ((1 : ℤˣ) : ℤ) := by simp [hf]
  have h := PowerSeries.mul_invOfUnit f 1 hc
  have hexp : f * g = g - PowerSeries.C a * (PowerSeries.X * g)
      + PowerSeries.C q * (PowerSeries.X ^ 2 * g) := by rw [hf]; ring
  have hk := congrArg (PowerSeries.coeff (k + 2)) h
  rw [hexp] at hk
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one] at hk
  rw [show k + 2 = (k + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul'] at hk
  simp at hk
  linarith
end rec

/-! /solve run 5 step 13 kbk round 1: the GOOD-PLACE local recursion, any curve, any DVR. -/
theorem WeierstrassCurve.localEulerFactor_rec_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasGoodReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (k : ℕ) :
    let q := Nat.card (IsLocalRing.ResidueField R)
    let a : ℤ := (q : ℤ) + 1 - Nat.card ((W.minimal R).reduction R).toAffine.Point
    W.localEulerFactor R (q ^ (k + 2)) =
      a * W.localEulerFactor R (q ^ (k + 1)) - (q : ℤ) * W.localEulerFactor R (q ^ k) := by
  intro q a
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq]
  rw [WeierstrassCurve.localPolynomial_of_good R W h]
  have key := coeff_inv_quad_rec a (q : ℤ) k
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  exact key

/-! /solve run 5 step 14 (/thinkbigger): EVERY curve over ℚ, EVERY place: the global coefficient at
p^n IS the local Euler factor at that place. -/
theorem WeierstrassCurve.LFunction_ppow_eq_local (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℕ) :
    E.LFunction ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ n) =
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
        (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ n) := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hp := (Rat.HeightOneSpectrum.primesEquiv v).2
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht n, hcard v]
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ m
    intro m'
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m'}.Finite :=
      ((Set.finite_Iic m').preimage (Subtype.val_injective.injOn))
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
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣
        (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h2))

/-- THE GLOBAL HECKE RECURSION at every good prime, every elliptic curve over ℚ. -/
theorem WeierstrassCurve.LFunction_rec_of_good (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)) (k : ℕ) :
    let p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) := by
  intro p
  have h1 := WeierstrassCurve.LFunction_ppow_eq_local E v 1
  rw [pow_one] at h1
  rw [WeierstrassCurve.LFunction_ppow_eq_local, WeierstrassCurve.LFunction_ppow_eq_local,
    WeierstrassCurve.LFunction_ppow_eq_local, h1, pow_one]
  have hq : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by
    rw [card_residueField_adicCompletionIntegers_rat]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  have hp : (p : ℤ) = (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) := by
    rw [card_residueField_adicCompletionIntegers_rat]
  rw [hp, WeierstrassCurve.localEulerFactor_apply_card_of_good _ _ hgood hq]
  exact WeierstrassCurve.localEulerFactor_rec_of_good _ _ hgood hq k

section place
/-! /solve run 5 step 15 (/jspace): PRIME -> PLACE. For a place v of NumberField.RingOfIntegers ℚ with primesEquiv v = p:
v.asIdeal = (p), and an integer n is in v iff p ∣ n. Removes every ideal hypothesis from the E32 chain. -/
open IsDedekindDomain

theorem place_asIdeal_eq (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    v.asIdeal = Ideal.span {(((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)} := by
  set e := Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)
  have h := Rat.HeightOneSpectrum.span_natGenerator v
  have h2 : v.asIdeal = (v.asIdeal.map e).map e.symm := by
    first
      | (rw [Ideal.map_symm]; exact (Ideal.comap_map_of_bijective _ e.bijective).symm)
      | (ext x; simp [Ideal.mem_map_of_equiv])
      | (ext x; constructor
         · intro hx; exact Ideal.mem_map_of_mem _ (by simpa using Ideal.mem_map_of_mem (e : NumberField.RingOfIntegers ℚ →+* ℤ) hx)
         · intro hx; simpa using hx)
  rw [h2, ← h, Ideal.map_span, Set.image_singleton]
  congr 2
  rw [RingEquiv.symm_apply_eq]
  simp
  rfl

theorem int_mem_place_iff (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℤ) :
    (n : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal ↔ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ n := by
  rw [place_asIdeal_eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have := congrArg Rat.ringOfIntegersEquiv hc
    simp only [map_mul, map_intCast] at this
    exact ⟨_, this⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by push_cast; ring⟩
end place

/-! /solve run 5 step 16 (/thinkbigger): E32's side of wall (A), EVERY PRIME. -/
theorem E32_LFunction_ppow_zero (k : ℕ) (hk : 1 ≤ k) : E32Q.LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact E32_LFunction_two_pow v hv hp2 k hk

theorem E32_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    E32Q.LFunction (p ^ (k + 2)) =
      E32Q.LFunction p * E32Q.LFunction (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * E32Q.LFunction (p ^ k) := by
  by_cases h2 : p = 2
  · subst h2
    have a := E32_LFunction_ppow_zero (k + 2) (by omega)
    have b := E32_LFunction_ppow_zero (k + 1) (by omega)
    rw [a, b]; simp
  · rw [if_neg h2]
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      rw [int_mem_place_iff, hpv]
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast hd)
      exact h2 this
    have := WeierstrassCurve.LFunction_rec_of_good E32Q v (E32_good_at_odd v hodd) k
    simpa only [hpv] using this

section mult
open ArithmeticFunction
theorem isMultiplicative_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ i, (f i).IsMultiplicative) : (∏ i ∈ s, f i).IsMultiplicative := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiplicative_one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (hf a).mul ih

theorem isMultiplicative_eulerProduct {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (hm : ∀ i, (f i).IsMultiplicative) : (eulerProduct f).IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · obtain ⟨s, hs⟩ := (tendsTo_eulerProduct_of_tendsTo f hf 1).exists
    rw [← hs]; exact (isMultiplicative_finset_prod s f hm).map_one
  · obtain ⟨s, h1, h2, h3⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf (m * n)).and
      ((tendsTo_eulerProduct_of_tendsTo f hf m).and (tendsTo_eulerProduct_of_tendsTo f hf n))).exists
    rw [← h1, ← h2, ← h3]
    exact (isMultiplicative_finset_prod s f hm).map_mul_of_coprime hmn

theorem isMultiplicative_of_primePow_support {f : ArithmeticFunction ℤ} {p : ℕ} (hp : p.Prime)
    (h1 : f 1 = 1) (hs : ∀ n, f n ≠ 0 → ∃ k, n = p ^ k) : f.IsMultiplicative := by
  refine ⟨h1, fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 1 with rfl | hm1
  · simp [h1]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [h1]
  -- neither is 1: both sides vanish
  have key : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 1 → b ≠ 1 → f a ≠ 0 → f b = 0 := by
    intro a b hab ha hb hfa
    by_contra hfb
    obtain ⟨i, rfl⟩ := hs a hfa
    obtain ⟨j, rfl⟩ := hs b hfb
    have hi : i ≠ 0 := by rintro rfl; simp at ha
    have hj : j ≠ 0 := by rintro rfl; simp at hb
    have := (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hi) _ _).1 hab
    have := (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hj) _ _).1 this
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
  have hprod : f m * f n = 0 := by
    by_cases hfm : f m = 0
    · simp [hfm]
    · simp [key m n hmn hm1 hn1 hfm]
  rw [hprod]
  by_contra hmn0
  obtain ⟨k, hk⟩ := hs (m * n) hmn0
  have hmd : m ∣ p ^ k := hk ▸ dvd_mul_right m n
  have hnd : n ∣ p ^ k := hk ▸ dvd_mul_left n m
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hmd
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hnd
  have ha : a ≠ 0 := by rintro rfl; simp at hm1
  have hb : b ≠ 0 := by rintro rfl; simp at hn1
  have := (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero ha) _ _).1 hmn
  have := (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hb) _ _).1 this
  exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)

/-! /solve run 4 step 5 (/jspace): the ASSEMBLY. Mathlib's L-function of every elliptic curve
over ℚ is a multiplicative arithmetic function. -/
open IsDedekindDomain in
theorem WeierstrassCurve.LFunction_isMultiplicative (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  apply _root_.isMultiplicative_eulerProduct
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    have hp : (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))).Prime := by
      rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2
    refine isMultiplicative_of_primePow_support hp
      (WeierstrassCurve.localEulerFactor_apply_one _ _) (fun n hn => ?_)
    by_contra hne
    exact hn (WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w) n
      (fun ⟨k, hk⟩ => hne ⟨k, hk.symm⟩))

end mult
section recur
open ArithmeticFunction

theorem ppow_eq_of_recursion {f g : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) {p : ℕ} (c : ℤ) (h1 : f p = g p)
    (rf : ∀ k, f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - c * f (p ^ k))
    (rg : ∀ k, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - c * g (p ^ k)) :
    ∀ k, f (p ^ k) = g (p ^ k) := by
  have key : ∀ k, f (p ^ k) = g (p ^ k) ∧ f (p ^ (k + 1)) = g (p ^ (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨by simp [hf.map_one, hg.map_one], by simpa using h1⟩
    | succ k ih => exact ⟨ih.2, by rw [rf, rg, ih.1, ih.2, h1]⟩
  exact fun k => (key k).1

theorem eq_of_recursion {f g : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (c : ℕ → ℤ) (h1 : ∀ p, p.Prime → f p = g p)
    (rf : ∀ p, p.Prime → ∀ k, f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - c p * f (p ^ k))
    (rg : ∀ p, p.Prime → ∀ k, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - c p * g (p ^ k)) :
    f = g :=
  (hf.eq_iff_eq_on_prime_powers f g hg).2 fun p k hp =>
    ppow_eq_of_recursion hf hg (c p) (h1 p hp) (rf p hp) (rg p hp) k
end recur

/-! /solve run 5 step 17 (/jspace): WALL (A) ASSEMBLY. Everything about E32 is discharged; what is left
is exactly three facts about the Hecke series hc (the race lane). -/
theorem E32_wallA (hc : ArithmeticFunction ℤ) (hm : hc.IsMultiplicative)
    (hprime : ∀ p, p.Prime → E32Q.LFunction p = hc p)
    (hrec : ∀ p, p.Prime → ∀ k, hc (p ^ (k + 2)) =
      hc p * hc (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * hc (p ^ k)) :
    ∀ n, E32Q.LFunction n = hc n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative E32Q) hm
    (fun p => if p = 2 then 0 else (p : ℤ)) hprime (fun p hp k => E32_LFunction_rec p hp k) hrec
  intro n; rw [h]



/-! /solve run 6 step 1 (/impossible): THE CLOSE, conditional on exactly the open walls.
Peer wall (A) assembly (E32 side fully discharged) + race hc + race analytic close. -/
def hcA6 : ArithmeticFunction ℤ := ⟨fun n => hc n, by decide⟩

theorem E32_weakBSD_close (c : ℂ) (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * hcA6 (p ^ k))
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_two_walls' c (fun n => E32_wallA hcA6 hm hprime hrec n) hB


/- /solve run 6 step 2 (/thinkbigger): the close with the prime 2 DISCHARGED - hypotheses only at odd p. -/
theorem E32_weakBSD_close_odd (c : ℂ) (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k))
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  refine E32_weakBSD_close c hm (fun p hp => ?_) (fun p hp k => ?_) hB
  · by_cases h2 : p = 2
    · subst h2
      have a := E32_LFunction_ppow_zero 1 le_rfl
      rw [pow_one] at a
      rw [a]
      show (0 : ℤ) = hc 2
      rw [hc_even (by decide)]
    · exact hprime p hp h2
  · by_cases h2 : p = 2
    · subst h2
      show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hc (2 ^ k)
      rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2)]
      simp
    · rw [if_neg h2]; exact hrec p hp h2 k


/- /solve run 6 step 3 (/jspace): CORRECTED analytic wall. Numerically mellin(E32K) = (1/4)·Γ(s)(π/16)^(-s)·L_hc
(ratio 0.250000000001896 at s=3), so the true normalization carries a factor 4: G(s) = 4·e^{cs}/Γ(s). -/
theorem E32_weakBSD_close4 (c : ℂ) (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k))
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * (4 * Gnorm c s) = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  have hA : ∀ n : ℕ, E32R.E.LFunction n = hc n := by
    intro n
    rw [E32R_LFunction_eq]
    refine E32_wallA hcA6 hm (fun p hp => ?_) (fun p hp k => ?_) n
    · by_cases h2 : p = 2
      · subst h2
        have a := E32_LFunction_ppow_zero 1 le_rfl
        rw [pow_one] at a
        rw [a]; show (0 : ℤ) = hc 2; rw [hc_even (by decide)]
      · exact hprime p hp h2
    · by_cases h2 : p = 2
      · subst h2
        show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hc (2 ^ k)
        rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2)]; simp
      · rw [if_neg h2]; exact hrec p hp h2 k
  refine E32_weakBSD_of_normalization (G := fun s => 4 * Gnorm c s)
    ((Gnorm_differentiable c).const_mul 4) (mul_ne_zero (by norm_num) (Gnorm_one_ne_zero c)) ?_
  intro s hs
  rw [hB s hs]
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  simp only [Function.comp_apply, hA n]

/-! /solve#2 step 18 (/thinkbigger): the NORMALIZATION ENGINE for the Hecke character of y² = x³ - x.
For a + bi with odd norm (a + b odd), EXACTLY ONE of its four unit rotations
a+bi, i(a+bi) = -b+ai, -(a+bi), -i(a+bi) = b-ai is normalized (≡ 1 mod 2+2i: x odd, y even, x+y ≡ 1 mod 4). -/

def Normd (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1

instance (x y : ℤ) : Decidable (Normd x y) := by unfold Normd; infer_instance

theorem exists_normalized_rotation (a b : ℤ) (h : (a + b) % 2 = 1) :
    Normd a b ∨ Normd (-b) a ∨ Normd (-a) (-b) ∨ Normd b (-a) := by
  unfold Normd; omega

theorem normalized_rotation_unique (a b : ℤ) :
    ¬ (Normd a b ∧ Normd (-b) a) ∧ ¬ (Normd a b ∧ Normd (-a) (-b)) ∧ ¬ (Normd a b ∧ Normd b (-a)) ∧
    ¬ (Normd (-b) a ∧ Normd (-a) (-b)) ∧ ¬ (Normd (-b) a ∧ Normd b (-a)) ∧
    ¬ (Normd (-a) (-b) ∧ Normd b (-a)) := by
  unfold Normd; omega

/-- closure: the product of two normalized Gaussian integers is normalized
((a+bi)(c+di) = (ac - bd) + (ad + bc) i). -/
def NormdZ (x y : ZMod 4) : Prop := (x = 1 ∧ y = 0) ∨ (x = 3 ∧ y = 2)

instance (x y : ZMod 4) : Decidable (NormdZ x y) := by unfold NormdZ; infer_instance

lemma cast4 (x : ℤ) : (x : ZMod 4) = ((x % 4 : ℤ) : ZMod 4) := by
  have h := ZMod.intCast_mod x 4
  push_cast at h
  exact h.symm

lemma normd_iff (x y : ℤ) : Normd x y ↔ NormdZ (x : ZMod 4) (y : ZMod 4) := by
  have e1 : Normd x y ↔ (x % 4 = 1 ∧ y % 4 = 0) ∨ (x % 4 = 3 ∧ y % 4 = 2) := by unfold Normd; omega
  rw [e1, cast4 x, cast4 y]
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;> decide

lemma normdZ_mul : ∀ a b c d : ZMod 4, NormdZ a b → NormdZ c d → NormdZ (a * c - b * d) (a * d + b * c) := by
  decide

theorem normalized_mul {a b c d : ℤ} (h1 : Normd a b) (h2 : Normd c d) : Normd (a * c - b * d) (a * d + b * c) := by
  rw [normd_iff] at *
  push_cast
  exact normdZ_mul _ _ _ _ h1 h2
/-! /solve#2 step 20 (/thinkbigger): INERT PRIMES. For a prime p ≡ 3 mod 4, p ∣ a² + b² forces p ∣ a and p ∣ b
(−1 is a non-square mod p). So every Gaussian norm p^k is p^(k/2)·unit, and the Hecke coefficient at p^k is
forced, with no ideal theory. -/

theorem inert_dvd {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have hz : ((a : ZMod p)) ^ 2 + ((b : ZMod p)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) p).mpr h
    push_cast at this; exact this
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    apply hns
    refine ⟨(a : ZMod p) / (b : ZMod p), ?_⟩
    field_simp
    linear_combination -hz
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simpa using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

/-! KBK round 1: INERT-PRIME RECURSION for the Hecke coefficient of y² = x³ - x.
p ≡ 3 mod 4: hc(p^(k+2)) = -p · hc(p^k), hc(p) = 0, hence hc(p^(2j)) = (-p)^j, hc(p^(2j+1)) = 0
(= the Euler recursion x(p^(k+2)) = a_p x(p^(k+1)) - p x(p^k) with a_p = 0). -/

def hcS (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)

lemma hc_def (n : ℕ) : hc n = (hcS n).sum (fun ab => ab.1) := rfl

lemma bound_of_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = n) : -n ≤ a ∧ a ≤ n := by
  have hb := sq_nonneg b
  constructor
  · rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ -a) (by omega : (0:ℤ) ≤ -a - 1)]
  · rcases le_or_gt a 0 with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ a) (by omega : (0:ℤ) ≤ a - 1)]

lemma mem_hcS (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ hcS n ↔ ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ Normd ab.1 ab.2 := by
  unfold hcS Normd
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩
    have h1 := bound_of_sq h
    have h2 := bound_of_sq (show ab.2 ^ 2 + ab.1 ^ 2 = (n:ℤ) by linarith)
    exact ⟨⟨h1, h2⟩, h, hn⟩

lemma normd_neg_mul {P a b : ℤ} (hP : P % 4 = 3) : Normd (P * a) (P * b) ↔ Normd (-a) (-b) := by
  rw [normd_iff, normd_iff]
  have hc4 : (P : ZMod 4) = -1 := by rw [cast4 P, hP]; decide
  push_cast
  rw [hc4, neg_one_mul, neg_one_mul]

lemma inert_split {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (k : ℕ) {a b : ℤ}
    (h : a ^ 2 + b ^ 2 = (p:ℤ) ^ (k + 2)) :
    ∃ a' b', a = p * a' ∧ b = p * b' ∧ a' ^ 2 + b' ^ 2 = (p:ℤ) ^ k := by
  have hd : (p:ℤ) ∣ a ^ 2 + b ^ 2 := by rw [h]; exact dvd_pow_self _ (by omega)
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert_dvd h3 hd
  refine ⟨a', b', rfl, rfl, ?_⟩
  have hp2 : (p:ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  apply mul_left_cancel₀ hp2
  rw [pow_add] at h
  linear_combination h

theorem hc_inert_step {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (k : ℕ) :
    hc (p ^ (k + 2)) = -(p : ℤ) * hc (p ^ k) := by
  have hP : (p : ℤ) % 4 = 3 := by omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [hc_def, hc_def, Finset.mul_sum]
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (-(ab.1 / (p:ℤ)), -(ab.2 / (p:ℤ)))) (fun ab : ℤ × ℤ => (-(p:ℤ) * ab.1, -(p:ℤ) * ab.2))
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    rw [mem_hcS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert_split h3 k h
    dsimp only at hn ⊢
    rw [Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0]
    push_cast
    exact ⟨by linear_combination h', (normd_neg_mul hP).mp hn⟩
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    rw [mem_hcS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h ⊢
    dsimp only at hn ⊢
    refine ⟨by linear_combination (p:ℤ) ^ 2 * h, ?_⟩
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    rw [e1, e2, normd_neg_mul hP, neg_neg, neg_neg]
    exact hn
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert_split h3 k h
    simp only [Int.mul_ediv_cancel_left _ hp0, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b⟩ hab
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    simp only [e1, e2, Int.mul_ediv_cancel_left _ hp0, neg_neg]
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert_split h3 k h
    simp only [Int.mul_ediv_cancel_left _ hp0]
    ring

theorem hc_inert_prime {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) : hc p = 0 := by
  rw [hc_def]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  exfalso
  rw [mem_hcS] at hab
  obtain ⟨h, -⟩ := hab
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert_dvd h3 (a := a) (b := b) (by rw [h])
  have h2 : (p:ℤ) * (p * (a' ^ 2 + b' ^ 2)) = p * 1 := by dsimp only at h; linear_combination h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h3' : (p:ℤ) * (a' ^ 2 + b' ^ 2) = 1 := mul_left_cancel₀ hp0 h2
  have : (p:ℤ) ∣ 1 := ⟨_, h3'.symm⟩
  have hp1 : (p:ℤ) ≤ 1 := Int.le_of_dvd one_pos this
  have := hp.out.two_le
  omega

theorem hc_inert_pow {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (j : ℕ) :
    hc (p ^ (2 * j)) = (-(p:ℤ)) ^ j ∧ hc (p ^ (2 * j + 1)) = 0 := by
  induction j with
  | zero => exact ⟨by simpa using hc_one, by simpa using hc_inert_prime h3⟩
  | succ j ih =>
    have e1 : 2 * (j + 1) = 2 * j + 2 := by ring
    have e2 : 2 * j + 2 + 1 = (2 * j + 1) + 2 := by ring
    rw [e1, e2, hc_inert_step h3, hc_inert_step h3, ih.1, ih.2]
    constructor <;> ring


/- /solve#3 kbk r1: each NORM FIBER of the normalized lattice sum is exactly the Dirichlet term hc(n)/n^s. -/
noncomputable def latF (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then (ab.1 : ℂ) / (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ) : ℂ)) ^ s else 0

def latN (ab : ℤ × ℤ) : ℕ := (ab.1 ^ 2 + ab.2 ^ 2).toNat

lemma latN_eq {ab : ℤ × ℤ} {n : ℕ} : latN ab = n ↔ ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) := by
  unfold latN
  have h0 := add_nonneg (sq_nonneg ab.1) (sq_nonneg ab.2)
  generalize ab.1 ^ 2 + ab.2 ^ 2 = t at *
  omega

theorem fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latF s b = LSeries.term (fun m => (hc m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (latF s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (latF s) b
        = ∑ b ∈ hcS n, (b.1 : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latF
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((hc n : ℤ) : ℂ) = ∑ b ∈ hcS n, (b.1 : ℂ) := by rw [hc_def, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      have h0 : hc 0 = 0 := hc_even (by decide)
      rw [← hc', h0]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latF
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]


/- /solve#3 step 2 (/thinkbigger): the normalized lattice sum IS the Hecke Dirichlet series. -/
theorem lseries_hc_eq {s : ℂ} (hs : Summable (latF s)) :
    LSeries (fun m => (hc m : ℂ)) s = ∑' ab, latF s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [fiber_tsum] at h
  exact h.tsum_eq

/-! /solve run 6 step 4 (/thinkbigger): hB link 1 - the theta product as ONE double lattice sum. -/
open HurwitzZeta

theorem theta_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * t) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * t)))
      (evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t) := by
  have h1 := hasSum_int_evenKernel a ht
  have h2 := hasSum_int_oddKernel b ht
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

/-! /solve run 6 step 5 (/jspace): hB link 2 - Mellin of the theta product is the Γ-weighted lattice sum. -/
theorem theta_product_mellin (a b : ℝ) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + b : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2)) ^ s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * (((mn.2 : ℝ) + b : ℝ) : ℂ) /
        ((Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2) : ℝ) : ℂ) ^ s)
      (mellin (fun t => ((evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  refine hasSum_mellin (a := fun mn : ℤ × ℤ => (((mn.2 : ℝ) + b : ℝ) : ℂ))
    (p := fun mn : ℤ × ℤ => Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2)) ?_ hs ?_ hsum
  · intro mn
    by_cases h : ((mn.2 : ℝ) + b) = 0
    · left; simp [h]
    · right
      have : 0 < ((mn.2 : ℝ) + b) ^ 2 := by positivity
      have : 0 ≤ ((mn.1 : ℝ) + a) ^ 2 := sq_nonneg _
      positivity
  · intro t ht
    have h := (theta_product_hasSum a b (t := t) ht)
    have h' := (Complex.ofRealCLM.hasSum h)
    convert h' using 1
    funext mn
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [show (-((Real.pi : ℂ) * (((mn.1 : ℂ) + a) ^ 2 + ((mn.2 : ℂ) + b) ^ 2)) * (t : ℂ)) =
      (-(Real.pi : ℂ) * (t : ℂ) * ((mn.1 : ℂ) + a) ^ 2) + (-(Real.pi : ℂ) * ((mn.2 : ℂ) + b) ^ 2 * (t : ℂ)) by ring,
      Complex.exp_add]
    ring
    all_goals first | rfl | simp

/-! /solve run 6 step 7 kbk round 1: the hB summability engine on the integer lattice. -/
open EisensteinSeries

lemma norm_le_sqrt_sumsq (v : Fin 2 → ℤ) :
    ‖v‖ ≤ Real.sqrt (((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Int.norm_eq_abs]
  match i with
  | 0 => exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((v 1 : ℝ))])
  | 1 => exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((v 0 : ℝ))])

theorem lattice_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun v : Fin 2 → ℤ => |(v 0 : ℝ)| / (((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2) ^ σ := by
  have hk : 2 < 2 * σ - 1 := by linarith
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (summable_one_div_norm_rpow hk)
  set Q := ((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2
  by_cases hv : v = 0
  · subst hv; simp [Q, Real.zero_rpow (by linarith : σ ≠ 0)]
    exact Real.rpow_nonneg le_rfl _
  · have hN : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hsq := norm_le_sqrt_sumsq v
    have hQ : ‖v‖ ^ 2 ≤ Q := by
      have := pow_le_pow_left₀ hN.le hsq 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h0 : |(v 0 : ℝ)| ≤ ‖v‖ := by
      have := norm_le_pi_norm v 0
      rwa [Int.norm_eq_abs] at this
    have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
    have hQσ : ‖v‖ ^ (2 * σ) ≤ Q ^ σ := by
      rw [show ‖v‖ ^ (2 * σ) = (‖v‖ ^ (2 : ℝ)) ^ σ by
        rw [← Real.rpow_mul hN.le]]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ) (by linarith)
    calc |(v 0 : ℝ)| / Q ^ σ ≤ ‖v‖ / ‖v‖ ^ (2 * σ) :=
          div_le_div₀ hN.le h0 (by positivity) hQσ
      _ = ‖v‖ ^ (-(2 * σ - 1)) := by
          rw [show -(2 * σ - 1) = 1 - 2 * σ by ring, Real.rpow_sub hN, Real.rpow_one]

/-! /solve run 6 step 8 (/thinkbigger): change the unit - the shifted lattice is the integer lattice ×4. -/
theorem shifted_lattice_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r s : ℤ) :
    Summable fun mn : ℤ × ℤ => |((4 * mn.2 + r : ℤ) : ℝ)| /
      ((((4 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + s : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![4 * mn.2 + r, 4 * mn.1 + s]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this


/-! /solve run 6 step 9 (/jspace): the constant, term by term. A shifted-lattice Mellin term equals
(1/4)·(π/16)^(-s) times the integer-lattice term - the 1/4 and (π/16) the numeric check found. -/

theorem shifted_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 4 : ℝ) : ℂ) / ((Real.pi * ((y / 4) ^ 2 + (x / 4) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hrw : Real.pi * ((y / 4) ^ 2 + (x / 4) ^ 2) = (Real.pi / 16) * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi / 16 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

/-! /solve run 6 step 10 (/thinkbigger): the FIRST LATTICE's whole Mellin identity, assembled. -/
lemma lat1_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + 1 / 4 : ℝ) : ℂ)‖ / (Real.pi * (((m : ℝ) + 0) ^ 2 + ((n : ℝ) + 1 / 4) ^ 2)) ^ σ =
      (Real.pi / 16) ^ (-σ) / 4 *
        (|((4 * n + 1 : ℤ) : ℝ)| / ((((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hq : 0 ≤ (((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (((m : ℝ) + 0) ^ 2 + ((n : ℝ) + 1 / 4) ^ 2) =
      (Real.pi / 16) * ((((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + 1 / 4 : ℝ) : ℂ)‖ = |((4 * n + 1 : ℤ) : ℝ)| / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + 1 / 4 = (4 * n + 1) / 4 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : (Real.pi / 16) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((4 * n + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (4 * n + 1 : ℤ) ≠ 0 by omega)
    have : 0 < (((4 * n + 1 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((4 * m + 0 : ℤ) : ℝ))]
  · have h2 : ((((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem lat1_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) *
        ((((4 * mn.2 + 1 : ℤ) : ℝ) : ℂ) /
          (((((4 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + 1 / 4 : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + 0) ^ 2 + ((mn.2 : ℝ) + 1 / 4) ^ 2)) ^ s.re := by
    have := ((shifted_lattice_summable hs 1 0).mul_left ((Real.pi / 16) ^ (-s.re) / 4))
    refine this.congr fun mn => ?_
    rw [lat1_norm_term]
  have h := theta_product_mellin 0 (1 / 4) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((4 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 : ℤ) : ℝ)) ^ 2 := by
    have : ((4 * mn.2 + 1 : ℤ) : ℝ) ≠ 0 := by
      have : (4 * mn.2 + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := shifted_term_scale (((4 * mn.2 + 1 : ℤ) : ℝ)) (((4 * mn.1 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + 1 / 4) = ((4 * mn.2 + 1 : ℤ) : ℝ) / 4 := by push_cast; ring
  have e2 : Real.pi * (((mn.1 : ℝ) + 0) ^ 2 + (((4 * mn.2 + 1 : ℤ) : ℝ) / 4) ^ 2) =
      Real.pi * ((((4 * mn.1 : ℤ) : ℝ) / 4) ^ 2 + (((4 * mn.2 + 1 : ℤ) : ℝ) / 4) ^ 2) := by push_cast; ring
  rw [e1, e2, mul_div_assoc]

lemma lat2_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + -1 / 4 : ℝ) : ℂ)‖ / (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 + ((n : ℝ) + -1 / 4) ^ 2)) ^ σ =
      (Real.pi / 16) ^ (-σ) / 4 *
        (|((4 * n - 1 : ℤ) : ℝ)| / ((((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hq : 0 ≤ (((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (((m : ℝ) + 1 / 2) ^ 2 + ((n : ℝ) + -1 / 4) ^ 2) =
      (Real.pi / 16) * ((((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + -1 / 4 : ℝ) : ℂ)‖ = |((4 * n - 1 : ℤ) : ℝ)| / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + -1 / 4 = (4 * n - 1) / 4 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : (Real.pi / 16) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((4 * n - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (4 * n - 1 : ℤ) ≠ 0 by omega)
    have : 0 < (((4 * n - 1 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((4 * m + 2 : ℤ) : ℝ))]
  · have h2 : ((((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem lat2_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) *
        ((((4 * mn.2 - 1 : ℤ) : ℝ) : ℂ) /
          (((((4 * mn.2 - 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + 2 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((-1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + -1 / 4 : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + 1 / 2) ^ 2 + ((mn.2 : ℝ) + -1 / 4) ^ 2)) ^ s.re := by
    have := ((shifted_lattice_summable hs (-1) 2).mul_left ((Real.pi / 16) ^ (-s.re) / 4))
    refine this.congr fun mn => ?_
    rw [lat2_norm_term]; rfl
  have h := theta_product_mellin (1 / 2) (-1 / 4) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((4 * mn.2 - 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + 2 : ℤ) : ℝ)) ^ 2 := by
    have : ((4 * mn.2 - 1 : ℤ) : ℝ) ≠ 0 := by
      have : (4 * mn.2 - 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := shifted_term_scale (((4 * mn.2 - 1 : ℤ) : ℝ)) (((4 * mn.1 + 2 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + -1 / 4) = ((4 * mn.2 - 1 : ℤ) : ℝ) / 4 := by push_cast; ring
  have e2 : Real.pi * (((mn.1 : ℝ) + 1 / 2) ^ 2 + (((4 * mn.2 - 1 : ℤ) : ℝ) / 4) ^ 2) =
      Real.pi * ((((4 * mn.1 + 2 : ℤ) : ℝ) / 4) ^ 2 + (((4 * mn.2 - 1 : ℤ) : ℝ) / 4) ^ 2) := by push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! /solve run 6 step 15 (/jspace): the Normd lattice IS the disjoint union of the two scaled lattices.
latF / Normd copied verbatim from race y2. -/


def latEmb : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun mn => (4 * mn.2 + 1, 4 * mn.1)) (fun mn => (4 * mn.2 - 1, 4 * mn.1 + 2))

theorem latEmb_injective : Function.Injective latEmb := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp [latEmb, Prod.ext_iff] at h <;>
    first | (congr 1; ext <;> omega) | omega

theorem latF_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmb) : latF s ab = 0 := by
  unfold latF
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  apply h
  obtain ⟨x, y⟩ := ab
  simp only at h1 h2 h3
  by_cases hy : y % 4 = 0
  · exact ⟨Sum.inl (y / 4, (x - 1) / 4), by simp [latEmb]; constructor <;> omega⟩
  · exact ⟨Sum.inr ((y - 2) / 4, (x + 1) / 4), by simp [latEmb]; constructor <;> omega⟩

theorem latF_hasSum_of_parts (s : ℂ) {A B : ℂ}
    (hA : HasSum (fun mn : ℤ × ℤ => latF s (4 * mn.2 + 1, 4 * mn.1)) A)
    (hB : HasSum (fun mn : ℤ × ℤ => latF s (4 * mn.2 - 1, 4 * mn.1 + 2)) B) :
    HasSum (latF s) (A + B) := by
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latF s (4 * mn.2 + 1, 4 * mn.1))
      (fun mn : ℤ × ℤ => latF s (4 * mn.2 - 1, 4 * mn.1 + 2))) (A + B) := HasSum.sum hA hB
  rw [← latEmb_injective.hasSum_iff (latF_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> rfl

/-! /solve run 6 step 16 (/thinkbigger): hB's arithmetic side - the whole Normd lattice series is the
Λ-Mellin sum divided by Γ(s)·(1/4)·(π/16)^(-s). -/
lemma latF_term (s : ℂ) (x y : ℤ) (hN : Normd x y) :
    latF s (x, y) = ((x : ℝ) : ℂ) / ((((x : ℝ)) ^ 2 + ((y : ℝ)) ^ 2 : ℝ) : ℂ) ^ s := by
  unfold latF; rw [if_pos hN]; push_cast; ring_nf

theorem latF_hasSum_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latF s)
      ((mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
          HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s +
        mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
          HurwitzZeta.oddKernel ((-1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) /
        (Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s)))) := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 (by positivity))
  set K := Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s))
  have hK : K ≠ 0 := mul_ne_zero hΓ hc
  rw [add_div]
  refine latF_hasSum_of_parts s ?_ ?_
  · refine ((lat1_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latF_term s _ _ (by unfold Normd; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
  · refine ((lat2_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latF_term s _ _ (by unfold Normd; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
/-! /solve run 6 step 13 kbk round 1: for an FE pair with f₀ = g₀ = 0, Λ IS the Mellin transform of f
(f_modif differs from f only at x = 1, a null set). -/
open MeasureTheory Set

theorem WeakFEPair.Λ_eq_mellin_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.Λ s = mellin P.f s := by
  have hΛ : P.Λ s = P.Λ₀ s := by simp [WeakFEPair.Λ, h0, hg]
  rw [hΛ]
  unfold WeakFEPair.Λ₀ mellin
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [hnull] with x hx1 hx0
  congr 1
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

/- /solve run 6 step 17 (/jspace): Λ_E32 = Mellin of the two lattice kernels (from s6t14). -/
theorem LambdaE32_eq_mellin (s : ℂ) :
    LambdaE32 s =
      mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s +
      mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((-1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s := by
  unfold LambdaE32
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl, WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rw [show ((-(1 / 4) : ℝ)) = (-1 / 4 : ℝ) by ring]
  rfl

/- THE CORRECTED ANALYTIC WALL hB, PROVED: c = log(π/16), normalization 4·e^{cs}/Γ(s). -/
theorem E32_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    LambdaE32 s * (4 * Gnorm (Complex.log ((Real.pi / 16 : ℝ) : ℂ)) s) =
      LSeries (fun n => (hc n : ℂ)) s := by
  have H := latF_hasSum_mellin hs
  rw [lseries_hc_eq H.summable, H.tsum_eq, LambdaE32_eq_mellin]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hq : ((Real.pi / 16 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hexp : Complex.exp (Complex.log ((Real.pi / 16 : ℝ) : ℂ) * s) = ((Real.pi / 16 : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hneg : ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) * ((Real.pi / 16 : ℝ) : ℂ) ^ s = 1 := by
    rw [Complex.cpow_neg, inv_mul_cancel₀ (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto)]
  have hpos : ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hps : ((Real.pi / 16 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  unfold Gnorm
  rw [hexp, Complex.cpow_neg]
  field_simp


/- /solve run 6 step 18 (/thinkbigger): THE CLOSE WITH THE ANALYTIC WALL DISCHARGED.
WeakBSD E32 now rests only on the hc arithmetic at odd primes. -/
theorem E32_weakBSD_close5 (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_close4 (Complex.log ((Real.pi / 16 : ℝ) : ℂ)) hm hprime hrec (fun s hs => E32_hB hs)


/-! /solve#2 step 19 (/kbk rapid r1): the normalization engine on Mathlib's GaussianInt (ℤ[i] = Zsqrtd (-1)). -/

/-- normalized Gaussian integer: ≡ 1 mod (2 + 2i) -/
def NormdG (z : GaussianInt) : Prop := Normd z.re z.im

theorem normdG_mul {z w : GaussianInt} (hz : NormdG z) (hw : NormdG w) : NormdG (z * w) := by
  unfold NormdG at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  have := normalized_mul hz hw
  convert this using 2 <;> ring

theorem normG_mul (z w : GaussianInt) : Zsqrtd.norm (z * w) = Zsqrtd.norm z * Zsqrtd.norm w := Zsqrtd.norm_mul z w

/-- the Hecke character value of a normalized element is the element itself; its real part is the coefficient's
contribution, and the character is multiplicative on normalized elements (closure + norm multiplicativity). -/
theorem normdG_one : NormdG 1 := by unfold NormdG Normd; decide

/- /solve#3 step 12 (/thinkbigger): hc LIVES IN ℤ[i] - hc n is the sum of Re z over normalized Gaussian
   integers of norm n (the UFD's home), with the map injective and every image normalized of norm n. -/
def toG (ab : ℤ × ℤ) : GaussianInt := ⟨ab.1, ab.2⟩

lemma toG_injective : Function.Injective toG := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toG, Zsqrtd.mk.injEq] at h
  rw [h.1, h.2]

def gaussS (n : ℕ) : Finset GaussianInt := (hcS n).image toG

theorem hc_eq_gauss (n : ℕ) : hc n = (gaussS n).sum (fun z => z.re) := by
  rw [hc_def, gaussS, Finset.sum_image (fun x _ y _ h => toG_injective h)]
  rfl

theorem gaussS_spec {n : ℕ} {z : GaussianInt} (hz : z ∈ gaussS n) :
    Zsqrtd.norm z = n ∧ NormdG z := by
  rw [gaussS, Finset.mem_image] at hz
  obtain ⟨ab, hab, rfl⟩ := hz
  rw [mem_hcS] at hab
  refine ⟨?_, hab.2⟩
  rw [Zsqrtd.norm_def]
  simp only [toG]
  linear_combination hab.1


/- /solve#3 kbk r1 (step 13): UNIQUENESS CORE - a normalized element times a unit is normalized only for the
   unit 1. This is what makes normalized factorizations in ℤ[i] unique (multiplicativity of hc). -/
lemma normdG_unit_eq_one {u w : GaussianInt} (hu : NormdG u) (huw : NormdG (u * w))
    (hw : Zsqrtd.norm w = 1) : w = 1 := by
  obtain ⟨x, y⟩ := w
  obtain ⟨a, b⟩ := u
  rw [Zsqrtd.norm_def] at hw
  simp only at hw
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  unfold NormdG at hu huw
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at huw
  simp only at hu huw
  unfold Normd at hu huw
  interval_cases x <;> interval_cases y <;> first
    | rfl
    | (exfalso; ring_nf at huw; omega)
    | (exfalso; norm_num at hw)
    | (exfalso; simp only [mul_neg, mul_one, mul_zero, neg_mul, one_mul, zero_mul, add_zero, zero_add, sub_zero, neg_zero, neg_neg] at huw; omega)


/- /solve#3 step 14 (/thinkbigger): COPRIME NORMS => COPRIME GAUSSIAN INTEGERS (Bezout through u·ū = N u),
   so u ∣ u'v' with N u, N v' coprime forces u ∣ u' - the divisibility step of hc multiplicativity. -/
theorem isCoprime_of_norm_coprime {u v : GaussianInt}
    (h : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v)) : IsCoprime u v := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨(a : GaussianInt) * star u, (b : GaussianInt) * star v, ?_⟩
  have h1 := Zsqrtd.norm_eq_mul_conj u
  have h2 := Zsqrtd.norm_eq_mul_conj v
  have h3 : ((a * Zsqrtd.norm u + b * Zsqrtd.norm v : ℤ) : GaussianInt) = 1 := by rw [hab]; simp
  push_cast at h3
  rw [h1, h2] at h3
  linear_combination h3

theorem dvd_of_dvd_mul_coprime_norm {u u' v' : GaussianInt} (h : u ∣ u' * v')
    (hc : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v')) : u ∣ u' :=
  (isCoprime_of_norm_coprime hc).dvd_of_dvd_mul_right h


/- /solve#3 step 15 (/jspace): NORMALIZED FACTORIZATION IS UNIQUE across coprime norms - the injective half of
   hc multiplicativity: u v = u' v' with u,u' ∈ gaussS m, v,v' ∈ gaussS n, gcd(m,n)=1 ⇒ u = u', v = v'. -/
lemma gauss_ne_zero_of_normd {z : GaussianInt} (hz : NormdG z) : z ≠ 0 := by
  rintro rfl
  unfold NormdG Normd at hz
  simp at hz

theorem mul_injective_normd {m n : ℕ} (hmn : Nat.Coprime m n) {u u' v v' : GaussianInt}
    (hu : u ∈ gaussS m) (hu' : u' ∈ gaussS m) (hv : v ∈ gaussS n) (hv' : v' ∈ gaussS n)
    (h : u * v = u' * v') : u = u' ∧ v = v' := by
  obtain ⟨Nu, Du⟩ := gaussS_spec hu
  obtain ⟨Nu', Du'⟩ := gaussS_spec hu'
  obtain ⟨Nv', -⟩ := gaussS_spec hv'
  have hcop : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v') := by
    rw [Nu, Nv']; exact Nat.isCoprime_iff_coprime.mpr hmn
  obtain ⟨w, hw⟩ := dvd_of_dvd_mul_coprime_norm ⟨v, h.symm⟩ hcop
  have hu0 : u ≠ 0 := gauss_ne_zero_of_normd Du
  have hn0 : Zsqrtd.norm u ≠ 0 := by
    intro h0
    exact hu0 ((Zsqrtd.norm_eq_zero_iff (by norm_num) u).mp h0)
  have hnw : Zsqrtd.norm w = 1 := by
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul, Nu', ← Nu] at this
    apply mul_left_cancel₀ hn0
    rw [mul_one]; exact this.symm
  have hw1 : w = 1 := normdG_unit_eq_one Du (hw ▸ Du') hnw
  rw [hw1, mul_one] at hw
  refine ⟨hw.symm, ?_⟩
  rw [hw] at h
  exact mul_left_cancel₀ hu0 h


/- /solve#3 step 19 kbk r1: CONJUGATION preserves normalization (a+bi normalized ⇒ a-bi normalized, since
   b even ⇒ 2b ≡ 0 mod 4), so gaussS n is closed under star. -/
lemma normdG_star {z : GaussianInt} (hz : NormdG z) : NormdG (star z) := by
  unfold NormdG Normd at *
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  omega

lemma star_mem_gaussS {n : ℕ} {z : GaussianInt} (hz : z ∈ gaussS n) : star z ∈ gaussS n := by
  rw [gaussS, Finset.mem_image] at hz ⊢
  obtain ⟨ab, hab, rfl⟩ := hz
  refine ⟨(ab.1, -ab.2), ?_, rfl⟩
  rw [mem_hcS] at hab ⊢
  obtain ⟨h1, h2⟩ := hab
  refine ⟨by simpa using h1, ?_⟩
  unfold Normd at h2 ⊢
  simp only
  omega


/- /solve#3 step 20 (/thinkbigger): at a PRIME p, the normalized Gaussian integers of norm p are z and z̄ only
   (prime norm ⇒ prime element; unit cancellation). hc p = z + z̄ = 2 Re z follows. -/
lemma prime_of_norm_prime {z : GaussianInt} (hp : (Zsqrtd.norm z).natAbs.Prime) : Prime z := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff] at hu
    rw [hu] at hp; exact Nat.not_prime_one hp
  · rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.prime_mul_iff] at hp
    rcases hp with ⟨-, h1⟩ | ⟨-, h1⟩
    · right; exact Zsqrtd.norm_eq_one_iff.mp h1
    · left; exact Zsqrtd.norm_eq_one_iff.mp h1

theorem gaussS_prime_unique {p : ℕ} (hp : p.Prime) {z z' : GaussianInt}
    (hz : z ∈ gaussS p) (hz' : z' ∈ gaussS p) : z' = z ∨ z' = star z := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  obtain ⟨Nz', Dz'⟩ := gaussS_spec hz'
  have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
  have hdiv : z ∣ z' * star z' := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz', ← Nz, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right z (star z)
  have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
  rcases hpz.dvd_or_dvd hdiv with ⟨w, hw⟩ | ⟨w, hw⟩
  · left
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := normdG_unit_eq_one Dz (hw ▸ Dz') hnw
    rw [hw, this, mul_one]
  · right
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := normdG_unit_eq_one Dz (hw ▸ normdG_star Dz') hnw
    rw [this, mul_one] at hw
    rw [← hw, star_star]


/- /solve#4 step 1 (/impossible): SPLIT-PRIME VALUE - at a prime p with a normalized z of norm p,
   gaussS p = {z, z̄} exactly (z ≠ z̄ since p is not a square) and hc p = 2 Re z. -/
theorem hc_prime_eq_two_re {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) :
    hc p = 2 * z.re := by
  have hsub : gaussS p = {z, star z} := by
    ext w
    constructor
    · intro hw
      rcases gaussS_prime_unique hp hz hw with h | h <;> simp [h]
    · intro hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz
      · exact star_mem_gaussS hz
  have hne : z ≠ star z := by
    intro h
    have him : z.im = 0 := by
      have := congrArg Zsqrtd.im h
      rw [Zsqrtd.im_star] at this
      omega
    obtain ⟨Nz, -⟩ := gaussS_spec hz
    rw [Zsqrtd.norm_def, him] at Nz
    have hk : z.re.natAbs * z.re.natAbs = p := by
      have : z.re * z.re = (p : ℤ) := by linarith
      have h2 := congrArg Int.natAbs this
      rw [Int.natAbs_mul] at h2
      simpa using h2
    rw [← hk, Nat.prime_mul_iff] at hp
    rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)
  rw [hc_eq_gauss, hsub, Finset.sum_pair hne, Zsqrtd.re_star]
  ring


/- /solve#4 step 2 (/thinkbigger): TWO-SQUARES UNIQUENESS on the Hecke side - any p = x² + y² with x odd,
   y even has x = ± Re z for the normalized z of norm p. (Feeds Jacobsthal: S(1)/2 is such an x.) -/
lemma toG_mem_gaussS {n : ℕ} {x y : ℤ} (h : x ^ 2 + y ^ 2 = (n : ℤ)) (hN : Normd x y) :
    toG (x, y) ∈ gaussS n :=
  Finset.mem_image_of_mem toG ((mem_hcS n (x, y)).mpr ⟨h, hN⟩)

theorem two_sq_odd_eq {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) {x y : ℤ}
    (h : x ^ 2 + y ^ 2 = (p : ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 0) : x = z.re ∨ x = -z.re := by
  have hxy : (x + y) % 2 = 1 := by omega
  rcases exists_normalized_rotation x y hxy with hN | hN | hN | hN
  · left
    rcases gaussS_prime_unique hp hz (toG_mem_gaussS h hN) with e | e
    · have := congrArg Zsqrtd.re e; simpa [toG] using this
    · have := congrArg Zsqrtd.re e; simpa [toG, Zsqrtd.re_star] using this
  · exfalso; unfold Normd at hN; omega
  · right
    have h' : (-x) ^ 2 + (-y) ^ 2 = (p : ℤ) := by linarith [h]
    rcases gaussS_prime_unique hp hz (toG_mem_gaussS h' hN) with e | e
    · have := congrArg Zsqrtd.re e; simp [toG] at this; linarith
    · have := congrArg Zsqrtd.re e; simp [toG, Zsqrtd.re_star] at this; linarith
  · exfalso; unfold Normd at hN; omega


/- /solve#4 step 5 (/jspace): normalized classes mod 4 form a GROUP - z normalized and z·w' normalized ⇒ w'
   normalized. The peeling step for gaussS (p^k) = {z^j z̄^(k-j)}. -/
lemma normdZ_div : ∀ a b c d : ZMod 4, NormdZ a b → NormdZ (a * c - b * d) (a * d + b * c) → NormdZ c d := by
  decide

theorem normdG_div {z w : GaussianInt} (hz : NormdG z) (hzw : NormdG (z * w)) : NormdG w := by
  unfold NormdG at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at hzw
  rw [normd_iff] at *
  push_cast at hzw
  have e1 : ((z.re * w.re + -1 * z.im * w.im : ℤ) : ZMod 4) = (z.re : ZMod 4) * w.re - z.im * w.im := by
    push_cast; ring
  exact normdZ_div _ _ _ _ hz (by simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hzw)


/- /solve#4 step 6 (/thinkbigger): STRUCTURE OF THE SPLIT TOWER - every normalized w of norm p^k is z^j z̄^m,
   j + m = k (z the normalized prime of norm p). -/
lemma mem_gaussS_of {n : ℕ} {w : GaussianInt} (hN : Zsqrtd.norm w = n) (hD : NormdG w) : w ∈ gaussS n := by
  have h : w.re ^ 2 + w.im ^ 2 = (n : ℤ) := by rw [← hN, Zsqrtd.norm_def]; ring
  have := toG_mem_gaussS h hD
  simpa [toG] using this

theorem gaussS_ppow_form {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) :
    ∀ k : ℕ, ∀ w : GaussianInt, w ∈ gaussS (p ^ k) → ∃ j m : ℕ, j + m = k ∧ w = z ^ j * star z ^ m := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
  have hzz : z * star z = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz]; push_cast; rfl
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro k
  induction k with
  | zero =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := gaussS_spec hw
    refine ⟨0, 0, rfl, ?_⟩
    have := normdG_unit_eq_one normdG_one (by simpa using Dw) (by simpa using Nw)
    simpa using this
  | succ k ih =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := gaussS_spec hw
    have hdiv : z ∣ w * star w := by
      rw [← Zsqrtd.norm_eq_mul_conj, Nw]
      push_cast
      rw [← hzz, mul_pow]
      exact Dvd.dvd.mul_right (dvd_pow_self z (Nat.succ_ne_zero k)) _
    have normcancel : ∀ v : GaussianInt, Zsqrtd.norm (z * v) = ((p ^ (k + 1) : ℕ) : ℤ) →
        Zsqrtd.norm v = ((p ^ k : ℕ) : ℤ) := by
      intro v hv
      rw [Zsqrtd.norm_mul, Nz] at hv
      push_cast at hv ⊢
      apply mul_left_cancel₀ hp0
      rw [hv]; ring
    rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
    · have Dv : NormdG v := normdG_div Dz (hv ▸ Dw)
      have Nv := normcancel v (hv ▸ Nw)
      obtain ⟨j, m, hjm, rfl⟩ := ih v (mem_gaussS_of Nv Dv)
      exact ⟨j + 1, m, by omega, by rw [hv]; ring⟩
    · have Dsw : NormdG (star w) := normdG_star Dw
      have Dv : NormdG v := normdG_div Dz (hv ▸ Dsw)
      have Nsw : Zsqrtd.norm (star w) = ((p ^ (k + 1) : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nw]
      have Nv := normcancel v (hv ▸ Nsw)
      have Nsv : Zsqrtd.norm (star v) = ((p ^ k : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nv]
      obtain ⟨j, m, hjm, hsv⟩ := ih (star v) (mem_gaussS_of Nsv (normdG_star Dv))
      refine ⟨j, m + 1, by omega, ?_⟩
      have hw' : w = star z * star v := by
        have := congrArg star hv
        rw [star_star, star_mul'] at this
        rw [this]
      rw [hw', hsv]; ring


/- /solve#4 kbk r1: hc (p^k) = Re (Σ_{j≤k} z^j z̄^(k-j)) at a split prime (the tower is exactly that image,
   injectively). -/
def powSumG (x y : GaussianInt) (k : ℕ) : GaussianInt :=
  ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)

lemma re_sumG (s : Finset ℕ) (f : ℕ → GaussianInt) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

lemma normdG_pow {z : GaussianInt} (hz : NormdG z) (n : ℕ) : NormdG (z ^ n) := by
  induction n with
  | zero => simpa using normdG_one
  | succ n ih => rw [pow_succ]; exact normdG_mul ih hz

lemma z_ne_star {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) : z ≠ star z := by
  intro h
  have him : z.im = 0 := by
    have := congrArg Zsqrtd.im h
    rw [Zsqrtd.im_star] at this
    omega
  obtain ⟨Nz, -⟩ := gaussS_spec hz
  rw [Zsqrtd.norm_def, him] at Nz
  have hk : z.re.natAbs * z.re.natAbs = p := by
    have : z.re * z.re = (p : ℤ) := by linarith
    have h2 := congrArg Int.natAbs this
    rw [Int.natAbs_mul] at h2
    simpa using h2
  rw [← hk, Nat.prime_mul_iff] at hp
  rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)

theorem tower_inj {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    Set.InjOn (fun j => z ^ j * star z ^ (k - j)) (Finset.range (k + 1) : Set ℕ) := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
  have hz0 : z ≠ 0 := hpz.ne_zero
  have hsz0 : star z ≠ 0 := by
    intro h; apply hz0; have := congrArg star h; simpa using this
  have key : ∀ i j, i < j → j ≤ k → z ^ i * star z ^ (k - i) ≠ z ^ j * star z ^ (k - j) := by
    intro i j hij hjk heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have e1 : k - i = (k - (i + (d + 1))) + (d + 1) := by omega
    rw [e1, pow_add, pow_add] at heq
    have hc : z ^ i * star z ^ (k - (i + (d + 1))) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ hsz0)
    have heq2 : (z ^ i * star z ^ (k - (i + (d + 1)))) * star z ^ (d + 1)
        = (z ^ i * star z ^ (k - (i + (d + 1)))) * z ^ (d + 1) := by
      linear_combination heq
    have hpow := mul_left_cancel₀ hc heq2
    have hdvd : z ∣ star z := by
      apply hpz.dvd_of_dvd_pow (n := d + 1)
      rw [hpow]; exact dvd_pow_self z (Nat.succ_ne_zero d)
    obtain ⟨u, hu⟩ := hdvd
    have hnu : Zsqrtd.norm u = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul] at this
      have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have hu1 := normdG_unit_eq_one Dz (hu ▸ normdG_star Dz) hnu
    rw [hu1, mul_one] at hu
    exact z_ne_star hp hz hu.symm
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j h (by omega))
  · exact h
  · exact absurd hij.symm (key j i h (by omega))

theorem gaussS_ppow_eq {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    gaussS (p ^ k) = (Finset.range (k + 1)).image (fun j => z ^ j * star z ^ (k - j)) := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨j, m, hjm, rfl⟩ := gaussS_ppow_form hp hz k w hw
    exact ⟨j, Finset.mem_range.mpr (by omega), by rw [show k - j = m by omega]⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    apply mem_gaussS_of
    · have hn : ∀ (x : GaussianInt) (n : ℕ), Zsqrtd.norm (x ^ n) = (Zsqrtd.norm x) ^ n :=
        fun x n => map_pow Zsqrtd.normMonoidHom x n
      rw [Zsqrtd.norm_mul, hn, hn, Zsqrtd.norm_conj, Nz]
      push_cast
      rw [← pow_add, show j + (k - j) = k by omega]
    · exact normdG_mul (normdG_pow Dz j) (normdG_pow (normdG_star Dz) (k - j))

theorem hc_ppow_split {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    hc (p ^ k) = (powSumG z (star z) k).re := by
  rw [hc_eq_gauss, gaussS_ppow_eq hp hz k, Finset.sum_image (tower_inj hp hz k), powSumG, re_sumG]


/- /solve#4 step 8 (/thinkbigger): THE SPLIT-PRIME HECKE RECURSION
   hc(p^(k+2)) = hc p · hc(p^(k+1)) - p · hc(p^k). -/
lemma powSumG_succ (x y : GaussianInt) (k : ℕ) :
    powSumG x y (k + 1) = x ^ (k + 1) + y * powSumG x y k := by
  unfold powSumG
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have : k + 1 - i = (k - i) + 1 := by omega
  rw [this, pow_succ]
  ring

lemma powSumG_rec (x y : GaussianInt) (k : ℕ) :
    powSumG x y (k + 2) = (x + y) * powSumG x y (k + 1) - x * y * powSumG x y k := by
  rw [powSumG_succ x y (k + 1), powSumG_succ x y k]; ring

theorem hc_split_rec {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    hc (p ^ (k + 2)) = hc p * hc (p ^ (k + 1)) - (p : ℤ) * hc (p ^ k) := by
  obtain ⟨Nz, -⟩ := gaussS_spec hz
  have hsum : z + star z = ((2 * z.re : ℤ) : GaussianInt) := by
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star] <;> ring
  have hprod : z * star z = ((p : ℤ) : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hre : ∀ (c : ℤ) (X : GaussianInt), ((c : GaussianInt) * X).re = c * X.re := by
    intro c X; simp [Zsqrtd.re_mul]
  rw [hc_ppow_split hp hz, hc_ppow_split hp hz, hc_ppow_split hp hz, hc_prime_eq_two_re hp hz,
    powSumG_rec, hsum, hprod, Zsqrtd.re_sub, hre, hre]


/- /solve#4 step 9 (/jspace): every split prime has a normalized Gaussian prime above it, and the imaginary
   parts over gaussS n cancel (conjugation symmetry) - the two keys to multiplicativity. -/
theorem exists_gaussS_split {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) : ∃ z, z ∈ gaussS p := by
  haveI := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hab' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
  have hodd : ((a : ℤ) + b) % 2 = 1 := by
    have hpo : (p : ℤ) % 2 = 1 := by omega
    rcases Int.even_or_odd (a : ℤ) with ha | ha <;> rcases Int.even_or_odd (b : ℤ) with hb | hb
    · exfalso
      have h := (ha.pow_of_ne_zero two_ne_zero).add (hb.pow_of_ne_zero two_ne_zero)
      rw [hab', Int.even_iff] at h; omega
    · exact Int.odd_iff.mp (ha.add_odd hb)
    · exact Int.odd_iff.mp (ha.add_even hb)
    · exfalso
      have h := (ha.pow (n := 2)).add_odd (hb.pow (n := 2))
      rw [hab', Int.even_iff] at h; omega
  rcases exists_normalized_rotation a b hodd with hN | hN | hN | hN
  · exact ⟨_, toG_mem_gaussS hab' hN⟩
  · exact ⟨_, toG_mem_gaussS (by linarith [hab'] : (-(b : ℤ)) ^ 2 + (a : ℤ) ^ 2 = (p : ℤ)) hN⟩
  · exact ⟨_, toG_mem_gaussS (by linarith [hab'] : (-(a : ℤ)) ^ 2 + (-(b : ℤ)) ^ 2 = (p : ℤ)) hN⟩
  · exact ⟨_, toG_mem_gaussS (by linarith [hab'] : (b : ℤ) ^ 2 + (-(a : ℤ)) ^ 2 = (p : ℤ)) hN⟩

theorem sum_im_gaussS (n : ℕ) : ∑ w ∈ gaussS n, w.im = 0 := by
  have h : ∑ w ∈ gaussS n, w.im = ∑ w ∈ gaussS n, (star w).im := by
    apply Finset.sum_nbij' star star
    · intro w hw; exact star_mem_gaussS hw
    · intro w hw; exact star_mem_gaussS hw
    · intro w _; simp
    · intro w _; simp
    · intro w _; simp
  simp only [Zsqrtd.im_star, Finset.sum_neg_distrib] at h
  linarith


/- /solve#4 step 10 (/thinkbigger): MULTIPLICATIVITY FROM SPLITTING - if every normalized w of norm mn
   (m,n coprime) factors as u·v (u ∈ gaussS m, v ∈ gaussS n), then hc (mn) = hc m · hc n. -/
theorem hc_mul_of_split {m n : ℕ} (hmn : Nat.Coprime m n)
    (hsurj : ∀ w ∈ gaussS (m * n), ∃ u ∈ gaussS m, ∃ v ∈ gaussS n, w = u * v) :
    hc (m * n) = hc m * hc n := by
  have hset : gaussS (m * n) = (gaussS m ×ˢ gaussS n).image (fun uv => uv.1 * uv.2) := by
    ext w
    rw [Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hsurj w hw
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_product] at huv
      obtain ⟨Nu, Du⟩ := gaussS_spec huv.1
      obtain ⟨Nv, Dv⟩ := gaussS_spec huv.2
      apply mem_gaussS_of _ (normdG_mul Du Dv)
      rw [Zsqrtd.norm_mul, Nu, Nv]; push_cast; ring
  have hinj : Set.InjOn (fun uv : GaussianInt × GaussianInt => uv.1 * uv.2)
      (gaussS m ×ˢ gaussS n : Finset _) := by
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at huv huv'
    obtain ⟨e1, e2⟩ := mul_injective_normd hmn huv.1 huv'.1 huv.2 huv'.2 h
    rw [e1, e2]
  rw [hc_eq_gauss, hset, Finset.sum_image hinj, Finset.sum_product, hc_eq_gauss, hc_eq_gauss,
    Finset.sum_mul_sum]
  have him := sum_im_gaussS n
  have hterm : ∀ u v : GaussianInt, (u * v).re = u.re * v.re - u.im * v.im := by
    intro u v; rw [Zsqrtd.re_mul]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, him, mul_zero, Finset.sum_const_zero,
    sub_zero]


/- /solve#4 step 11 (/impossible): THE SPLITTING - for coprime m, n every normalized w of norm mn is u·v with
   u ∈ gaussS m, v ∈ gaussS n. Strong induction on m, peeling z / z̄ (split p) or -p (inert p). -/
lemma normdG_norm_odd {w : GaussianInt} (hD : NormdG w) : Zsqrtd.norm w % 2 = 1 := by
  unfold NormdG Normd at hD
  have ho : Odd w.re := Int.odd_iff.mpr hD.1
  have he : Even w.im := Int.even_iff.mpr hD.2.1
  have : Odd (w.re * w.re + w.im * w.im) := (ho.mul ho).add_even (he.mul_right _)
  rw [Zsqrtd.norm_def]
  have h2 : w.re * w.re - -1 * w.im * w.im = w.re * w.re + w.im * w.im := by ring
  rw [h2]; exact Int.odd_iff.mp this

theorem gaussS_split : ∀ m n : ℕ, Nat.Coprime m n → ∀ w ∈ gaussS (m * n),
    ∃ u ∈ gaussS m, ∃ v ∈ gaussS n, w = u * v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n hmn w hw
  obtain ⟨Nw, Dw⟩ := gaussS_spec hw
  have hodd := normdG_norm_odd Dw
  rw [Nw] at hodd
  have peel : ∀ (q : ℕ) (π w' : GaussianInt), π ∈ gaussS q → q ∣ m → 1 < q → w = π * w' → NormdG w' →
      ∃ u ∈ gaussS m, ∃ v ∈ gaussS n, w = u * v := by
    intro q π w' hπ hqm hq1 hwe Dw'
    obtain ⟨Nπ, Dπ⟩ := gaussS_spec hπ
    obtain ⟨m', rfl⟩ := hqm
    have hm'0 : m' ≠ 0 := by rintro rfl; simp at hodd
    have hm'lt : m' < q * m' := by
      have : 0 < m' := Nat.pos_of_ne_zero hm'0
      nlinarith
    have Nw' : Zsqrtd.norm w' = ((m' * n : ℕ) : ℤ) := by
      have h := congrArg Zsqrtd.norm hwe
      rw [Zsqrtd.norm_mul, Nπ, Nw] at h
      push_cast at h ⊢
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      apply mul_left_cancel₀ hq0
      linear_combination -h
    obtain ⟨u', hu', v, hv, rfl⟩ :=
      ih m' hm'lt n (Nat.Coprime.coprime_mul_left hmn) w' (mem_gaussS_of Nw' Dw')
    obtain ⟨Nu', Du'⟩ := gaussS_spec hu'
    refine ⟨π * u', mem_gaussS_of ?_ (normdG_mul Dπ Du'), v, hv, by rw [hwe]; ring⟩
    rw [Zsqrtd.norm_mul, Nπ, Nu']; push_cast; ring
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp at hodd
    · exact ⟨1, mem_gaussS_of (by simp) normdG_one, w, by simpa using hw, by ring⟩
  · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    set p := m.minFac with hpdef
    have hp2 : p ≠ 2 := by
      intro h2
      have h2m : 2 ∣ m := h2 ▸ hpm
      have h3 : (m * n) % 2 = 1 := by omega
      have he : Even (m * n) := (even_iff_two_dvd.mpr h2m).mul_right n
      rw [Nat.even_iff] at he
      omega
    have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · omega
    rcases h13 with h1 | h3
    · obtain ⟨z, hz⟩ := exists_gaussS_split hp h1
      obtain ⟨Nz, Dz⟩ := gaussS_spec hz
      have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
      have hzp : z ∣ (p : GaussianInt) :=
        ⟨star z, by rw [← Zsqrtd.norm_eq_mul_conj, Nz]; norm_cast⟩
      have hdiv : z ∣ w * star w := by
        rw [← Zsqrtd.norm_eq_mul_conj, Nw]
        obtain ⟨k, hk⟩ := hpm
        rw [hk]; push_cast
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hzp _) _
      rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact peel p z v hz hpm hp.one_lt hv (normdG_div Dz (hv ▸ Dw))
      · have Dv : NormdG v := normdG_div Dz (hv ▸ normdG_star Dw)
        have hw' : w = star z * star v := by
          have := congrArg star hv
          rw [star_star, star_mul'] at this
          exact this
        exact peel p (star z) (star v) (star_mem_gaussS hz) hpm hp.one_lt hw' (normdG_star Dv)
    · haveI := Fact.mk hp
      have hsq : w.re ^ 2 + w.im ^ 2 = ((m * n : ℕ) : ℤ) := by rw [← Nw, Zsqrtd.norm_def]; ring
      have hdvd : (p : ℤ) ∣ w.re ^ 2 + w.im ^ 2 := by
        rw [hsq]; obtain ⟨k, hk⟩ := hpm; rw [hk]; push_cast; exact ⟨k * n, by ring⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_dvd h3 hdvd
      set w0 : GaussianInt := ⟨-a, -b⟩ with hw0
      set π : GaussianInt := ⟨-(p : ℤ), 0⟩ with hπdef
      have hwe : w = π * w0 := by
        apply Zsqrtd.ext <;> simp [hπdef, hw0, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hb]
      have Dπ : NormdG π := by
        unfold NormdG Normd; simp only [hπdef]; omega
      have Nπ : Zsqrtd.norm π = ((p ^ 2 : ℕ) : ℤ) := by
        rw [Zsqrtd.norm_def]; simp only [hπdef]; push_cast; ring
      have hp2m : p ^ 2 ∣ m := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) := by
          rw [← Nw, hwe, Zsqrtd.norm_mul, Nπ]; exact dvd_mul_right _ _
        have h2 : p ^ 2 ∣ m * n := Int.natCast_dvd_natCast.mp h1
        exact (Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpm hmn)).dvd_of_dvd_mul_right h2
      exact peel (p ^ 2) π w0 (mem_gaussS_of Nπ Dπ) hp2m (by nlinarith [hp.two_le]) hwe
        (normdG_div Dπ (hwe ▸ Dw))


/- /solve#4 step 11b: THE HECKE COEFFICIENT IS MULTIPLICATIVE. -/
theorem hc_mul {m n : ℕ} (hmn : Nat.Coprime m n) : hc (m * n) = hc m * hc n :=
  hc_mul_of_split hmn (gaussS_split m n hmn)

def hcM : ArithmeticFunction ℤ := ⟨fun n => hc n, hc_even (by decide)⟩

theorem hcM_isMultiplicative : hcM.IsMultiplicative := by
  refine ⟨by show hc 1 = 1; exact hc_one, fun {m n} hmn => ?_⟩
  show hc (m * n) = hc m * hc n
  exact hc_mul hmn


/- /solve#4: hm6 + hrec6 for the peer's E32_weakBSD_close5 - only hprime left. -/
theorem hc_rec_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    hc (p ^ (k + 2)) = hc p * hc (p ^ (k + 1)) - (p : ℤ) * hc (p ^ k) := by
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases h13 with h1 | h3
  · obtain ⟨z, hz⟩ := exists_gaussS_split hp h1
    exact hc_split_rec hp hz k
  · haveI := Fact.mk hp
    rw [hc_inert_step h3, hc_inert_prime h3]
    ring

lemma hcA6_eq_hcM : hcA6 = hcM := by ext n; rfl

theorem hm6 : hcA6.IsMultiplicative := by rw [hcA6_eq_hcM]; exact hcM_isMultiplicative

theorem hrec6 : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ k : ℕ,
    hcA6 (p ^ (k + 2)) = hcA6 p * hcA6 (p ^ (k + 1)) - p * hcA6 (p ^ k) := by
  intro p hp hp2 k
  show hc (p ^ (k + 2)) = hc p * hc (p ^ (k + 1)) - p * hc (p ^ k)
  exact hc_rec_odd p hp hp2 k

/-- WeakBSD for y² = x³ - x from ONE remaining hypothesis: the official coefficient at odd primes. -/
theorem E32_weakBSD_of_hprime
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_close5 hm6 hprime hrec6

/-! /solve step 13 (/kbk rapid r1): #{(x,y) ∈ F_p² : y² = x³ - x} = p for every prime p ≡ 3 mod 4
(so #E32(F_p) = p + 1 and a_p = 0, matching heckeCoeff_eq_zero_of_mod_four). -/
open Finset


theorem charSum_E32_eq_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hch, ZMod.card p]
    exact ZMod.χ₄_nat_three_mod_four hp
  have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
      = ∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 - (-x)) :=
    (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun x => rfl)).symm
  have hT : ∀ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 - (-x))
      = - quadraticChar (ZMod p) (x ^ 3 - x) := by
    intro x
    have : (-x) ^ 3 - (-x) = (-1) * (x ^ 3 - x) := by ring
    rw [this, map_mul, hneg, neg_one_mul]
  rw [Finset.sum_congr rfl (fun x _ => hT x), Finset.sum_neg_distrib] at hS
  linarith

theorem card_affine_E32 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) = p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 - x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 - x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib,
    charSum_E32_eq_zero p hp]
  simp [ZMod.card]
/-! /solve step 14 (/thinkbigger): for EVERY odd prime p, #{(x,y) ∈ F_p² : y² = x³ - x} = p + Σ_x χ(x³ - x)
(the Jacobsthal sum). So a_p(E32) = -Σ_x χ(x³-x) everywhere, and the whole Hecke match reduces to one classical
identity: Jacobsthal(p) = -2a for p = a² + b², a odd, a + b ≡ 1 mod 4. -/
open Finset

theorem card_affine_E32_jacobsthal (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 - x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 - x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

/-- the Jacobsthal sum, computable, for the decide checks -/
def jac (p : ℕ) : ℤ :=
  ∑ x ∈ Finset.range p, (if (x ^ 3 + p * p - x) % p = 0 then 0
    else if ∃ y ∈ Finset.range p, (y * y) % p = (x ^ 3 + p * p - x) % p then 1 else -1)

def heckeC (p : ℕ) : ℤ :=
  ((Finset.Icc (-7 : ℤ) 7 ×ˢ Finset.Icc (-7 : ℤ) 7).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum
    (fun ab => ab.1)

/-- the classical identity, checked at the first p ≡ 1 mod 4: -Jacobsthal(p) = Hecke coefficient -/
theorem jacobsthal_eq_hecke_small :
    -jac 5 = heckeC 5 ∧ -jac 13 = heckeC 13 ∧ -jac 17 = heckeC 17 ∧ -jac 29 = heckeC 29 ∧
    -jac 37 = heckeC 37 ∧ -jac 41 = heckeC 41 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
/-! /solve step 16 (/thinkbigger): the Jacobsthal sum of y² = x³ - x is EVEN for every odd prime p
(so a_p(E32) = -S is even, as a_p = 2a requires). Mod 2 the sum counts x with x³ - x ≠ 0, i.e. p - 3. -/
open Finset

lemma roots_E32 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)) = {0, 1, -1} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
  rw [this, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact or_assoc

lemma card_roots_E32 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)).card = 3 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h1 : (1 : ZMod p) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hch).symm
  rw [roots_E32 p hp2]
  refine Finset.card_eq_three.mpr ⟨0, 1, -1, zero_ne_one, ?_, h1, rfl⟩
  rw [Ne, eq_neg_iff_add_eq_zero, zero_add]; exact one_ne_zero

theorem jacobsthal_even (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Even (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)) := by
  have key : ∀ c : ZMod p, Even (quadraticChar (ZMod p) c - if c = 0 then 0 else 1) := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · rcases quadraticChar_dichotomy hc with h | h <;> simp [h, hc]
  have hsplit : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
      = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - x) - if x ^ 3 - x = 0 then 0 else 1)
        + ∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1) := by
    rw [← Finset.sum_add_distrib]; simp
  have hind : ∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1) = (p : ℤ) - 3 := by
    have hc : (univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card = p - 3 := by
      have h : (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)).card
          + (univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card = (univ : Finset (ZMod p)).card := by
        exact Finset.card_filter_add_card_filter_not _
      rw [card_roots_E32 p hp2, card_univ, ZMod.card] at h
      omega
    have hp3 : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le; omega
    rw [show (∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1))
        = ((univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card : ℤ) by
      rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl (fun x _ => ?_); split_ifs <;> simp_all]
    rw [hc]; push_cast [Nat.cast_sub hp3]; ring
  rw [hsplit, hind]
  refine (Finset.even_sum _ (fun x _ => key _)).add ?_
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact ⟨k - 1, by rw [hk]; push_cast; ring⟩
/-! /solve step 17 (/jspace): the twist law of the Jacobsthal sums S(t) = Σ_x χ(x³ - t x):
S(t·u²) = χ(u)·S(t) for every unit u. Corollary: for the congruent-number curves y² = x³ - n² x,
S(n²) = χ(n)·S(1), so every twist's a_p is ±a_p(E32). -/
open Finset

noncomputable def S (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * x)

theorem S_twist (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    S p (t * u ^ 2) = quadraticChar (ZMod p) u * S p t := by
  unfold S
  have hre : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * u ^ 2 * x)
      = ∑ y : ZMod p, quadraticChar (ZMod p) ((u * y) ^ 3 - t * u ^ 2 * (u * y)) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ (fun y => rfl)).symm
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e : (u * y) ^ 3 - t * u ^ 2 * (u * y) = u ^ 2 * (u * (y ^ 3 - t * y)) := by ring
  rw [e, map_mul, map_mul, map_pow, quadraticChar_sq_one hu, one_mul]

theorem S_congruent_twist (p : ℕ) [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    S p (n ^ 2) = quadraticChar (ZMod p) n * S p 1 := by
  have := S_twist p 1 n hn
  rwa [one_mul] at this
/-! /solve step 19 (/kbk rapid r1): the inner lemma of the Jacobsthal second moment:
Σ_t χ((a - t)(b - t)) = -1 for a ≠ b (any finite field of odd characteristic). -/
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- s ↦ 1 - c·s⁻¹ is a bijection of F (with Lean's 0⁻¹ = 0, 0 ↦ 1). -/
def shiftInvEquiv (c : F) (hc : c ≠ 0) : F ≃ F where
  toFun s := 1 - c * s⁻¹
  invFun v := c * (1 - v)⁻¹
  left_inv s := by
    by_cases hs : s = 0
    · simp [hs]
    · simp only [sub_sub_cancel, mul_inv, inv_inv]; field_simp
  right_inv v := by
    by_cases hv : v = 1
    · simp [hv]
    · have h1 : (1 - v) ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      simp only [mul_inv, inv_inv]; field_simp; ring

theorem sum_quadraticChar_mul_shift (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ s : F, quadraticChar F (s * (s - c)) = -1 := by
  have hterm : ∀ s : F, quadraticChar F (s * (s - c))
      = quadraticChar F (1 - c * s⁻¹) - if s = 0 then 1 else 0 := by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · have e : s * (s - c) = s ^ 2 * (1 - c * s⁻¹) := by field_simp
      rw [e, map_mul, map_pow, quadraticChar_sq_one hs, one_mul]; simp [hs]
  have hsum : ∑ x : F, quadraticChar F (1 - c * x⁻¹) = ∑ v : F, quadraticChar F v :=
    Fintype.sum_equiv (shiftInvEquiv c hc) _ _ (fun s => rfl)
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib, hsum,
    quadraticChar_sum_zero hF]
  simp

theorem sum_quadraticChar_two_roots (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ t : F, quadraticChar F ((a - t) * (b - t)) = -1 := by
  have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [← sum_quadraticChar_mul_shift hF hc]
  exact (Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun s => by
    simp only [Equiv.coe_addLeft]; congr 1; ring)).symm

/-! /solve step 20 (/thinkbigger): Jacobsthal SECOND MOMENT for y² = x³ - t x over F_p:
Σ_t S(t)² = p (p - 1) (1 + χ(-1))  - i.e. 2p(p-1) for p ≡ 1 mod 4. With S_twist (s23) this is the two-square
identity (S(1)/2)² + (S(r)/2)² = p. -/

lemma inner_t_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    ∑ t : ZMod p, quadraticChar (ZMod p) ((x ^ 2 - t) * (y ^ 2 - t))
      = if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  split_ifs with h
  · rw [h]
    have hterm : ∀ t : ZMod p, quadraticChar (ZMod p) ((y ^ 2 - t) * (y ^ 2 - t))
        = 1 - if t = y ^ 2 then 1 else 0 := by
      intro t
      by_cases ht : t = y ^ 2
      · simp [ht]
      · rw [← sq, quadraticChar_sq_one' (sub_ne_zero.mpr (Ne.symm ht))]; simp [ht]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
    simp [ZMod.card]
  · exact sum_quadraticChar_two_roots hch h

lemma diag_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ y : ZMod p, (if x ^ 2 = y ^ 2 then quadraticChar (ZMod p) x * quadraticChar (ZMod p) y else 0)
      = if x = 0 then 0 else 1 + quadraticChar (ZMod p) (-1) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  by_cases hx : x = 0
  · subst hx; simp
  · rw [if_neg hx, ← Finset.sum_filter]
    have hfil : (Finset.univ.filter (fun y : ZMod p => x ^ 2 = y ^ 2)) = {x, -x} := by
      ext y; simp [eq_comm (a := x ^ 2), sq_eq_sq_iff_eq_or_eq_neg]
    have hne : x ≠ -x := by
      intro h; apply hx
      have : (2 : ZMod p) * x = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd h2 (Ring.two_ne_zero hch)
      · exact h2
    rw [hfil, Finset.sum_pair hne, ← map_mul, ← map_mul, show x * x = x ^ 2 by ring,
      show x * -x = (-1) * x ^ 2 by ring, map_mul, quadraticChar_sq_one' hx, mul_one]

theorem jacobsthal_second_moment (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * x)) ^ 2
      = (p : ℤ) * (p - 1) * (1 + quadraticChar (ZMod p) (-1)) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ := quadraticChar (ZMod p) with hχ
  have step1 : ∀ t : ZMod p, (∑ x : ZMod p, χ (x ^ 3 - t * x)) ^ 2
      = ∑ x : ZMod p, ∑ y : ZMod p, χ x * χ y * χ ((x ^ 2 - t) * (y ^ 2 - t)) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun t _ => step1 t), Finset.sum_comm]
  have step2 : ∀ x : ZMod p, ∑ t : ZMod p, ∑ y : ZMod p, χ x * χ y * χ ((x ^ 2 - t) * (y ^ 2 - t))
      = ∑ y : ZMod p, χ x * χ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, inner_t_sum p hp2 x y]
  rw [Finset.sum_congr rfl (fun x _ => step2 x)]
  have step3 : ∀ x : ZMod p, ∑ y : ZMod p, χ x * χ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1)
      = (p : ℤ) * (∑ y : ZMod p, (if x ^ 2 = y ^ 2 then χ x * χ y else 0)) - χ x * ∑ y : ZMod p, χ y := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun x _ => step3 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    quadraticChar_sum_zero hch]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_congr rfl (fun x _ => diag_sum p hp2 x)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hc]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  push_cast [Nat.cast_sub hp1]
  ring

/-! /solve step 21 (/winner): JACOBSTHAL'S TWO-SQUARE IDENTITY for y² = x³ - x, every prime p ≡ 1 mod 4:
S(1)² + S(r)² = 4p for any non-residue r  (so (S(1)/2)² + (S(r)/2)² = p and |a_p(E32)| = |S(1)| = 2|a|). -/

lemma sum_sq_fiber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (f : ZMod p → ℤ) :
    ∑ u : ZMod p, f (u ^ 2) = ∑ t : ZMod p, (quadraticChar (ZMod p) t + 1) * f t := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := fun u : ZMod p => u ^ 2)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  have h := quadraticChar_card_sqrts hch t
  rw [← h]; congr 2; ext y; simp

lemma S_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : S p 0 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold S
  have : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 0 * x) = quadraticChar (ZMod p) x := by
    intro x
    rw [zero_mul, sub_zero, map_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun x _ => this x), quadraticChar_sum_zero hch]

theorem jacobsthal_two_squares (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp4 : quadraticChar (ZMod p) (-1) = 1) {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1) :
    S p 1 ^ 2 + S p r ^ 2 = 4 * p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hr0 : r ≠ 0 := by intro h; rw [h, quadraticChar_zero] at hr; norm_num at hr
  set χ := quadraticChar (ZMod p)
  -- the second moment in S-notation
  have hM : ∑ t : ZMod p, S p t ^ 2 = 2 * p * (p - 1) := by
    have := jacobsthal_second_moment p hp2
    rw [hp4] at this; unfold S; rw [this]; ring
  -- squares: Σ_u S(u²)² = (p-1) S(1)²
  have hA : ∑ u : ZMod p, S p (u ^ 2) ^ 2 = (p - 1) * S p 1 ^ 2 := by
    have : ∀ u : ZMod p, S p (u ^ 2) ^ 2 = (1 - if u = 0 then 1 else 0) * S p 1 ^ 2 := by
      intro u
      by_cases hu : u = 0
      · simp [hu, S_zero p hp2]
      · have h := S_twist p 1 u hu
        rw [one_mul] at h
        rw [h, mul_pow, quadraticChar_sq_one hu]; simp [hu]
    rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [ZMod.card]
  -- non-squares: Σ_u S(r u²)² = (p-1) S(r)²
  have hB : ∑ u : ZMod p, S p (r * u ^ 2) ^ 2 = (p - 1) * S p r ^ 2 := by
    have : ∀ u : ZMod p, S p (r * u ^ 2) ^ 2 = (1 - if u = 0 then 1 else 0) * S p r ^ 2 := by
      intro u
      by_cases hu : u = 0
      · simp [hu, S_zero p hp2]
      · rw [S_twist p r u hu, mul_pow, quadraticChar_sq_one hu]; simp [hu]
    rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [ZMod.card]
  -- fibres: Σ_u f(u²) = Σ (χt+1) f t ; Σ_u f(r u²) = Σ (1-χt) f t
  have hA' := sum_sq_fiber p hp2 (fun t => S p t ^ 2)
  have hB' : ∑ u : ZMod p, S p (r * u ^ 2) ^ 2 = ∑ t : ZMod p, (1 - χ t) * S p t ^ 2 := by
    rw [sum_sq_fiber p hp2 (fun t => S p (r * t) ^ 2)]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ r hr0) _ (fun y => (1 - χ y) * S p y ^ 2) (fun t => ?_)
    change _ = (1 - χ (r * t)) * S p (r * t) ^ 2
    have : χ (r * t) = - χ t := by rw [map_mul, hr]; ring
    rw [this]; ring
  have key : (p - 1 : ℤ) * (S p 1 ^ 2 + S p r ^ 2) = (p - 1) * (4 * p) := by
    have e1 := hA.symm.trans hA'
    have e2 := hB.symm.trans hB'
    have : (p - 1 : ℤ) * S p 1 ^ 2 + (p - 1) * S p r ^ 2 = 2 * ∑ t : ZMod p, S p t ^ 2 := by
      rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_); ring
    rw [hM] at this; linarith
  have hp1 : (p - 1 : ℤ) ≠ 0 := by
    have := (Fact.out : p.Prime).two_le; omega
  exact mul_left_cancel₀ hp1 key
/-! /solve#2 step 3 (/jspace): 2Q = (0,0) for Q = (i, 1 - i) on y² = x³ - x (i² = -1), in Mathlib's point group. -/
open WeierstrassCurve WeierstrassCurve.Affine

def E32 (F : Type*) [Field F] : WeierstrassCurve.Affine F := ⟨0, 0, 0, -1, 0⟩

variable {F : Type*} [Field F] [DecidableEq F]

lemma one_sub_i_ne (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) : (1 - i) ≠ 0 := by
  intro h'; have : i = 1 := by linear_combination -h'
  rw [this] at hi; exact h2 (by linear_combination hi)

theorem E32_nonsingular_i (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (E32 F).Nonsingular i (1 - i) := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp only [E32]; linear_combination (1 - i) * hi, Or.inr ?_⟩
  simp only [E32]
  intro h
  apply one_sub_i_ne h2 hi
  have : (2 : F) * (1 - i) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2

theorem E32_nonsingular_zero (h2 : (2 : F) ≠ 0) : (E32 F).Nonsingular 0 0 := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp [E32], Or.inl ?_⟩
  simp [E32]

/-- the doubling slope at Q -/
lemma slope_Q (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (E32 F).slope i i (1 - i) (1 - i) = -2 / (1 - i) := by
  have hn : (1 - i) ≠ (E32 F).negY i (1 - i) := by
    simp only [negY, E32]
    intro h; apply one_sub_i_ne h2 hi
    have : (2 : F) * (1 - i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  rw [slope_of_Y_ne rfl hn]
  have hd : (1 - i) - (E32 F).negY i (1 - i) = 2 * (1 - i) := by simp only [negY, E32]; ring
  rw [hd]
  simp only [E32]
  have hne := one_sub_i_ne h2 hi
  field_simp
  linear_combination (3 : F) * hi

theorem two_Q (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (Point.some i (1 - i) (E32_nonsingular_i h2 hi) + Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_zero h2) := by
  have hxy : ¬(i = i ∧ (1 - i) = (E32 F).negY i (1 - i)) := by
    rintro ⟨-, h⟩
    simp only [negY, E32] at h
    apply one_sub_i_ne h2 hi
    have : (2 : F) * (1 - i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  rw [Point.add_some hxy]
  have hne := one_sub_i_ne h2 hi
  have hX : (E32 F).addX i i ((E32 F).slope i i (1 - i) (1 - i)) = 0 := by
    rw [slope_Q h2 hi]; simp only [addX, E32]; field_simp; linear_combination (4 - 2 * i) * hi
  have hY : (E32 F).addY i i (1 - i) ((E32 F).slope i i (1 - i) (1 - i)) = 0 := by
    rw [addY, negAddY, hX, slope_Q h2 hi]; simp only [negY, E32]; field_simp
    linear_combination (-1 : F) * hi
  simp only [hX, hY]

theorem E32_nonsingular_root (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    (E32 F).Nonsingular e 0 := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp only [E32]; linear_combination -he, Or.inl ?_⟩
  simp only [E32]; intro h; apply hd; linear_combination -h

theorem E32_root_self_neg (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    -(Point.some e 0 (E32_nonsingular_root h2 he hd) : (E32 F).Point) = Point.some e 0 (E32_nonsingular_root h2 he hd) := by
  rw [Point.neg_some]
  congr 1
  simp [negY, E32]

theorem E32_root_two_torsion (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    (2 : ℕ) • (Point.some e 0 (E32_nonsingular_root h2 he hd) : (E32 F).Point) = 0 := by
  rw [two_nsmul]
  nth_rewrite 1 [← E32_root_self_neg h2 he hd]
  exact neg_add_cancel _

/-! /solve#2 step 5 (/jspace): 8 ∣ Nat.card of Mathlib's point group of y² = x³ - x over any field with 2 ≠ 0 that
contains i with i² = -1. S = ⟨Q⟩ has order 4; T₁ = (1,0) ∉ S has order 2 in E/S. -/

section eight
variable (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1)

lemma e0 : (0 : F) ^ 3 - 0 = 0 := by ring
lemma e1 : (1 : F) ^ 3 - 1 = 0 := by ring
lemma d0 : 3 * (0 : F) ^ 2 - 1 ≠ 0 := by norm_num
lemma d1 (h2 : (2 : F) ≠ 0) : 3 * (1 : F) ^ 2 - 1 ≠ 0 := by
  intro h; apply h2; linear_combination h

/-- Q has additive order 4. -/
theorem addOrderOf_Q :
    addOrderOf (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 4 := by
  have hT0 : (Point.some 0 0 (E32_nonsingular_zero h2) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_root h2 e0 d0) := rfl
  have h2Q : (2 : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_zero h2) := by
    rw [two_nsmul, two_Q h2 hi]
  have h4Q : (2 ^ (1 + 1) : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 0 := by
    rw [show (2 ^ (1 + 1) : ℕ) = 2 * 2 by norm_num, mul_nsmul, h2Q, hT0, E32_root_two_torsion h2 e0 d0]
  have hn : ¬ (2 ^ 1 : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 0 := by
    rw [pow_one, h2Q]; exact Point.some_ne_zero _
  have := addOrderOf_eq_prime_pow (p := 2) hn h4Q
  simpa using this

/-- T₁ = (1, 0) is not a multiple of Q. -/
theorem T1_not_mem :
    (Point.some 1 0 (E32_nonsingular_root h2 e1 (d1 h2)) : (E32 F).Point) ∉
      AddSubgroup.zmultiples (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) := by
  set Q : (E32 F).Point := Point.some i (1 - i) (E32_nonsingular_i h2 hi)
  intro hm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have hord : addOrderOf Q = 4 := addOrderOf_Q h2 hi
  have hk4 : k • Q = (k % 4) • Q := by
    have := mod_addOrderOf_zsmul Q k; rw [hord] at this; exact this.symm
  have hi1 : i ≠ 1 := by
    intro h; rw [h] at hi; apply h2; linear_combination hi
  rw [hk4] at hk
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] at hk
  · simp at hk
  · simp only [one_zsmul, Q] at hk
    exact hi1 (Point.some.inj hk).1
  · have : (2 : ℤ) • Q = Point.some 0 0 (E32_nonsingular_zero h2) := by
      rw [show (2 : ℤ) • Q = (2 : ℕ) • Q by norm_cast, two_nsmul, two_Q h2 hi]
    rw [this] at hk
    exact zero_ne_one (Point.some.inj hk).1
  · have : (3 : ℤ) • Q = -Q := by
      have h4 : (4 : ℤ) • Q = 0 := by
        have := addOrderOf_nsmul_eq_zero Q; rw [hord] at this; exact_mod_cast this
      have : (3 : ℤ) • Q = (4 : ℤ) • Q - Q := by rw [sub_eq_add_neg, ← neg_one_zsmul, ← add_zsmul]; norm_num
      rw [this, h4, zero_sub]
    rw [this, Point.neg_some] at hk
    exact hi1 (Point.some.inj hk).1

/-- 8 divides the size of the point group. -/
theorem eight_dvd_card_points (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    8 ∣ Nat.card (E32 F).Point := by
  set Q : (E32 F).Point := Point.some i (1 - i) (E32_nonsingular_i h2 hi)
  set S := AddSubgroup.zmultiples Q
  set T : (E32 F).Point := Point.some 1 0 (E32_nonsingular_root h2 e1 (d1 h2))
  have hS : Nat.card S = 4 := by rw [Nat.card_zmultiples, addOrderOf_Q h2 hi]
  have hTq : addOrderOf (QuotientAddGroup.mk T : (E32 F).Point ⧸ S) = 2 := by
    apply addOrderOf_eq_prime
    · rw [two_nsmul, ← QuotientAddGroup.mk_add, ← two_nsmul, E32_root_two_torsion h2 e1 (d1 h2)]; rfl
    · intro h
      exact T1_not_mem h2 hi ((QuotientAddGroup.eq_zero_iff T).mp h)
  have hdq : 2 ∣ Nat.card ((E32 F).Point ⧸ S) := hTq ▸ addOrderOf_dvd_natCard _
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S, hS]
  obtain ⟨m, hm⟩ := hdq
  exact ⟨m, by rw [hm]; ring⟩
end eight

/-! /solve#2 step 6 (/thinkbigger): 8 ∣ #E32(F_p) for EVERY prime p ≡ 1 mod 4, on Mathlib's point type over ZMod p. -/

theorem eight_dvd_card_points_zmod (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    8 ∣ Nat.card (E32 (ZMod p)).Point := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨i, hi⟩ := hsq
  exact eight_dvd_card_points h2 (i := i) (by rw [hi]; ring)
/-! sign of a_p(E32), arithmetic half: if p = a² + b² (a odd, b even, a + b ≡ 1 mod 4) and c = ±2a with
c ≡ p + 1 (mod 8)  [which is 8 ∣ #E = p + 1 - c], then c = 2a. So 8 ∣ #E(F_p) is exactly the missing sign. -/

lemma key8 : ∀ x y : ZMod 8, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) → (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) →
    (x + y = 1 ∨ x + y = 5) → -2 * x - (x ^ 2 + y ^ 2 + 1) ≠ 0 := by decide

lemma zmod8_cases (a : ℤ) : (a : ZMod 8) = ((a % 8 : ℤ) : ZMod 8) := by
  have h := ZMod.intCast_mod a 8
  push_cast at h
  exact h.symm

theorem sign_from_mod8 (a b c : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) (hab : (a + b) % 4 = 1)
    (hc : c = 2 * a ∨ c = -2 * a) (h8 : (8 : ℤ) ∣ c - (a ^ 2 + b ^ 2 + 1)) : c = 2 * a := by
  rcases hc with h | h
  · exact h
  · exfalso
    subst h
    have hz : ((-2 * a - (a ^ 2 + b ^ 2 + 1) : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
    push_cast at hz
    have hx : (a : ZMod 8) = 1 ∨ (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 5 ∨ (a : ZMod 8) = 7 := by
      rw [zmod8_cases a]
      have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hy : (b : ZMod 8) = 0 ∨ (b : ZMod 8) = 2 ∨ (b : ZMod 8) = 4 ∨ (b : ZMod 8) = 6 := by
      rw [zmod8_cases b]
      have : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hs : (a : ZMod 8) + (b : ZMod 8) = 1 ∨ (a : ZMod 8) + (b : ZMod 8) = 5 := by
      rw [← Int.cast_add, zmod8_cases (a + b)]
      have : (a + b) % 8 = 1 ∨ (a + b) % 8 = 5 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    exact key8 _ _ hx hy hs hz

/- /solve#4 step 3 (/jspace): SPLIT-PRIME VALUE FROM JACOBSTHAL - for p prime, any integers S1, Sr with
   S1² + Sr² = 4p, S1 even and 8 ∣ p + 1 + S1 force hc p = -S1. (Instantiated by s28 / s22 / t6+join5 / s20.) -/
lemma mod8_key : ∀ x y : ZMod 8, x ^ 2 + y ^ 2 + 1 + 2 * x = 0 →
    (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧ (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) := by decide

theorem hc_split_from_jacobsthal {p : ℕ} (hp : p.Prime) {S1 Sr : ℤ}
    (h4 : S1 ^ 2 + Sr ^ 2 = 4 * p) (he : Even S1) (h8 : (8 : ℤ) ∣ (p : ℤ) + 1 + S1) :
    hc p = -S1 := by
  obtain ⟨x, hx⟩ := he
  have hS1 : S1 = 2 * x := by rw [hx]; ring
  have hSr : Even Sr := by
    have : Even (Sr ^ 2) := ⟨2 * p - 2 * x ^ 2, by rw [hS1] at h4; linarith⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨y', hy'⟩ := hSr
  have hxy : x ^ 2 + y' ^ 2 = (p : ℤ) := by rw [hS1, hy'] at h4; nlinarith
  -- parities mod 8
  have h8' : ((x ^ 2 + y' ^ 2 + 1 + 2 * x : ℤ) : ZMod 8) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
    rw [hxy, ← hS1]; exact h8
  push_cast at h8'
  obtain ⟨hxo, hye⟩ := mod8_key _ _ h8'
  have hxodd : x % 2 = 1 := by
    rw [zmod8_cases x] at hxo
    have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
      have h := Int.emod_nonneg x (by norm_num : (8:ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos x (by norm_num : (0:ℤ) < 8)
      interval_cases hm : x % 8 <;> simp_all <;> revert hxo <;> decide
    omega
  have hyeven : y' % 2 = 0 := by
    rw [zmod8_cases y'] at hye
    have : y' % 8 = 0 ∨ y' % 8 = 2 ∨ y' % 8 = 4 ∨ y' % 8 = 6 := by
      have h := Int.emod_nonneg y' (by norm_num : (8:ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos y' (by norm_num : (0:ℤ) < 8)
      interval_cases hm : y' % 8 <;> simp_all <;> revert hye <;> decide
    omega
  -- a normalized z of norm p
  obtain ⟨z, hz⟩ : ∃ z, z ∈ gaussS p := by
    rcases exists_normalized_rotation x y' (by omega) with hN | hN | hN | hN
    · exact ⟨_, toG_mem_gaussS hxy hN⟩
    · exfalso; unfold Normd at hN; omega
    · exact ⟨_, toG_mem_gaussS (by linarith [hxy] : (-x) ^ 2 + (-y') ^ 2 = (p : ℤ)) hN⟩
    · exfalso; unfold Normd at hN; omega
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  have hpm := two_sq_odd_eq hp hz hxy hxodd hyeven
  have hre : z.re * z.re + z.im * z.im = (p : ℤ) := by
    have := Nz; rw [Zsqrtd.norm_def] at this; linarith
  unfold NormdG Normd at Dz
  have hsign := sign_from_mod8 z.re z.im (-S1) Dz.1 Dz.2.1 Dz.2.2
    (by rcases hpm with h | h <;> [right; left] <;> rw [hS1, h] <;> ring)
    (by
      have : -S1 - (z.re ^ 2 + z.im ^ 2 + 1) = -((p : ℤ) + 1 + S1) := by nlinarith [hre]
      rw [this]; exact (Int.dvd_neg).mpr h8)
  rw [hc_prime_eq_two_re hp hz, ← hsign]


/- /solve#4 step 4 (/thinkbigger): THE SPLIT-PRIME COEFFICIENT, unconditional. For every prime p ≡ 1 mod 4:
   hc p = p - #{(x,y) ∈ F_p² : y² = x³ - x}  (= the official a_p). -/
theorem card_point_eq_card_equation_add_one' {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  rw [Nat.card_congr W.nonsingularPointEquiv]
  have : {xy : F × F // W.Nonsingular xy.1 xy.2} ≃ {xy : F × F // W.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => (W.equation_iff_nonsingular).symm)
  change Nat.card (Option {xy : F × F // W.Nonsingular xy.1 xy.2}) = _
  classical
  rw [Nat.card_congr this.optionCongr, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

theorem hc_split_prime (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    hc p = (p : ℤ) - ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set S1 : ℤ := ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) with hS1
  have haff := card_affine_E32_jacobsthal p hp2
  rw [← hS1] at haff
  -- (1) two squares
  have hm1 : quadraticChar (ZMod p) (-1) = 1 := by
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
  obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one hch
  have h4 := jacobsthal_two_squares p hp2 hm1 hr
  have hS1eq : S p 1 = S1 := by simp [S, hS1]
  rw [hS1eq] at h4
  -- (2) even
  have he : Even S1 := jacobsthal_even p hp2
  -- (3) 8 | p + 1 + S1 via the point count
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hch
  haveI : (E32 (ZMod p)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : (E32 (ZMod p)).Δ = 64 := by
      simp [E32, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]; ring
    rw [hΔ, isUnit_iff_ne_zero, show (64 : ZMod p) = 2 ^ 6 by norm_num]
    exact pow_ne_zero _ h2
  have h8n := eight_dvd_card_points_zmod p hp4
  rw [card_point_eq_card_equation_add_one'] at h8n
  have hcount : Nat.card {xy : ZMod p × ZMod p // (E32 (ZMod p)).Equation xy.1 xy.2}
      = (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card := by
    have hiff : ∀ xy : ZMod p × ZMod p, (E32 (ZMod p)).Equation xy.1 xy.2 ↔ xy.2 ^ 2 = xy.1 ^ 3 - xy.1 := by
      intro xy
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [E32]; constructor <;> intro h <;> linear_combination h
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcount] at h8n
  have h8 : (8 : ℤ) ∣ (p : ℤ) + 1 + S1 := by
    have := Int.natCast_dvd_natCast.mpr h8n
    push_cast at this
    rw [haff] at this
    convert this using 1; ring
  rw [hc_split_from_jacobsthal hp.out h4 he h8, haff]
  ring


/- /solve#4 step 14: hprime reduced to ONE official-side bridge - the point count. -/
theorem hcA6_odd_prime (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    hcA6 p = (p : ℤ) - ((Finset.univ.filter
      (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) := by
  rw [show hcA6 p = hc p from rfl]
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases h13 with h1 | h3
  · exact hc_split_prime p h1
  · rw [hc_inert_prime h3, card_affine_E32 p h3]; ring

theorem E32_weakBSD_of_count
    (hcount : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → E32Q.LFunction p = (p : ℤ) - ((Finset.univ.filter
      (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_hprime (fun p hp hp2 => by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [hcount p hp2, hcA6_odd_prime p hp2])


/- /solve#4 step 18 (/thinkbigger): E32-SPECIALIZED INTEGRALITY - for a model with a1 = a2 = a3 = a6 = 0,
   a4 = -1 (y² = x³ - x), the shifts t and r of any change to another integral model with v(u) = 1 are
   integral using ONLY v(2) = 1 (no v(3): covers p = 3). -/
theorem val_le_one_of_cube_sub' {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {x : K} (h : v (x ^ 3 - x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h13 : v x ^ 1 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h13
  have hlt : v (-x) < v (x ^ 3) := by rwa [Valuation.map_neg, map_pow]
  have heq : v (x ^ 3 + -x) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hlt
  rw [← sub_eq_add_neg, map_pow] at heq
  rw [heq] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx h13) h) (lt_irrefl 1)

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

local notation "v" => valuation K (maximalIdeal R)

theorem valuation_t_le_one_E32 (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.t ≤ 1 := by
  have key : (2 : K) * C.t = (C.u : K) ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ := by
    rw [variableChange_a₃]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₃ + C.r * W.a₁ + 2 * C.t) *
      (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K) + ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 2) * this
  rw [ha1, ha3, mul_zero, sub_zero, sub_zero] at key
  have hle : v ((2 : K) * C.t) ≤ 1 := by
    rw [key, map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₃_le_one R (C • W)
  rwa [map_mul, h2, one_mul] at hle

theorem valuation_r_le_one_E32 (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha4 : W.a₄ = -1) (ha6 : W.a₆ = 0)
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.r ≤ 1 := by
  have ht := valuation_t_le_one_E32 R W C ha1 ha3 hu h2
  have key : C.r ^ 3 - C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by
    rw [variableChange_a₆, ha1, ha2, ha3, ha4, ha6]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    have h6 : ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 6 = 1 := by rw [this, one_pow]
    linear_combination (-(C.r ^ 3 - C.r - C.t ^ 2)) * h6
  apply val_le_one_of_cube_sub' v
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, hu, one_pow, one_mul]
    rw [← integralModel_a₆_eq R (C • W)]; exact valuation_le_one _ _
  · rw [map_pow]; exact pow_le_one₀ zero_le' ht

end WeierstrassCurve


/-! /solve#4 kbk r1: join5's minimal-model chain CLONED for E32-shaped curves - h3 replaced by the
coefficient shape (a1=a2=a3=a6=0, a4=-1), so p = 3 is covered. -/
section JoinE32
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_integral_variableChange_E32 (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha4 : W.a₄ = -1) (ha6 : W.a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r
    (valuation_r_le_one_E32 R W C ha1 ha2 ha3 ha4 ha6 hu h2)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one_E32 R W C ha1 ha3 hu h2)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

theorem card_reduction_minimal_eq_E32 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0)
    (ha4 : (W'⁄K).a₄ = -1) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        ((C • (W'⁄K)).reduction R).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W'.map (IsLocalRing.residue R)).toAffine.Equation xy.1 xy.2} := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange_E32 R (W'⁄K) C ha1 ha2 ha3 ha4 ha6 hW hCW h2
  rw [reduction_variableChange_eq R W' C']
  exact card_solutions_variableChange _ _

theorem card_point_reduction_minimal_eq_E32 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0)
    (ha4 : (W'⁄K).a₄ = -1) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    card_reduction_minimal_eq_E32 R W' C ha1 ha2 ha3 ha4 ha6 hW hCW h2]

theorem card_point_minimal_reduction_E32 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0)
    (ha4 : (W'⁄K).a₄ = -1) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_minimal_eq_E32 R W' (exists_isMinimal R (W'⁄K)).choose ha1 ha2 ha3 ha4 ha6
    hW (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2

end JoinE32

open IsDedekindDomain in
theorem WeierstrassCurve.LFunction_apply_prime_of_good (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)) :
    E.LFunction (Rat.HeightOneSpectrum.primesEquiv v : ℕ) =
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) + 1 -
        Nat.card (((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  set p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ) with hp_def
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_prime_single _ ?hf ?h1 hp v ?h0]
  · have := WeierstrassCurve.localEulerFactor_apply_card_of_good (v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) hgood (hq v)
    rwa [hcard v] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨k, hk⟩
    rw [hcard w] at hk
    have := (Nat.Prime.pow_eq_iff hp).1 hk
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext this.1))

/- /solve run 7 step 1 (/impossible): E32's a_p at EVERY odd prime = p + 1 - #(Mathlib's reduction). -/
theorem E32_ap_formula (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E32Q.LFunction p = (p : ℤ) + 1 -
      Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    rw [int_mem_place_iff, hpv]
    intro hd
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast hd))
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E32Q v (E32_good_at_odd v hodd)
  rw [hpv] at h
  exact h

/-! /solve#4 step 15 (/jspace): the point count is invariant under a field isomorphism - transports
#Point(reduction over the residue field) to the count over ZMod p. -/
open WeierstrassCurve

theorem card_equation_map_ringEquiv {F G : Type*} [Field F] [Field G] (e : F ≃+* G)
    (W : WeierstrassCurve F) :
    Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : G × G // (W.map (e : F →+* G)).toAffine.Equation xy.1 xy.2} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) (fun xy => ?_)
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  exact (Affine.map_equation (W := W.toAffine) (f := (e : F →+* G)) e.injective xy.1 xy.2).symm

theorem card_point_eq_equation_succ {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (V : WeierstrassCurve K) [V.IsElliptic] :
    Nat.card V.toAffine.Point = Nat.card {xy : K × K // V.toAffine.Equation xy.1 xy.2} + 1 := by
  rw [Nat.card_congr V.toAffine.nonsingularPointEquiv]
  have : {xy : K × K // V.toAffine.Nonsingular xy.1 xy.2} ≃ {xy : K × K // V.toAffine.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => (V.toAffine.equation_iff_nonsingular).symm)
  change Nat.card (Option {xy : K × K // V.toAffine.Nonsingular xy.1 xy.2}) = _
  classical
  rw [Nat.card_congr this.optionCongr, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

theorem card_point_map_ringEquiv {F G : Type*} [Field F] [Field G] [Fintype F] [Fintype G]
    [DecidableEq F] [DecidableEq G] (e : F ≃+* G) (W : WeierstrassCurve F) [W.IsElliptic]
    [(W.map (e : F →+* G)).IsElliptic] :
    Nat.card W.toAffine.Point = Nat.card (W.map (e : F →+* G)).toAffine.Point := by
  rw [card_point_eq_equation_succ W, card_point_eq_equation_succ (W.map (e : F →+* G)),
    card_equation_map_ringEquiv e W]


/- /solve#4 step 16 (/thinkbigger): a finite field of prime cardinality p IS ZMod p (ring iso), so point counts
   over the residue field transport to ZMod p (with card_point_map_ringEquiv). -/
noncomputable def ringEquivZModOfCard {K : Type*} [Field K] [Fintype K] {p : ℕ} [hp : Fact p.Prime]
    (hK : Fintype.card K = p) : K ≃+* ZMod p :=
  haveI : CharP K p := charP_of_card_eq_prime hK
  (ZMod.ringEquiv K hK).symm

theorem card_point_eq_zmod {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [Fact p.Prime]
    (hK : Fintype.card K = p) (W : WeierstrassCurve K) [W.IsElliptic]
    [(W.map (ringEquivZModOfCard hK : K →+* ZMod p)).IsElliptic] :
    Nat.card W.toAffine.Point = Nat.card (W.map (ringEquivZModOfCard hK : K →+* ZMod p)).toAffine.Point :=
  card_point_map_ringEquiv (ringEquivZModOfCard hK) W


/- /solve run 7 step 2 (/thinkbigger): the reduction count at every prime p >= 5 is the ZMod p count + 1. -/
open WeierstrassCurve IsDedekindDomain in
theorem E32_red_count_odd (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E32Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have hgood := E32_good_at_odd w hodd
  have h64 : ((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    apply hodd
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    exact w.isPrime.mem_of_pow_mem 6 this
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩
  have hEq : W'.baseChange K = E32Q.baseChange K := by
    ext <;> simp [W', E32Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map]
  have h64p : (64 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow this))
  have hEΔ : E.Δ = 64 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E32Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E32Q_Δ, map_ofNat]
    simpa using dvr_val_unit w h64
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have J := card_point_minimal_reduction_E32 R W'
    (by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map])
    (by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map])
    (by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map])
    (by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map])
    (by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]) hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E32Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
  constructor <;> intro h <;> linear_combination h


/- /solve run 7: THE CLOSE. WeakBSD for y^2 = x^3 - x, no hypotheses. -/
theorem E32_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  apply E32_weakBSD_of_count
  intro p hpF hp2
  have hap := E32_ap_formula p hpF.out hp2
  have hc := E32_red_count_odd p hp2
  simp only at hap hc
  rw [hap, hc]
  push_cast
  ring


/- arena statement instance: Rat.weakBSD at E = y^2 = x^3 - x, with the IsElliptic instance it demands -/
instance E32R_E_isElliptic : WeierstrassCurve.IsElliptic E32R.E := by
  rw [WeierstrassCurve.isElliptic_iff]; unfold E32R.E; norm_num [WeierstrassCurve.Affine, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
theorem E32_arena_instance : (fun (E : WeierstrassCurve.Affine ℚ) [WeierstrassCurve.IsElliptic E] => WeierstrassCurve.Affine.NumberField.WeakBSD E) E32R.E := E32_weakBSD
end E32Part
/- kbk process round 4: transplant E32's local pieces to 36a1 (y^2 = x^3 + 1) against the cached close. -/
open IsDedekindDomain IsDiscreteValuationRing

def C36Q : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

theorem C36Q_Δ : C36Q.Δ = -432 := by
  simp [C36Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

instance C36_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C36Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, 0, 1⟩, by
    ext <;> simp [C36Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩

theorem C36_good_away_from_6 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C36Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm432 : ((-432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h; apply h432; have := w.asIdeal.neg_mem h; push_cast at this ⊢; simpa using this
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C36Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ]
    have := dvr_val_unit w hm432
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm


/- /solve run 7 step 2 (/thinkbigger): the reduction count at every prime p >= 5 is the ZMod p count + 1. -/
open WeierstrassCurve IsDedekindDomain in
theorem C36_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((C36Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
        ∈ w.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem h' with h2' | h3'
    · exact hodd (w.isPrime.mem_of_pow_mem 4 h2')
    · exact h3n (w.isPrime.mem_of_pow_mem 3 h3')
  have hgood := C36_good_away_from_6 w h432
  have hm432 : ((-432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h; apply h432; have := w.asIdeal.neg_mem h; push_cast at this ⊢; simpa using this
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, 0, 1⟩
  have hEq : W'.baseChange K = C36Q.baseChange K := by
    ext <;> simp [W', C36Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, 1⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map]
  have h64p : (-432 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 4 * 3 ^ 3 : ℕ) : ZMod p) = 0 := by
      have : (432 : ZMod p) = 0 := by simpa using congrArg Neg.neg h
      push_cast; norm_num; exact this
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = -432 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((C36Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ]
    simpa using dvr_val_unit w hm432
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((C36Q.baseChange K).minimal R).reduction R).toAffine.Point =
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

open Finset

def c36 (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)).sum (fun ab => ab.1)

theorem c36_inert (p : ℕ) (h3 : p % 3 = 2) : c36 p = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, h2, _⟩ := hab
  exfalso
  have e : (ab.1 ^ 2 + 3 * ab.2 ^ 2) % 3 = 1 := by
    simp [pow_two, Int.add_emod, Int.mul_emod, h2]
  rw [h1] at e
  omega

theorem cbrt_inert (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) (x : ZMod p) :
    (x ^ 3) ^ (2 * (p / 3) + 1) = x := by
  have hp' : 2 * p - 1 = 3 * (2 * (p / 3) + 1) := by omega
  rw [← pow_mul, ← hp']
  have h1 : x ^ p = x := ZMod.pow_card x
  have h2 : 2 * p - 1 = p + (p - 1) := by have := hp.out.two_le; omega
  rw [h2, pow_add, h1]
  have h3' : x * x ^ (p - 1) = x ^ p := by
    rw [← pow_succ']; congr 1; have := hp.out.two_le; omega
  rw [h3', h1]

theorem card_inert (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card = p := by
  set e := 2 * (p / 3) + 1
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    intro a b h
    have := congrArg (fun z => z ^ e) h
    simp only at this
    rwa [cbrt_inert p h3, cbrt_inert p h3] at this
  have hsurj := Finite.injective_iff_surjective.mp hinj
  have hcb : ∀ z : ZMod p, (z ^ e) ^ 3 = z := by
    intro z
    obtain ⟨w, rfl⟩ := hsurj z
    simp only
    rw [cbrt_inert p h3]
  have hset : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)
      = univ.image (fun y : ZMod p => ((y ^ 2 - 1) ^ e, y)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨y, ?_, rfl⟩
      rw [show y ^ 2 - 1 = x ^ 3 by rw [h]; ring, cbrt_inert p h3]
    · rintro ⟨y', h1, rfl⟩
      rw [← h1, hcb]; ring
  rw [hset, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_univ, ZMod.card]

theorem c36_prime_inert (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 2) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  rw [c36_inert p h3, card_inert p h3]; ring


theorem c36_exists_gen (p : ℕ) [hp : Fact p.Prime] : ∃ γ : ZMod p, γ ^ (p - 1) = 1 ∧
    (∀ i j, i < p - 1 → j < p - 1 → γ ^ i = γ ^ j → i = j) ∧
    ∀ f : ZMod p → ℤ, ∑ s, f s = f 0 + ∑ k ∈ range (p - 1), f (γ ^ k) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨(g : ZMod p), ?_, ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one]; rfl
  · intro i j hi hj h
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at h
    have := pow_injOn_Iio_orderOf (x := g) (by rw [hord]; exact hi) (by rw [hord]; exact hj)
      (Units.ext h)
    exact this
  · intro f
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    congr 1
    symm
    apply Finset.sum_nbij (fun k => (g : ZMod p) ^ k)
    · intro k _
      simp only [mem_erase, mem_univ, and_true]
      exact pow_ne_zero _ (Units.ne_zero g)
    · intro i hi j hj h
      simp only [coe_range, Set.mem_Iio] at hi hj
      simp only at h
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at h
      exact pow_injOn_Iio_orderOf (x := g) (by rw [hord]; exact hi) (by rw [hord]; exact hj)
        (Units.ext h)
    · intro s hs
      simp only [coe_erase, coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
        true_and] at hs
      have hmem : Units.mk0 s hs ∈ Finset.image (fun i => g ^ i) (range (orderOf g)) := by
        rw [IsCyclic.image_range_orderOf hg]; exact mem_univ _
      obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp hmem
      refine ⟨k, by rw [← hord]; simpa using hk, ?_⟩
      simp only
      rw [← Units.val_pow_eq_pow_val, hk']; rfl
    · intro k _; rfl

theorem c36_shift3 (F : ℕ → ℤ) (hF : ∀ k, F (k + 3) = F k) : ∀ m x, F (3 * m + x) = F x := by
  intro m
  induction m with
  | zero => intro x; simp
  | succ n ih => intro x; rw [show 3 * (n + 1) + x = (3 * n + x) + 3 by ring, hF, ih]

theorem c36_sum_period3 (F : ℕ → ℤ) (hF : ∀ k, F (k + 3) = F k) (m : ℕ) :
    ∑ k ∈ range (3 * m), F k = m * (F 0 + F 1 + F 2) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 3 by ring, Finset.sum_range_add, ih]
    simp [Finset.sum_range_succ, c36_shift3 F hF]
    push_cast; ring

theorem c36_sum_periodm (F : ℕ → ℤ) (m : ℕ) (hF : ∀ k, F (k + m) = F k) :
    ∑ k ∈ range (3 * m), F k = 3 * ∑ k ∈ range m, F k := by
  rw [show 3 * m = m + m + m by ring, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∀ x, F (m + x) = F x := fun x => by rw [add_comm]; exact hF x
  have h2 : ∀ x, F (m + m + x) = F x := fun x => by
    rw [show m + m + x = (x + m) + m by ring, hF, hF]
  simp only [h1, h2]; ring

noncomputable def T36 (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + t)

theorem T36_twist3 (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    T36 p (u ^ 3 * t) = quadraticChar (ZMod p) u * T36 p t := by
  unfold T36
  have hre : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + u ^ 3 * t)
      = ∑ y : ZMod p, quadraticChar (ZMod p) ((u * y) ^ 3 + u ^ 3 * t) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ (fun y => rfl)).symm
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e : (u * y) ^ 3 + u ^ 3 * t = u ^ 2 * (u * (y ^ 3 + t)) := by ring
  rw [e, map_mul, map_mul, map_pow, quadraticChar_sq_one hu, one_mul]

theorem T36_twist6 (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    T36 p (u ^ 6 * t) = T36 p t := by
  have := T36_twist3 p t (u ^ 2) (pow_ne_zero 2 hu)
  rw [← pow_mul] at this
  rw [this, map_pow, quadraticChar_sq_one hu, one_mul]

theorem T36_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : T36 p 0 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  have : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 0) = quadraticChar (ZMod p) x := by
    intro x
    rw [add_zero, map_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun x _ => this x), quadraticChar_sum_zero hch]

theorem T36_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∑ t : ZMod p, T36 p t = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [← quadraticChar_sum_zero hch]
  exact Fintype.sum_equiv (Equiv.addLeft (x ^ 3)) _ _ (fun t => rfl)

theorem T36_chi_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ x : ZMod p, ∑ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) (x ^ 3 + t)
      = (if x = 0 then (p : ℤ) else 0) - 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hterm : ∀ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) ((0 : ZMod p) ^ 3 + t)
          = 1 - if t = 0 then 1 else 0 := by
        intro t
        by_cases ht : t = 0
        · simp [ht]
        · rw [← map_mul, show t * ((0 : ZMod p) ^ 3 + t) = t ^ 2 by ring, quadraticChar_sq_one' ht]
          simp [ht]
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
      simp [ZMod.card]
    · have hc : -x ^ 3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hx)
      rw [if_neg hx, zero_sub, ← sum_quadraticChar_mul_shift hch hc]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib]
  simp [ZMod.card]

theorem T36_chi_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t ^ 2 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one hch
  have hr0 : r ≠ 0 := by intro h; rw [h, quadraticChar_zero] at hr; norm_num at hr
  have hS : ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t ^ 2
      = ∑ t : ZMod p, quadraticChar (ZMod p) (r ^ 3 * t) * T36 p (r ^ 3 * t) ^ 2 :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (r ^ 3) (pow_ne_zero 3 hr0)) _ _ (fun t => rfl)).symm
  have hT : ∀ t : ZMod p, quadraticChar (ZMod p) (r ^ 3 * t) * T36 p (r ^ 3 * t) ^ 2
      = -(quadraticChar (ZMod p) t * T36 p t ^ 2) := by
    intro t
    rw [T36_twist3 p t r hr0, map_mul, map_pow, hr]; ring
  rw [Finset.sum_congr rfl (fun t _ => hT t), Finset.sum_neg_distrib] at hS
  linarith

theorem cube_roots (p : ℕ) [Fact p.Prime] {ω : ZMod p} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    {x : ZMod p} (hx : x ≠ 0) :
    (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)) = {x, ω * x, ω ^ 2 * x} ∧
    (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)).card = 3 := by
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hω1
    · exact h
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω3
  have hset : (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)) = {x, ω * x, ω ^ 2 * x} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      have : (y - x) * (y - ω * x) * (y - ω ^ 2 * x) = 0 := by
        linear_combination (-1 : ZMod p) * h + (x ^ 2 * y - x * y ^ 2) * hsum + (x ^ 2 * y - x ^ 3) * hω3
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact Or.inl (sub_eq_zero.mp h2)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h1))
    · rintro (rfl | rfl | rfl)
      · rfl
      · rw [mul_pow, hω3, one_mul]
      · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow, one_mul]
  refine ⟨hset, ?_⟩
  rw [hset]
  have h12 : ω ^ 2 ≠ 1 := by
    intro h
    apply hω1
    have : ω = ω ^ 3 := by rw [show ω ^ 3 = ω ^ 2 * ω by ring, h, one_mul]
    rw [this, hω3]
  have hω2 : ω ≠ ω ^ 2 := by
    intro h; apply hω1
    have : ω * (ω - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hω0
    · exact sub_eq_zero.mp h'
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton]
    intro h; exact hω2 (mul_right_cancel₀ hx h)
  · simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h; exact hω1 (mul_right_cancel₀ hx (by rw [one_mul]; exact h.symm))
    · intro h; exact h12 (mul_right_cancel₀ hx (by rw [one_mul]; exact h.symm))

theorem T36_moment (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : ∑ t : ZMod p, T36 p t ^ 2 = 2 * p * (p - 1) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ := quadraticChar (ZMod p) with hχ
  have step1 : ∀ t : ZMod p, T36 p t ^ 2
      = ∑ x : ZMod p, ∑ y : ZMod p, χ ((x ^ 3 + t) * (y ^ 3 + t)) := by
    intro t
    unfold T36
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [← map_mul]
  have inner : ∀ x y : ZMod p, ∑ t : ZMod p, χ ((x ^ 3 + t) * (y ^ 3 + t))
      = if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1 := by
    intro x y
    split_ifs with h
    · rw [h]
      have hterm : ∀ t : ZMod p, χ ((y ^ 3 + t) * (y ^ 3 + t)) = 1 - if t = -y ^ 3 then 1 else 0 := by
        intro t
        by_cases ht : t = -y ^ 3
        · rw [if_pos ht, ht]; simp [hχ]
        · have hne : y ^ 3 + t ≠ 0 := by
            intro h'; apply ht; linear_combination h'
          rw [← sq, quadraticChar_sq_one' hne]; simp [ht]
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
      simp [ZMod.card]
    · have hab : -x ^ 3 ≠ -y ^ 3 := by intro h'; apply h; linear_combination -h'
      rw [← sum_quadraticChar_two_roots hch hab]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      congr 1; ring
  have hrow : ∀ x : ZMod p, ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
      = if x = 0 then 0 else 2 * (p : ℤ) := by
    intro x
    have e1 : ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
        = ((univ.filter fun y : ZMod p => x ^ 3 = y ^ 3).card : ℤ) * p - p := by
      rw [show (∑ y : ZMod p, if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
          = ∑ y : ZMod p, ((if x ^ 3 = y ^ 3 then (p : ℤ) else 0) - 1) from
          Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp [ZMod.card]
    rw [e1]
    by_cases hx : x = 0
    · subst hx
      have : (univ.filter fun y : ZMod p => (0 : ZMod p) ^ 3 = y ^ 3) = {0} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          exact (pow_eq_zero_iff (n := 3) (by norm_num)).mp (by rw [← h]; ring)
        · rintro rfl; rfl
      rw [if_pos rfl, this]; simp
    · rw [if_neg hx, (cube_roots p hω3 hω1 hx).2]; push_cast; ring
  rw [Finset.sum_congr rfl (fun t _ => step1 t), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => inner x y))]
  rw [Finset.sum_congr rfl (fun x _ => hrow x)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hc]
  have hp1 : 1 ≤ p := hp.out.one_le
  push_cast [Nat.cast_sub hp1]
  ring

theorem U36_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∑ s : ZMod p, T36 p (s ^ 2) = 0 := by
  rw [sum_sq_fiber p hp2 (T36 p)]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, T36_chi_sum p hp2, T36_sum p hp2, add_zero]

theorem U36_sq_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : ∑ s : ZMod p, T36 p (s ^ 2) ^ 2 = 2 * p * (p - 1) := by
  rw [sum_sq_fiber p hp2 (fun t => T36 p t ^ 2)]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, T36_chi_sq p hp2, T36_moment p hp2 hω3 hω1,
    zero_add]

theorem card_affine_36 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)).card : ℤ)
      = p + T36 p 1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 + 1) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 + 1)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  unfold T36
  simp [ZMod.card]; ring

theorem T36_one_even (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : T36 p 1 % 2 = 0 := by
  set χ := quadraticChar (ZMod p)
  have hterm : ∀ x : ZMod p, Even (χ (x ^ 3 + 1) + (if x ^ 3 + 1 = 0 then 1 else 0) - 1) := by
    intro x
    by_cases hz : x ^ 3 + 1 = 0
    · rw [hz, if_pos rfl]; simp [χ]
    · rw [if_neg hz]
      rcases quadraticChar_dichotomy hz with h | h <;> rw [h] <;> decide
  have hE : Even (∑ x : ZMod p, (χ (x ^ 3 + 1) + (if x ^ 3 + 1 = 0 then 1 else 0) - 1)) :=
    Finset.even_sum _ (fun x _ => hterm x)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at hE
  have hcnt : (univ.filter (fun x : ZMod p => x ^ 3 + 1 = 0)) = univ.filter (fun y : ZMod p => (-1 : ZMod p) ^ 3 = y ^ 3) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  rw [hcnt] at hE
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at hE
  rw [(cube_roots p hω3 hω1 (neg_ne_zero.mpr one_ne_zero)).2] at hE
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hT : T36 p 1 = ∑ x : ZMod p, χ (x ^ 3 + 1) := rfl
  rw [hT]
  rw [Int.even_iff] at hE
  push_cast at hE
  generalize ∑ x : ZMod p, χ (x ^ 3 + 1) = S at hE ⊢
  omega

theorem rep_aux (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {a b c d : ℤ} (h1 : a ^ 2 + 3 * b ^ 2 = p)
    (h2 : c ^ 2 + 3 * d ^ 2 = p) (hd : (p : ℤ) ∣ a * c + 3 * b * d) : a ^ 2 = c ^ 2 := by
  obtain ⟨e, he⟩ := hd
  have id2 : (a * c + 3 * b * d) ^ 2 + 3 * (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination (c ^ 2 + 3 * d ^ 2) * h1 + (p : ℤ) * h2
  rw [he] at id2
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  by_cases he0 : e = 0
  · exfalso
    rw [he0] at id2
    have h3 : (3 : ℤ) ∣ (p : ℤ) ^ 2 := ⟨(a * d - b * c) ^ 2, by linarith⟩
    have h3' : (3 : ℤ) ∣ (p : ℤ) := Int.prime_three.dvd_of_dvd_pow h3
    have h3n : 3 ∣ p := by exact_mod_cast h3'
    rcases hp.eq_one_or_self_of_dvd 3 h3n with h | h <;> omega
  · have he1 : 1 ≤ e ^ 2 := by
      have := pow_pos (abs_pos.mpr he0) 2
      rw [sq_abs] at this; omega
    have hz : (a * d - b * c) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a * d - b * c), mul_le_mul_of_nonneg_left he1 (sq_nonneg (p : ℤ))]
    have had : a * d = b * c := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz; linarith
    have hbd : b ^ 2 * p = d ^ 2 * p := by
      linear_combination (-b ^ 2) * h2 + d ^ 2 * h1 + (-(a * d + b * c)) * had
    have hb : b ^ 2 = d ^ 2 := mul_right_cancel₀ (ne_of_gt hp0) hbd
    linarith

theorem rep_unique (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {a b c d : ℤ} (h1 : a ^ 2 + 3 * b ^ 2 = p)
    (h2 : c ^ 2 + 3 * d ^ 2 = p) : a ^ 2 = c ^ 2 := by
  have key : (a * c + 3 * b * d) * (a * c + 3 * b * (-d)) = (p : ℤ) * (p - 3 * b ^ 2 - 3 * d ^ 2) := by
    linear_combination c ^ 2 * h1 + ((p : ℤ) - 3 * b ^ 2) * h2
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpp.dvd_or_dvd ⟨_, key⟩ with h | h
  · exact rep_aux p hp hp5 h1 h2 h
  · exact rep_aux p hp hp5 h1 (by rw [neg_sq]; exact h2) h

theorem c36_split_eval (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℤ} (hab : a ^ 2 + 3 * b ^ 2 = p)
    (ha : a % 3 = 1) : c36 p = 2 * a := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : a.natAbs ^ 2 = p := by
      have : ((a.natAbs ^ 2 : ℕ) : ℤ) = p := by push_cast; rw [sq_abs]; linarith
      exact_mod_cast this
    have hdvd : a.natAbs ∣ p := ⟨a.natAbs, by rw [← this]; ring⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · rw [h] at this; omega
    · rw [h] at this; nlinarith
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpar : (a + b) % 2 = 1 := by
    obtain ⟨k1, h1⟩ := Int.even_mul_pred_self a
    obtain ⟨k2, h2⟩ := Int.even_mul_pred_self b
    have : a + b = (p : ℤ) - 2 * b - 2 * k1 - 6 * k2 := by linear_combination hab - h1 - 3 * h2
    omega
  have hbound : ∀ x y : ℤ, x ^ 2 + 3 * y ^ 2 = p → (-(p : ℤ) ≤ x ∧ x ≤ p) ∧ (-(p : ℤ) ≤ y ∧ y ≤ p) := by
    intro x y h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (x + 1),
      sq_nonneg (y - 1), sq_nonneg (y + 1)]
  have hset : ((Finset.Icc (-(p : ℤ)) p ×ˢ Finset.Icc (-(p : ℤ)) p).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)) = {(a, b), (a, -b)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hxy, hx3, _⟩
      have hx2 : x ^ 2 = a ^ 2 := rep_unique p hp hp5 hxy hab
      have hy2 : y ^ 2 = b ^ 2 := by linarith
      have hxa : x = a := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with h | h
        · exact h
        · exfalso; rw [h] at hx3; omega
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h | h
      · exact Or.inl ⟨hxa, h⟩
      · exact Or.inr ⟨hxa, h⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · rw [hx, hy]; exact ⟨hbound a b hab, hab, ha, hpar⟩
      · rw [hx, hy]
        have hab' : a ^ 2 + 3 * (-b) ^ 2 = p := by rw [neg_sq]; exact hab
        exact ⟨hbound a (-b) hab', hab', ha, by omega⟩
  unfold c36
  rw [hset, Finset.sum_pair]
  · ring
  · intro h
    apply hb0
    have := (Prod.mk.inj h).2
    linarith

theorem T36_one_mod3 (p : ℕ) [Fact p.Prime] (γ : ZMod p) (hγ1 : γ ^ (p - 1) = 1)
    (hsum : ∀ f : ZMod p → ℤ, ∑ s, f s = f 0 + ∑ k ∈ range (p - 1), f (γ ^ k))
    (m : ℕ) (hm : p - 1 = 3 * m) : ∃ X : ℤ, T36 p 1 = 1 + 3 * X := by
  unfold T36
  rw [hsum, hm]
  have hper : ∀ k, quadraticChar (ZMod p) ((γ ^ (k + m)) ^ 3 + 1) = quadraticChar (ZMod p) ((γ ^ k) ^ 3 + 1) := by
    intro k
    have : (γ ^ (k + m)) ^ 3 = (γ ^ k) ^ 3 * γ ^ (3 * m) := by ring
    rw [this, ← hm, hγ1, mul_one]
  rw [c36_sum_periodm (fun k => quadraticChar (ZMod p) ((γ ^ k) ^ 3 + 1)) m hper]
  refine ⟨∑ k ∈ range m, quadraticChar (ZMod p) ((γ ^ k) ^ 3 + 1), ?_⟩
  simp

theorem c36_prime_split (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (h3 : p % 3 = 1) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  obtain ⟨γ, hγ1, hinj, hsum⟩ := c36_exists_gen p
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 3 with hmdef
  have hm : p - 1 = 3 * m := by omega
  have hm0 : 0 < m := by omega
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hγ1
    exact zero_ne_one hγ1
  have hω3 : (γ ^ m) ^ 3 = 1 := by rw [← pow_mul, mul_comm, ← hm, hγ1]
  have hω1 : γ ^ m ≠ 1 := by
    intro h
    have := hinj m 0 (by omega) (by omega) (by rw [pow_zero]; exact h)
    omega
  set U : ℕ → ℤ := fun k => T36 p ((γ ^ k) ^ 2) with hU
  have hper : ∀ k, U (k + 3) = U k := by
    intro k
    simp only [hU]
    rw [show (γ ^ (k + 3)) ^ 2 = γ ^ 6 * (γ ^ k) ^ 2 by ring, T36_twist6 p _ γ hγ0]
  have hper2 : ∀ k, U (k + 3) ^ 2 = U k ^ 2 := fun k => by rw [hper]
  have e1 := hsum (fun s => T36 p (s ^ 2))
  rw [U36_sum p hp2, hm] at e1
  have e1' := c36_sum_period3 U hper m
  simp only [hU] at e1'
  rw [e1'] at e1
  have e2 := hsum (fun s => T36 p (s ^ 2) ^ 2)
  rw [U36_sq_sum p hp2 hω3 hω1, hm] at e2
  have e2' := c36_sum_period3 (fun k => U k ^ 2) hper2 m
  simp only [hU] at e2'
  rw [e2'] at e2
  have h00 : T36 p ((0 : ZMod p) ^ 2) = 0 := by
    rw [show (0 : ZMod p) ^ 2 = 0 by ring]; exact T36_zero p hp2
  simp only [h00, zero_add, pow_zero, one_pow, pow_one] at e1 e2
  set A := T36 p 1
  set B := T36 p (γ ^ 2)
  set C := T36 p ((γ ^ 2) ^ 2)
  have hpm : (p : ℤ) - 1 = 3 * m := by
    have : ((p - 1 : ℕ) : ℤ) = ((3 * m : ℕ) : ℤ) := by rw [hm]
    push_cast [Nat.cast_sub hp.out.one_le] at this; linarith
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  have s1 : A + B + C = 0 := by
    have : (m : ℤ) * (A + B + C) = m * 0 := by linarith
    exact mul_left_cancel₀ hmz this
  have s2 : A ^ 2 + B ^ 2 + C ^ 2 = 6 * p := by
    have : (m : ℤ) * (A ^ 2 + B ^ 2 + C ^ 2) = m * (6 * p) := by rw [hpm] at e2; linarith
    exact mul_left_cancel₀ hmz this
  have hC : C = -A - B := by linarith
  rw [hC] at s2
  have hq : A ^ 2 + A * B + B ^ 2 = 3 * p := by nlinarith
  have hA2 : A % 2 = 0 := T36_one_even p hp2 hω3 hω1
  obtain ⟨X, hX⟩ := T36_one_mod3 p γ hγ1 hsum m hm
  set a := -(A / 2) with ha
  have hAa : A = -2 * a := by omega
  have hkey : (B - a) ^ 2 + 3 * a ^ 2 = 3 * p := by rw [hAa] at hq; linear_combination hq
  have h3d : (3 : ℤ) ∣ (B - a) := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨(p : ℤ) - a ^ 2, by linear_combination hkey⟩
  obtain ⟨b, hb⟩ := h3d
  have hab : a ^ 2 + 3 * b ^ 2 = p := by
    rw [hb] at hkey
    have : (3 : ℤ) * (a ^ 2 + 3 * b ^ 2) = 3 * p := by linear_combination hkey
    exact mul_left_cancel₀ (by norm_num) this
  have ha3 : a % 3 = 1 := by omega
  rw [c36_split_eval p hp.out hp5 hab ha3, card_affine_36 p hp2]
  linarith

theorem c36_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  have h : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := by
      intro h3
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
    omega
  rcases h with h | h
  · exact c36_prime_split p hp5 h
  · exact c36_prime_inert p h


/- 36a1 prime values: Mathlib's L-function coefficient at every prime p >= 5 equals c36 p.
   = LFunction_apply_prime_of_good + C36_red_count_ge5 (reduction count) + c36_prime (agent). -/
theorem c36_hprime_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) : C36Q.LFunction p = c36 p := by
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
  have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
        ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases v.isPrime.mem_or_mem h' with h2' | h3'
    · exact h2 (v.isPrime.mem_of_pow_mem 4 h2')
    · exact h3 (v.isPrime.mem_of_pow_mem 3 h3')
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C36Q v (C36_good_away_from_6 v h432)
  rw [hpv] at h
  have hc := C36_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc, c36_prime p hp5]
  push_cast
  ring


/- 36a1 wall A: Mathlib's L-function coefficients = c, from multiplicativity + prime values + recursion.
   Good primes (p not 2, 3) via C36_good_away_from_6; bad primes 2, 3 carried as one named hypothesis. -/
theorem C36_LFunction_rec (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C36Q.LFunction (p ^ (k + 2)) =
      C36Q.LFunction p * C36Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C36Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, hbad p hb (k + 2) (by omega), hbad p hb (k + 1) (by omega)]; simp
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
    have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro h
      have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
          ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
      rcases v.isPrime.mem_or_mem h' with h2' | h3'
      · exact h2 (v.isPrime.mem_of_pow_mem 4 h2')
      · exact h3 (v.isPrime.mem_of_pow_mem 3 h3')
    have := WeierstrassCurve.LFunction_rec_of_good C36Q v (C36_good_away_from_6 v h432) k
    simpa only [hpv] using this

theorem C36_wallA (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (c : ArithmeticFunction ℤ) (hm : c.IsMultiplicative)
    (hprime : ∀ p, p.Prime → C36Q.LFunction p = c p)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k)) :
    ∀ n, C36Q.LFunction n = c n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C36Q) hm
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) hprime (fun p hp k => C36_LFunction_rec hbad p hp k) hrec
  intro n; rw [h]

/- 36a1 normalization engine: the SCALED theta-product Mellin identity (E32 had alpha = beta = 1). -/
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


/- 36a1 block 1: x = 6n+1, y = 2m. Summability by comparison with the square lattice (x^2+3y^2 >= x^2+y^2). -/
theorem c36_form_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun v : Fin 2 → ℤ => |(v 0 : ℝ)| / (((v 0 : ℝ)) ^ 2 + 3 * ((v 1 : ℝ)) ^ 2) ^ σ := by
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (lattice_summable hσ)
  by_cases h0 : (v 0 : ℝ) = 0
  · simp [h0]
  · have hp : 0 < ((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2 := by positivity
    apply div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hp σ)
    exact Real.rpow_le_rpow hp.le (by nlinarith [sq_nonneg ((v 1 : ℝ))]) (by linarith)

theorem c36_block1_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun mn : ℤ × ℤ => |((6 * mn.2 + 1 : ℤ) : ℝ)| /
      ((((6 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![6 * mn.2 + 1, 2 * mn.1]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (c36_form_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this


theorem c36_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + 3 * y ^ 2) (s : ℂ) :
    ((x / 6 : ℝ) : ℂ) / ((Real.pi * (36 * (x / 6) ^ 2 + 12 * (y / 2) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + 3 * y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (36 * (x / 6) ^ 2 + 12 * (y / 2) ^ 2) = Real.pi * (x ^ 2 + 3 * y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + 3 * y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma c36_lat1_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + 1 / 6 : ℝ) : ℂ)‖ / (Real.pi * (12 * ((m : ℝ) + 0) ^ 2 + 36 * ((n : ℝ) + 1 / 6) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 6 *
        (|((6 * n + 1 : ℤ) : ℝ)| / ((((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (12 * ((m : ℝ) + 0) ^ 2 + 36 * ((n : ℝ) + 1 / 6) ^ 2) =
      Real.pi * ((((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + 1 / 6 : ℝ) : ℂ)‖ = |((6 * n + 1 : ℤ) : ℝ)| / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + 1 / 6 = (6 * n + 1) / 6 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((6 * n + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (6 * n + 1 : ℤ) ≠ 0 by omega)
    have : 0 < (((6 * n + 1 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((2 * m : ℤ) : ℝ))]
  · have h2 : ((((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem c36_lat1_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((6 * mn.2 + 1 : ℤ) : ℝ) : ℂ) /
          (((((6 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + 1 / 6 : ℝ) : ℂ)‖ /
      (Real.pi * (12 * ((mn.1 : ℝ) + 0) ^ 2 + 36 * ((mn.2 : ℝ) + 1 / 6) ^ 2)) ^ s.re := by
    have := ((c36_block1_summable hs).mul_left (Real.pi ^ (-s.re) / 6))
    refine this.congr fun mn => ?_
    rw [c36_lat1_norm_term]
  have h := theta_product_mellinS 0 (1 / 6) 12 36 (by norm_num) (by norm_num) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((6 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 : ℤ) : ℝ)) ^ 2 := by
    have : ((6 * mn.2 + 1 : ℤ) : ℝ) ≠ 0 := by
      have : (6 * mn.2 + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := c36_term_scale (((6 * mn.2 + 1 : ℤ) : ℝ)) (((2 * mn.1 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + 1 / 6) = ((6 * mn.2 + 1 : ℤ) : ℝ) / 6 := by push_cast; ring
  have e2 : Real.pi * (12 * ((mn.1 : ℝ) + 0) ^ 2 + 36 * (((6 * mn.2 + 1 : ℤ) : ℝ) / 6) ^ 2) =
      Real.pi * (36 * (((6 * mn.2 + 1 : ℤ) : ℝ) / 6) ^ 2 + 12 * (((2 * mn.1 : ℤ) : ℝ) / 2) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

theorem c36_block2_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun mn : ℤ × ℤ => |((6 * mn.2 + 4 : ℤ) : ℝ)| /
      ((((6 * mn.2 + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 + 1 : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![6 * mn.2 + 4, 2 * mn.1 + 1]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (c36_form_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

lemma c36_lat2_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + 2 / 3 : ℝ) : ℂ)‖ / (Real.pi * (12 * ((m : ℝ) + 1 / 2) ^ 2 + 36 * ((n : ℝ) + 2 / 3) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 6 *
        (|((6 * n + 4 : ℤ) : ℝ)| / ((((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (12 * ((m : ℝ) + 1 / 2) ^ 2 + 36 * ((n : ℝ) + 2 / 3) ^ 2) =
      Real.pi * ((((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + 2 / 3 : ℝ) : ℂ)‖ = |((6 * n + 4 : ℤ) : ℝ)| / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + 2 / 3 = (6 * n + 4) / 6 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((6 * n + 4 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (6 * n + 4 : ℤ) ≠ 0 by omega)
    have : 0 < (((6 * n + 4 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((2 * m + 1 : ℤ) : ℝ))]
  · have h2 : ((((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem c36_lat2_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((6 * mn.2 + 4 : ℤ) : ℝ) : ℂ) /
          (((((6 * mn.2 + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 + 1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + 2 / 3 : ℝ) : ℂ)‖ /
      (Real.pi * (12 * ((mn.1 : ℝ) + 1 / 2) ^ 2 + 36 * ((mn.2 : ℝ) + 2 / 3) ^ 2)) ^ s.re := by
    have := ((c36_block2_summable hs).mul_left (Real.pi ^ (-s.re) / 6))
    refine this.congr fun mn => ?_
    rw [c36_lat2_norm_term]
  have h := theta_product_mellinS (1 / 2) (2 / 3) 12 36 (by norm_num) (by norm_num) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((6 * mn.2 + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 + 1 : ℤ) : ℝ)) ^ 2 := by
    have : ((6 * mn.2 + 4 : ℤ) : ℝ) ≠ 0 := by
      have : (6 * mn.2 + 4 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := c36_term_scale (((6 * mn.2 + 4 : ℤ) : ℝ)) (((2 * mn.1 + 1 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + 2 / 3) = ((6 * mn.2 + 4 : ℤ) : ℝ) / 6 := by push_cast; ring
  have e2 : Real.pi * (12 * ((mn.1 : ℝ) + 1 / 2) ^ 2 + 36 * (((6 * mn.2 + 4 : ℤ) : ℝ) / 6) ^ 2) =
      Real.pi * (36 * (((6 * mn.2 + 4 : ℤ) : ℝ) / 6) ^ 2 + 12 * (((2 * mn.1 + 1 : ℤ) : ℝ) / 2) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]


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


/-! 36a1 normalization identity: lattice sum over x ≡ 1 mod 3, x + y odd, grouped by norm x^2 + 3y^2. -/


noncomputable def GnormC36 (s : ℂ) : ℂ := 6 * Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) * (Complex.Gamma s)⁻¹

def NormC (x y : ℤ) : Prop := x % 3 = 1 ∧ (x + y) % 2 = 1

instance (x y : ℤ) : Decidable (NormC x y) := by unfold NormC; infer_instance

def c36S (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)

lemma c36_def (n : ℕ) : c36 n = (c36S n).sum (fun ab => ab.1) := rfl

lemma c36_bnd {a n : ℤ} (h : a ^ 2 ≤ n) : -n ≤ a ∧ a ≤ n := by
  constructor
  · rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ -a) (by omega : (0:ℤ) ≤ -a - 1)]
  · rcases le_or_gt a 0 with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ a) (by omega : (0:ℤ) ≤ a - 1)]

lemma mem_c36S (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ c36S n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ NormC ab.1 ab.2 := by
  unfold c36S NormC
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩
    have h1 := c36_bnd (a := ab.1) (n := (n : ℤ)) (by nlinarith [sq_nonneg ab.2])
    have h2 := c36_bnd (a := ab.2) (n := (n : ℤ)) (by nlinarith [sq_nonneg ab.1])
    exact ⟨⟨h1, h2⟩, h, hn⟩

lemma c36_zero : c36 0 = 0 := by decide

noncomputable def latC (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if NormC ab.1 ab.2 then (ab.1 : ℂ) / (((ab.1 ^ 2 + 3 * ab.2 ^ 2 : ℤ) : ℂ)) ^ s else 0

def latNC (ab : ℤ × ℤ) : ℕ := (ab.1 ^ 2 + 3 * ab.2 ^ 2).toNat

lemma latNC_eq {ab : ℤ × ℤ} {n : ℕ} : latNC ab = n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) := by
  unfold latNC
  have h0 : 0 ≤ ab.1 ^ 2 + 3 * ab.2 ^ 2 := by positivity
  generalize ab.1 ^ 2 + 3 * ab.2 ^ 2 = t at *
  omega

theorem c36_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latNC ⁻¹' {n} : Set (ℤ × ℤ)), latC s b = LSeries.term (fun m => (c36 m : ℂ)) s n := by
  rw [tsum_subtype (latNC ⁻¹' {n}) (latC s)]
  rw [tsum_eq_sum (s := c36S n)]
  · have hsum : ∑ b ∈ c36S n, (latNC ⁻¹' {n}).indicator (latC s) b
        = ∑ b ∈ c36S n, (b.1 : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_c36S] at hb
      have hin : b ∈ latNC ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latNC_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latC
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c36 n : ℤ) : ℂ) = ∑ b ∈ c36S n, (b.1 : ℂ) := by rw [c36_def, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c36_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latNC ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latC
      rw [if_neg]
      intro hN; apply hb; rw [mem_c36S]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latNC_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c36_eq {s : ℂ} (hs : Summable (latC s)) :
    LSeries (fun m => (c36 m : ℂ)) s = ∑' ab, latC s ab := by
  have h := hs.hasSum.tsum_fiberwise latNC
  simp only [c36_fiber_tsum] at h
  exact h.tsum_eq

def latEmbC : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun mn => (6 * mn.2 + 1, 2 * mn.1)) (fun mn => (6 * mn.2 + 4, 2 * mn.1 + 1))

theorem latEmbC_injective : Function.Injective latEmbC := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp [latEmbC, Prod.ext_iff] at h <;>
    first | (congr 1; ext <;> omega) | omega

theorem latC_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmbC) : latC s ab = 0 := by
  unfold latC
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply h
  obtain ⟨x, y⟩ := ab
  simp only at h1 h2
  by_cases hy : y % 2 = 0
  · exact ⟨Sum.inl (y / 2, (x - 1) / 6), by simp [latEmbC]; constructor <;> omega⟩
  · exact ⟨Sum.inr ((y - 1) / 2, (x - 4) / 6), by simp [latEmbC]; constructor <;> omega⟩

theorem latC_hasSum_of_parts (s : ℂ) {A B : ℂ}
    (hA : HasSum (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 1, 2 * mn.1)) A)
    (hB : HasSum (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 4, 2 * mn.1 + 1)) B) :
    HasSum (latC s) (A + B) := by
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 1, 2 * mn.1))
      (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 4, 2 * mn.1 + 1))) (A + B) := HasSum.sum hA hB
  rw [← latEmbC_injective.hasSum_iff (latC_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> rfl

lemma latC_term (s : ℂ) (x y : ℤ) (hN : NormC x y) :
    latC s (x, y) = ((x : ℝ) : ℂ) / ((((x : ℝ)) ^ 2 + 3 * ((y : ℝ)) ^ 2 : ℝ) : ℂ) ^ s := by
  unfold latC; rw [if_pos hN]; push_cast; ring_nf

theorem latC_hasSum_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latC s)
      ((mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
          HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s +
        mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
          HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) /
        (Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  set K := Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s))
  have hK : K ≠ 0 := mul_ne_zero hΓ hc
  rw [add_div]
  refine latC_hasSum_of_parts s ?_ ?_
  · refine ((c36_lat1_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latC_term s _ _ (by unfold NormC; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
  · refine ((c36_lat2_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latC_term s _ _ (by unfold NormC; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]

theorem C36_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    LambdaC36' s * GnormC36 s = LSeries (fun n => (c36 n : ℂ)) s := by
  have H := latC_hasSum_mellin hs
  rw [lseries_c36_eq H.summable, H.tsum_eq, LambdaC36'_eq_mellin]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hps : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  unfold GnormC36
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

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
  have hw : ∀ (F : ℝ → ℂ), mellin F 1 = ∫ x in Set.Ioi (0 : ℝ), F x := by
    intro F; unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp
  have hc1 := h1.1; unfold MellinConvergent at hc1
  have hc1' : IntegrableOn (fun x => (cmFEPairS ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36
      (by norm_num) (by norm_num)).f x) (Set.Ioi 0) := hc1.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hc2 := h2.1; unfold MellinConvergent at hc2
  have hc2' : IntegrableOn (fun x => (cmFEPairS ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36
      (by norm_num) (by norm_num)).f x) (Set.Ioi 0) := hc2.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hsum : LambdaC36' 1 = ∫ x in Set.Ioi (0 : ℝ), ((C36K x : ℝ) : ℂ) := by
    unfold LambdaC36'
    rw [← h1.2, ← h2.2, hw, hw, ← integral_add hc1' hc2']
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [cmFEPairS, C36K]; push_cast; ring
  have hint : IntegrableOn C36K (Set.Ioi 0) := by
    have : IntegrableOn (fun x => ((C36K x : ℝ) : ℂ)) (Set.Ioi 0) := by
      refine (hc1'.add hc2').congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, cmFEPairS, C36K]; push_cast; ring
    exact this.re
  have hpos : 0 < ∫ x in Set.Ioi (0 : ℝ), C36K x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (f := C36K) (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun x hx => (C36K_pos hx).le)) hint).mpr ?_
    have : Function.support C36K ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext x; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]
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


/- 36a1 FINAL ASSEMBLY (conditional on the last named arithmetic facts + rank 0). Everything analytic,
   the prime values for p >= 5, the Euler-product wall and the normalization are CLEAN pieces above. -/
theorem C36R_LSeries_eq (hA : ∀ n : ℕ, C36Q.LFunction n = c36 n) (s : ℂ) :
    C36R.E.LSeries s = LSeries (fun n => (c36 n : ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  show ((C36Q.LFunction n : ℤ) : ℂ) = _
  rw [hA n]

theorem C36_weakBSD_of_arith (hrank : Module.finrank ℤ C36R.E.Point = 0)
    (c : ArithmeticFunction ℤ) (hc : ∀ n, c n = c36 n) (hm : c.IsMultiplicative)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k))
    (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (hc23 : c36 2 = 0 ∧ c36 3 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E := by
  have hprime : ∀ p, p.Prime → C36Q.LFunction p = c p := by
    intro p hp
    rw [hc]
    by_cases h23 : p = 2 ∨ p = 3
    · have := hbad p h23 1 le_rfl
      rw [pow_one] at this
      rw [this]
      rcases h23 with rfl | rfl
      · exact hc23.1.symm
      · exact hc23.2.symm
    · push_neg at h23
      haveI : Fact p.Prime := ⟨hp⟩
      have h5 : 5 ≤ p := by
        have := hp.two_le
        rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
        · exact absurd h h23.1
        · exact absurd h h23.2
        · exact absurd hp (by rw [h]; decide)
        · exact h
      exact c36_hprime_ge5 p h5
  have hA0 := C36_wallA hbad c hm hprime hrec
  have hA : ∀ n : ℕ, C36Q.LFunction n = c36 n := fun n => by rw [hA0 n, hc]
  refine C36_weakBSD_of_walls hrank (G := GnormC36) ?_ ?_ ?_
  · unfold GnormC36
    exact ((differentiable_const _).mul ((differentiable_id.const_mul _).cexp)).mul
      Complex.differentiable_one_div_Gamma
  · unfold GnormC36
    rw [Complex.Gamma_one, inv_one, mul_one]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  · intro s hs
    rw [C36_hB hs, C36R_LSeries_eq hA]


theorem c36_two_three : c36 2 = 0 ∧ c36 3 = 0 := by decide

theorem C36_weakBSD_of_arith2 (hrank : Module.finrank ℤ C36R.E.Point = 0)
    (c : ArithmeticFunction ℤ) (hc : ∀ n, c n = c36 n) (hm : c.IsMultiplicative)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k))
    (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E :=
  C36_weakBSD_of_arith hrank c hc hm hrec hbad c36_two_three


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

theorem C36_Δval_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C36Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(4 : ℤ)) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ, map_neg, map_ofNat]
  rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
  norm_num

theorem C36_Δval_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C36Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(3 : ℤ)) := by
  have h2 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
    have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h3 := dvr_val_three v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ, map_neg, map_ofNat]
  rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
  norm_num

theorem C36_c4_bc (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    (C36Q.baseChange (v.adicCompletion ℚ)).c₄ = 0 := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, C36Q_c₄, map_zero]

theorem C36_local_of_val (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℤ)
    (hn : ¬ (12 : ℤ) ∣ n)
    (hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C36Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-n)) (k : ℕ) (hk : 1 ≤ k) :
    (C36Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 := by
  have hm := not_mult_minimal_c4 (v.adicCompletionIntegers ℚ) _ (C36_c4_bc v)
  refine WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_good_minimal_gen _ _ n hn hΔ) hm (fun h => hm h.toHasMultiplicativeReduction) ?_ k hk
  rw [card_residueField_adicCompletionIntegers_rat]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt

theorem C36_LFunction_ppow_of_local (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (C36Q.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : C36Q.LFunction (p ^ k) = 0 := by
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
      (fun w => w.adicCompletion ℚ) (fun w => C36Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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

theorem C36_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    C36Q.LFunction (p ^ k) = 0 := by
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    exact C36_LFunction_ppow_of_local 2 Nat.prime_two v hp2
      (fun j hj => C36_local_of_val v 4 (by decide) (C36_Δval_two v hv) j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    exact C36_LFunction_ppow_of_local 3 Nat.prime_three v hp3
      (fun j hj => C36_local_of_val v 3 (by decide) (C36_Δval_three v hv) j hj) k hk


namespace C36D

theorem sqc {a b c : ℤ} (h : IsCoprime a b) (e : a * b = c ^ 2) : ∃ a0, a = a0 ^ 2 ∨ a = -a0 ^ 2 :=
  Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) e

theorem not_both3 {a b : ℤ} (h : IsCoprime a b) (ha : (3:ℤ) ∣ a) (hb : (3:ℤ) ∣ b) : False := by
  have := Int.isUnit_iff.mp (h.isUnit_of_dvd' ha hb)
  omega

theorem sq_eq_sq_nonneg {a b : ℤ} (h : (a ^ 2) ^ 2 = (b ^ 2) ^ 2) : a ^ 2 = b ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · nlinarith [sq_nonneg a, sq_nonneg b]

/-- fourth-power split of a coprime product -/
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
  -- same sign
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
  -- a0 b0 = ± f^2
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

theorem H3 {u v f : ℤ} (hc : IsCoprime u v) (hf : f ≠ 0) (h : u * v = 3 * f ^ 4) :
    ∃ r s, IsCoprime r s ∧ f ^ 2 = r ^ 2 * s ^ 2 ∧
      ((u = 3 * r ^ 4 ∧ v = s ^ 4) ∨ (u = -3 * r ^ 4 ∧ v = -s ^ 4) ∨
       (u = r ^ 4 ∧ v = 3 * s ^ 4) ∨ (u = -r ^ 4 ∧ v = -3 * s ^ 4)) := by
  have h3 : (3:ℤ) ∣ u * v := ⟨f ^ 4, h⟩
  rcases Int.prime_three.dvd_or_dvd h3 with ⟨u', rfl⟩ | ⟨v', rfl⟩
  · obtain ⟨r, s, hrs, hf2, hh⟩ := H4 (a := u') (b := v) hc.of_mul_left_right hf
      (by linarith [h])
    refine ⟨r, s, hrs, hf2, ?_⟩
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rw [h1], h2⟩
    · right; left; exact ⟨by rw [h1]; ring, h2⟩
  · obtain ⟨r, s, hrs, hf2, hh⟩ := H4 (a := u) (b := v') hc.of_mul_right_right hf
      (by linarith [h])
    refine ⟨r, s, hrs, hf2, ?_⟩
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; right; left; exact ⟨h1, by rw [h2]⟩
    · right; right; right; exact ⟨h1, by rw [h2]; ring⟩

end C36D

namespace C36D

theorem dvd3_of_zmod {a : ℤ} (h : (a : ZMod 3) = 0) : (3:ℤ) ∣ a := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 h
  exact_mod_cast this

theorem three_q1 {m e n : ℤ} (hme : IsCoprime m e) (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    ¬ (3:ℤ) ∣ n := by
  intro h3n
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  have key : ∀ a b c : ZMod 3, a = 0 → a ^ 2 = b ^ 4 - 3 * b ^ 2 * c ^ 2 + 3 * c ^ 4 → b = 0 := by
    decide
  have hn0 : (n : ZMod 3) = 0 := by
    obtain ⟨k, rfl⟩ := h3n; push_cast; rw [show (3 : ZMod 3) = 0 by rfl]; ring
  have hm3 := dvd3_of_zmod (key _ _ _ hn0 hz)
  obtain ⟨m', rfl⟩ := hm3
  obtain ⟨n', rfl⟩ := h3n
  have h9 : 3 * e ^ 4 = 3 * (3 * (n' ^ 2 - 9 * m' ^ 4 + 3 * m' ^ 2 * e ^ 2)) := by linear_combination -h
  have he4 : (3:ℤ) ∣ e ^ 4 := ⟨_, mul_left_cancel₀ three_ne_zero h9⟩
  exact not_both3 hme (dvd_mul_right 3 m') (Int.prime_three.dvd_of_dvd_pow he4)

theorem three_q1p {M E N : ℤ} (hME : IsCoprime M E) (h : N ^ 2 = M ^ 4 + 6 * M ^ 2 * E ^ 2 - 3 * E ^ 4) :
    ¬ (3:ℤ) ∣ N := by
  intro h3n
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  have key : ∀ a b c : ZMod 3, a = 0 → a ^ 2 = b ^ 4 + 6 * b ^ 2 * c ^ 2 - 3 * c ^ 4 → b = 0 := by
    decide
  have hn0 : (N : ZMod 3) = 0 := by
    obtain ⟨k, rfl⟩ := h3n; push_cast; rw [show (3 : ZMod 3) = 0 by rfl]; ring
  have hm3 := dvd3_of_zmod (key _ _ _ hn0 hz)
  obtain ⟨m', rfl⟩ := hm3
  obtain ⟨n', rfl⟩ := h3n
  have h9 : 3 * E ^ 4 = 3 * (3 * (9 * m' ^ 4 + 6 * m' ^ 2 * E ^ 2 - n' ^ 2)) := by linear_combination h
  have he4 : (3:ℤ) ∣ E ^ 4 := ⟨_, mul_left_cancel₀ three_ne_zero h9⟩
  exact not_both3 hME (dvd_mul_right 3 m') (Int.prime_three.dvd_of_dvd_pow he4)

theorem cop1 {u v m e n : ℤ} (hme : IsCoprime m e) (h3 : ¬ (3:ℤ) ∣ n)
    (hd : v - u = m ^ 2 - 6 * e ^ 2) (hs : u + v = n) (hp : u * v = 3 * e ^ 4) (he : e ≠ 0) :
    IsCoprime u v := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨rfl, rfl⟩
    have : e ^ 4 = 0 := by linarith
    exact he (pow_eq_zero_iff (by norm_num) |>.1 this)
  · intro p hq hpu hpv
    have hpn : p ∣ n := hs ▸ dvd_add hpu hpv
    have hpe4 : p ∣ 3 * e ^ 4 := hp ▸ dvd_mul_of_dvd_left hpu v
    rcases hq.dvd_or_dvd hpe4 with h | h
    · have : IsCoprime (3:ℤ) n := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3
      exact hq.not_isUnit (this.isUnit_of_dvd' h hpn)
    · have hpe := hq.dvd_of_dvd_pow h
      have hpm2 : p ∣ m ^ 2 := by
        have : m ^ 2 = (v - u) + 6 * e ^ 2 := by linarith
        rw [this]; exact dvd_add (dvd_sub hpv hpu) (Dvd.dvd.mul_left (dvd_pow hpe two_ne_zero) 6)
      exact hq.not_isUnit (hme.isUnit_of_dvd' (hq.dvd_of_dvd_pow hpm2) hpe)

theorem cop2 {u v M E N : ℤ} (hME : IsCoprime M E) (h3 : ¬ (3:ℤ) ∣ N)
    (hs : u + v = M ^ 2 + 3 * E ^ 2) (hd : (v - u) ^ 2 = N ^ 2) (hp : u * v = 3 * E ^ 4) (hE : E ≠ 0) :
    IsCoprime u v := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨rfl, rfl⟩
    have : E ^ 4 = 0 := by linarith
    exact hE (pow_eq_zero_iff (by norm_num) |>.1 this)
  · intro p hq hpu hpv
    have hpN : p ∣ N := hq.dvd_of_dvd_pow (hd ▸ dvd_pow (dvd_sub hpv hpu) two_ne_zero)
    have hpe4 : p ∣ 3 * E ^ 4 := hp ▸ dvd_mul_of_dvd_left hpu v
    rcases hq.dvd_or_dvd hpe4 with h | h
    · have : IsCoprime (3:ℤ) N := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3
      exact hq.not_isUnit (this.isUnit_of_dvd' h hpN)
    · have hpe := hq.dvd_of_dvd_pow h
      have hpm2 : p ∣ M ^ 2 := by
        have : M ^ 2 = (u + v) - 3 * E ^ 2 := by linarith
        rw [this]; exact dvd_sub (dvd_add hpu hpv) (Dvd.dvd.mul_left (dvd_pow hpe two_ne_zero) 3)
      exact hq.not_isUnit (hME.isUnit_of_dvd' (hq.dvd_of_dvd_pow hpm2) hpe)

theorem e3 {e r s : ℤ} (hf : e ^ 2 = r ^ 2 * s ^ 2) (h : (3:ℤ) ∣ s ∨ (3:ℤ) ∣ r) : (3:ℤ) ∣ e := by
  apply Int.prime_three.dvd_of_dvd_pow (n := 2)
  rw [hf]
  rcases h with h | h
  · exact Dvd.dvd.mul_left (dvd_pow h two_ne_zero) _
  · exact Dvd.dvd.mul_right (dvd_pow h two_ne_zero) _

theorem core1 {u v m e n : ℤ} (hme : IsCoprime m e) (h3 : ¬ (3:ℤ) ∣ n)
    (hd : v - u = m ^ 2 - 6 * e ^ 2) (hs : u + v = n) (hp : u * v = 3 * e ^ 4) (he : e ≠ 0) :
    ∃ a b, IsCoprime a b ∧ m ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 ∧ e ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨r, s, hrs, hf2, hh⟩ := H3 (cop1 hme h3 hd hs hp he) he hp
  have hm : m ^ 2 = v - u + 6 * (r ^ 2 * s ^ 2) := by rw [← hf2]; linarith
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨s, r, hrs.symm, by rw [hm, h1, h2]; ring, by rw [hf2]; ring⟩
  · exfalso
    have hz := congrArg (Int.cast : ℤ → ZMod 3)
      (show m ^ 2 = -s ^ 4 + 3 * r ^ 4 + 6 * r ^ 2 * s ^ 2 by rw [hm, h1, h2]; ring)
    push_cast at hz
    have key : ∀ a b c : ZMod 3, a ^ 2 = -b ^ 4 + 3 * c ^ 4 + 6 * c ^ 2 * b ^ 2 → a = 0 ∧ b = 0 := by
      decide
    obtain ⟨hm0, hs0⟩ := key _ _ _ hz
    exact not_both3 hme (dvd3_of_zmod hm0) (e3 hf2 (Or.inl (dvd3_of_zmod hs0)))
  · exfalso
    have hz := congrArg (Int.cast : ℤ → ZMod 3)
      (show m ^ 2 = -r ^ 4 + 3 * s ^ 4 + 6 * s ^ 2 * r ^ 2 by rw [hm, h1, h2]; ring)
    push_cast at hz
    have key : ∀ a b c : ZMod 3, a ^ 2 = -b ^ 4 + 3 * c ^ 4 + 6 * c ^ 2 * b ^ 2 → a = 0 ∧ b = 0 := by
      decide
    obtain ⟨hm0, hs0⟩ := key _ _ _ hz
    exact not_both3 hme (dvd3_of_zmod hm0) (e3 hf2 (Or.inr (dvd3_of_zmod hs0)))
  · exact ⟨r, s, hrs, by rw [hm, h1, h2]; ring, hf2⟩

theorem core2 {u v M E N : ℤ} (hME : IsCoprime M E) (h3 : ¬ (3:ℤ) ∣ N)
    (hs : u + v = M ^ 2 + 3 * E ^ 2) (hd : (v - u) ^ 2 = N ^ 2) (hp : u * v = 3 * E ^ 4) (hE : E ≠ 0) :
    ∃ a b, IsCoprime a b ∧ M ^ 2 = a ^ 4 - 3 * a ^ 2 * b ^ 2 + 3 * b ^ 4 ∧ E ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨r, s, hrs, hf2, hh⟩ := H3 (cop2 hME h3 hs hd hp hE) hE hp
  have hE2 : 0 < E ^ 2 := by positivity
  have hM : M ^ 2 = u + v - 3 * (r ^ 2 * s ^ 2) := by rw [← hf2]; linarith
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨s, r, hrs.symm, by rw [hM, h1, h2]; ring, by rw [hf2]; ring⟩
  · exfalso; rw [h1, h2] at hs; nlinarith [sq_nonneg M, pow_two_nonneg (r ^ 2), pow_two_nonneg (s ^ 2)]
  · exact ⟨r, s, hrs, by rw [hM, h1, h2]; ring, hf2⟩
  · exfalso; rw [h1, h2] at hs; nlinarith [sq_nonneg M, pow_two_nonneg (r ^ 2), pow_two_nonneg (s ^ 2)]

end C36D

namespace C36D

theorem s2 {M E N : ℤ} (hME : IsCoprime M E) (hE : E ≠ 0)
    (h : N ^ 2 = M ^ 4 + 6 * M ^ 2 * E ^ 2 - 3 * E ^ 4) :
    ∃ a b, IsCoprime a b ∧ M ^ 2 = a ^ 4 - 3 * a ^ 2 * b ^ 2 + 3 * b ^ 4 ∧ E ^ 2 = a ^ 2 * b ^ 2 := by
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 → c = a ^ 2 + 3 * b ^ 2 := by
    decide
  have h2 : ((N : ℤ) : ZMod 2) = ((M ^ 2 + 3 * E ^ 2 : ℤ) : ZMod 2) := by
    push_cast; exact key _ _ _ hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = (M ^ 2 + 3 * E ^ 2) - N := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + N)) = 4 * (3 * E ^ 4) := by
    linear_combination (2 * k + (M ^ 2 + 3 * E ^ 2) - N + 2 * N) * e1 - h
  exact core2 hME (three_q1p hME h) (u := k) (v := k + N) (by linarith) (by ring)
    (mul_left_cancel₀ (by norm_num) hp4) hE

theorem s1pre {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0)
    (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    ∃ a b m', IsCoprime a b ∧ m' ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 ∧
      ((m' ^ 2 = 4 * m ^ 2 ∧ e ^ 2 = a ^ 2 * b ^ 2) ∨ (m' ^ 2 = m ^ 2 ∧ e ^ 2 = 4 * (a ^ 2 * b ^ 2))) := by
  have h3 := three_q1 hme h
  rcases Int.emod_two_eq_zero_or_one e with hev | hod
  · obtain ⟨f, rfl⟩ : (2:ℤ) ∣ e := Int.dvd_of_emod_eq_zero hev
    have hf : f ≠ 0 := by rintro rfl; simp at he
    have hz := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at hz
    have key : ∀ a b c : ZMod 2, a ^ 2 = b ^ 4 - 3 * b ^ 2 * (2 * c) ^ 2 + 3 * (2 * c) ^ 4 →
        b ^ 2 - 6 * c ^ 2 = a := by decide
    have h2 : ((m ^ 2 - 6 * f ^ 2 : ℤ) : ZMod 2) = ((n : ℤ) : ZMod 2) := by
      push_cast; exact key _ _ _ hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
    have e1 : 2 * k = n - (m ^ 2 - 6 * f ^ 2) := by push_cast at hk; linarith
    have hp4 : 4 * (k * (k + (m ^ 2 - 6 * f ^ 2))) = 4 * (3 * f ^ 4) := by
      linear_combination (2 * k + n - (m ^ 2 - 6 * f ^ 2) + 2 * (m ^ 2 - 6 * f ^ 2)) * e1 + h
    obtain ⟨a, b, hab, hm, hfab⟩ := core1 (u := k) (v := k + (m ^ 2 - 6 * f ^ 2)) (n := n)
      hme.of_mul_right_right h3 (by ring) (by linarith) (mul_left_cancel₀ (by norm_num) hp4) hf
    exact ⟨a, b, m, hab, hm, Or.inr ⟨rfl, by rw [mul_pow, hfab]; ring⟩⟩
  · have h2e : IsCoprime (2:ℤ) e :=
      (Int.prime_two.irreducible.coprime_iff_not_dvd).2 (by omega)
    have h34 : ¬ (3:ℤ) ∣ 4 * n := by
      intro hd
      rcases Int.prime_three.dvd_or_dvd hd with hd | hd
      · norm_num at hd
      · exact h3 hd
    obtain ⟨a, b, hab, hm, hfab⟩ := core1 (u := 2 * n - (2 * m ^ 2 - 3 * e ^ 2))
      (v := 2 * n + (2 * m ^ 2 - 3 * e ^ 2)) (m := 2 * m) (n := 4 * n)
      (h2e.mul_left hme) h34 (by ring) (by ring) (by linear_combination 4 * h) he
    exact ⟨a, b, 2 * m, hab, hm, Or.inl ⟨by ring, hfab⟩⟩

theorem pm1 {b : ℤ} (hb : b ≠ 0) (h : 0 ≤ 1 + 6 * b ^ 2 - 3 * b ^ 4) : b ^ 2 = 1 := by
  have hb1 : |b| ≤ 1 := by
    by_contra hc
    push_neg at hc
    have : 4 ≤ b ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
    nlinarith
  have := abs_le.mp hb1
  have : b = 1 ∨ b = -1 := by omega
  rcases this with rfl | rfl <;> norm_num

theorem two_le_sq {a : ℤ} (ha : a ≠ 0) (h1 : a ^ 2 ≠ 1) : 2 ≤ a ^ 2 := by
  have : 0 < a ^ 2 := by positivity
  have : 1 ≤ a ^ 2 := this
  exact lt_of_le_of_ne this (Ne.symm h1)

theorem s1 {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0)
    (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    m ^ 2 = e ^ 2 ∨ ∃ s r N : ℤ, IsCoprime s r ∧ N ^ 2 = s ^ 4 + 6 * s ^ 2 * r ^ 2 - 3 * r ^ 4 ∧
      r ≠ 0 ∧ r ^ 2 < e ^ 2 ∧ s ^ 2 ≠ 1 := by
  obtain ⟨a, b, m', hab, hm', hc⟩ := s1pre hme he h
  have he2 : 0 < e ^ 2 := by positivity
  have hab0 : a ≠ 0 ∧ b ≠ 0 := by
    constructor <;> rintro rfl <;> rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2 <;> simp [h2] at he2
  by_cases ha1 : a ^ 2 = 1
  · left
    have hb := pm1 hab0.2 (by rw [show (1:ℤ) = a ^ 4 by nlinarith [ha1]] ; nlinarith [sq_nonneg m', ha1])
    have hm4 : m' ^ 2 = 4 := by
      rw [hm', show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, ha1, hb]; norm_num
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, ha1, hb]; linarith
    · rw [h2, ha1, hb]; linarith
  · right
    have h2a := two_le_sq hab0.1 ha1
    have hb2 : 0 < b ^ 2 := by have := hab0.2; positivity
    refine ⟨a, b, m', hab, ?_, hab0.2, ?_, ha1⟩
    · rw [← hm']
    · rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> nlinarith

theorem q1_desc : ∀ k : ℕ, ∀ m e n : ℤ, e.natAbs = k → e ≠ 0 → IsCoprime m e →
    n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 → m ^ 2 = e ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m e n hk he hme h
  rcases s1 hme he h with h1 | ⟨s, r, N, hsr, hN, hr0, hlt, hs1⟩
  · exact h1
  exfalso
  obtain ⟨a, b, hab, hs2, hr2⟩ := s2 hsr hr0 hN
  have hb0 : b ≠ 0 := by rintro rfl; simp at hr2; exact hr0 hr2
  have ha0 : a ≠ 0 := by rintro rfl; simp at hr2; exact hr0 hr2
  have ha1 : 1 ≤ a ^ 2 := by have : 0 < a ^ 2 := by positivity
                             exact this
  have hble : b ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith [sq_nonneg b]
  have hlt' : b.natAbs < k := by rw [← hk]; exact Int.natAbs_lt_iff_sq_lt.2 (by linarith)
  have hab2 := ih _ hlt' a b s rfl hb0 hab hs2
  have hu : IsUnit a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab2 with h' | h'
    · exact hab.isUnit_of_dvd' dvd_rfl (by rw [h'])
    · exact hab.isUnit_of_dvd' dvd_rfl (by rw [h']; exact neg_dvd.2 dvd_rfl)
  have ha2 : a ^ 2 = 1 := by
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> norm_num
  apply hs1
  rw [hs2, show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, ← hab2, ha2]; norm_num

end C36D

namespace C36D

theorem rat_sq_ne_three (r : ℚ) : r ^ 2 ≠ 3 := by
  intro h
  have hs : Real.sqrt ((3:ℕ) : ℝ) = ((|r| : ℚ) : ℝ) := by
    rw [show ((3:ℕ):ℝ) = ((r ^ 2 : ℚ) : ℝ) by rw [h]; norm_num]
    push_cast
    rw [Real.sqrt_sq_eq_abs]
  exact Nat.prime_three.irrational_sqrt ⟨|r|, hs.symm⟩

/-- integer quartic over ℚ: u⁴ - 3u² + 3 = T² forces u² = 1 -/
theorem rat_quartic (u T : ℚ) (h : u ^ 4 - 3 * u ^ 2 + 3 = T ^ 2) : u ^ 2 = 1 := by
  set m : ℤ := u.num
  set e : ℤ := (u.den : ℤ)
  have he : (e : ℚ) ≠ 0 := by simp [e]
  have he0 : e ≠ 0 := by exact_mod_cast he
  have hu : u = (m : ℚ) / e := (Rat.num_div_den u).symm
  have hkey : (T * (e : ℚ) ^ 2) ^ 2 = (m : ℚ) ^ 4 - 3 * (m : ℚ) ^ 2 * (e : ℚ) ^ 2 + 3 * (e : ℚ) ^ 4 := by
    rw [hu] at h; field_simp at h; linear_combination -h
  obtain ⟨n, hn⟩ := rat_sq_int_is_int (T * (e : ℚ) ^ 2) (m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4)
    (by rw [hkey]; push_cast; ring)
  have hint : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 := by
    have : ((n ^ 2 : ℤ) : ℚ) = ((m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 : ℤ) : ℚ) := by
      push_cast; rw [hn, hkey]
    exact_mod_cast this
  have hcop : IsCoprime m e := Int.isCoprime_iff_gcd_eq_one.mpr u.reduced
  have hme := q1_desc _ m e n rfl he0 hcop hint
  rw [hu, div_pow]
  have : ((m : ℚ)) ^ 2 = (e : ℚ) ^ 2 := by exact_mod_cast hme
  rw [this, div_self (pow_ne_zero 2 he)]

theorem quart_id {P Q R : ℚ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (key : (P ^ 4 - 12 * Q * P ^ 2 + 48 * Q ^ 2) * P ^ 2 = R ^ 2) :
    (P ^ 2 / (4 * Q)) ^ 2 - 3 * (P ^ 2 / (4 * Q)) + 3 = (R / (4 * Q * P)) ^ 2 := by
  rw [← sub_eq_zero]
  have : (P ^ 2 / (4 * Q)) ^ 2 - 3 * (P ^ 2 / (4 * Q)) + 3 - (R / (4 * Q * P)) ^ 2 =
      ((P ^ 4 - 12 * Q * P ^ 2 + 48 * Q ^ 2) * P ^ 2 - R ^ 2) / (16 * Q ^ 2 * P ^ 2) := by
    field_simp; ring
  rw [this, key, sub_self, zero_div]

theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 + 1) :
    (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3)) := by
  by_cases hy : y = 0
  · left; refine ⟨?_, hy⟩
    subst hy
    have : (x + 1) * ((x - 1/2) ^ 2 + 3/4) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · nlinarith [sq_nonneg (x - 1/2)]
  · right
    have hP : x ^ 2 + 2 * x - 2 ≠ 0 := by
      intro h0; exact rat_sq_ne_three (x + 1) (by linear_combination h0)
    have hQ : x ^ 3 + 1 ≠ 0 := by rw [← h]; positivity
    set S : ℚ := (x ^ 2 + 2 * x - 2) / (2 * y) with hS
    have hS2 : S ^ 2 = (x ^ 2 + 2 * x - 2) ^ 2 / (4 * (x ^ 3 + 1)) := by
      rw [hS, div_pow, mul_pow, h]; ring
    have hq : S ^ 4 - 3 * S ^ 2 + 3 =
        ((x ^ 6 + 20 * x ^ 3 - 8) / (4 * (x ^ 3 + 1) * (x ^ 2 + 2 * x - 2))) ^ 2 := by
      rw [show S ^ 4 = (S ^ 2) ^ 2 by ring, hS2]
      exact quart_id hP hQ (by ring)
    have h1 := rat_quartic S _ hq
    rw [hS2, div_eq_one_iff_eq (by positivity)] at h1
    have hx : x * ((x - 2) * ((x + 1) ^ 2 + 3)) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 hx with h0 | h0
    · left; refine ⟨h0, ?_⟩
      subst h0
      have : (y - 1) * (y + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h2 | h2
      · left; linarith
      · right; linarith
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · right
        have hx2 : x = 2 := by linarith
        refine ⟨hx2, ?_⟩
        subst hx2
        have : (y - 3) * (y + 3) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h2 | h2
        · left; linarith
        · right; linarith
      · exfalso; nlinarith [sq_nonneg (x + 1)]

end C36D

namespace C36R
open WeierstrassCurve WeierstrassCurve.Affine


instance : (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- the six rational points of 36a1 -/
def S : Finset (Option (ℚ × ℚ)) :=
  {none, some (-1, 0), some (0, 1), some (0, -1), some (2, 3), some (2, -3)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      rcases C36D.rat_points x y (by linear_combination he) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

/-- every rational point of y² = x³ + 1 is torsion -/
theorem isOfFinOrder (P : E.Point) : IsOfFinAddOrder P := isOfFinAddOrder_of_finite P

/-- **Rank 0 of 36a1** (y² = x³ + 1) in Mathlib's own Point group. -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end C36R


theorem C36_weakBSD_of_mult_rec (c : ArithmeticFunction ℤ) (hc : ∀ n, c n = c36 n) (hm : c.IsMultiplicative)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E :=
  C36_weakBSD_of_arith2 C36R.rank_zero c hc hm hrec (fun p hp k hk => C36_LFunction_bad p hp k hk)


/-! ===== c36 multiplicativity + Hecke recursion, ported from the E32 Gaussian template to ℤ√-3 ===== -/

theorem c36_one : c36 1 = 1 := by decide

theorem c36_two_dvd {n : ℕ} (hn : 2 ∣ n) : c36 n = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, _, h3⟩ := hab
  exfalso
  obtain ⟨k1, e1⟩ := Int.even_mul_pred_self ab.1
  obtain ⟨k2, e2⟩ := Int.even_mul_pred_self ab.2
  obtain ⟨m, rfl⟩ := hn
  push_cast at h1
  have : ab.1 + ab.2 = 2 * (m : ℤ) - 2 * ab.2 - 2 * k1 - 6 * k2 := by
    linear_combination h1 - e1 - 3 * e2
  omega

theorem c36_three_dvd {n : ℕ} (hn : 3 ∣ n) : c36 n = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, h2, _⟩ := hab
  exfalso
  have e : (ab.1 ^ 2 + 3 * ab.2 ^ 2) % 3 = 1 := by
    simp [pow_two, Int.add_emod, Int.mul_emod, h2]
  obtain ⟨m, rfl⟩ := hn
  push_cast at h1
  rw [h1] at e
  omega

def N3 (x y : ℤ) : Prop := x % 3 = 1 ∧ (x + y) % 2 = 1

instance (x y : ℤ) : Decidable (N3 x y) := by unfold N3; infer_instance

lemma mod3_iff (x : ℤ) : x % 3 = 1 ↔ (x : ZMod 3) = 1 := by
  have h := ZMod.intCast_eq_intCast_iff' x 1 3
  push_cast at h
  constructor
  · intro h'; exact h.mpr (by omega)
  · intro h'; have := h.mp h'; omega

lemma mod2_iff (x : ℤ) : x % 2 = 1 ↔ (x : ZMod 2) = 1 := by
  have h := ZMod.intCast_eq_intCast_iff' x 1 2
  push_cast at h
  constructor
  · intro h'; exact h.mpr (by omega)
  · intro h'; have := h.mp h'; omega

lemma n3_iff' (x y : ℤ) : N3 x y ↔ (x : ZMod 3) = 1 ∧ (x : ZMod 2) + (y : ZMod 2) = 1 := by
  unfold N3; rw [mod3_iff, mod2_iff, Int.cast_add]

theorem n3_mul {a b c d : ℤ} (h1 : N3 a b) (h2 : N3 c d) :
    N3 (a * c + -3 * b * d) (a * d + b * c) := by
  rw [n3_iff'] at *
  obtain ⟨ha, hab⟩ := h1
  obtain ⟨hc, hcd⟩ := h2
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h2' : (2 : ZMod 2) = 0 := by decide
  push_cast
  constructor
  · linear_combination (c : ZMod 3) * ha + hc + (-(b : ZMod 3) * d) * h3
  · linear_combination ((c : ZMod 2) + d) * hab + hcd + (-2 * (b : ZMod 2) * d) * h2'

theorem n3_div {a b c d : ℤ} (h1 : N3 a b) (h : N3 (a * c + -3 * b * d) (a * d + b * c)) :
    N3 c d := by
  rw [n3_iff'] at *
  obtain ⟨ha, hab⟩ := h1
  obtain ⟨hx, hxy⟩ := h
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h2' : (2 : ZMod 2) = 0 := by decide
  push_cast at hx hxy
  constructor
  · linear_combination hx - (c : ZMod 3) * ha + ((b : ZMod 3) * d) * h3
  · linear_combination hxy - ((c : ZMod 2) + d) * hab + (2 * (b : ZMod 2) * d) * h2'

lemma n3_neg_mul {P a b : ℤ} (hP3 : P % 3 = 2) (hP2 : P % 2 = 1) :
    N3 (P * a) (P * b) ↔ N3 (-a) (-b) := by
  rw [n3_iff', n3_iff']
  have e3 : (P : ZMod 3) = -1 := by
    have h := ZMod.intCast_eq_intCast_iff' P (-1) 3
    push_cast at h
    exact h.mpr (by omega)
  have e2 : (P : ZMod 2) = 1 := by
    have h := ZMod.intCast_eq_intCast_iff' P 1 2
    push_cast at h
    exact h.mpr (by omega)
  push_cast
  rw [e3, e2, ZMod.neg_eq_self_mod_two (a : ZMod 2), ZMod.neg_eq_self_mod_two (b : ZMod 2)]
  simp

/-! the norm-form set -/
def cS (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)

lemma c36_defM (n : ℕ) : c36 n = (cS n).sum (fun ab => ab.1) := rfl

lemma bound3 {a b n : ℤ} (h : a ^ 2 + 3 * b ^ 2 = n) : (-n ≤ a ∧ a ≤ n) ∧ (-n ≤ b ∧ b ≤ n) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - 1),
    sq_nonneg (a + 1), sq_nonneg (b - 1), sq_nonneg (b + 1)]

lemma mem_cS (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ cS n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ N3 ab.1 ab.2 := by
  unfold cS N3
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩; exact ⟨bound3 h, h, hn⟩

/-! inert primes p ≡ 2 mod 3, p odd -/
theorem inert3_dvd {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (hp2 : p ≠ 2) {a b : ℤ}
    (h : (p : ℤ) ∣ a ^ 2 + 3 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have hz : (a : ZMod p) ^ 2 + 3 * (b : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 3 * b ^ 2) p).mpr h
    push_cast at this; exact this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : ((p : ℕ) : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by exact_mod_cast h0)
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) hd'
    have := hp.out.two_le
    omega
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    set t := (a : ZMod p) / b with htdef
    have hta : t * b = a := div_mul_cancel₀ _ hb
    have ht : (t ^ 2 + 3) * (b : ZMod p) ^ 2 = 0 := by
      rw [← hz, ← hta]; ring
    have ht' : t ^ 2 + 3 = 0 := by
      rcases mul_eq_zero.mp ht with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h') hb
    set ω := (t - 1) * (2 : ZMod p)⁻¹ with hωdef
    have hω2 : 2 * ω = t - 1 := by
      rw [show 2 * ω = (t - 1) * (2 * 2⁻¹) by simp only [hωdef]; ring, mul_inv_cancel₀ h2, mul_one]
    have hq4 : 4 * (ω ^ 2 + ω + 1) = 0 := by
      have e : 4 * (ω ^ 2 + ω + 1) = (2 * ω) ^ 2 + 2 * (2 * ω) + 4 := by ring
      rw [e, hω2]; linear_combination ht'
    have hq : ω ^ 2 + ω + 1 = 0 := by
      have h4 : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      rcases mul_eq_zero.mp hq4 with h' | h'
      · exact absurd h' h4
      · exact h'
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hq
    have hω1 : ω = 1 := by rw [← cbrt_inert p h3 ω, hω3, one_pow]
    rw [hω1] at hq
    have h3z : ((3 : ℤ) : ZMod p) = 0 := by push_cast; linear_combination hq
    have hd : ((p : ℕ) : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h3z
    have hd' : p ∣ 3 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) hd'
    omega
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simpa using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

lemma inert3_split {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (hp2 : p ≠ 2) (k : ℕ) {a b : ℤ}
    (h : a ^ 2 + 3 * b ^ 2 = (p : ℤ) ^ (k + 2)) :
    ∃ a' b', a = p * a' ∧ b = p * b' ∧ a' ^ 2 + 3 * b' ^ 2 = (p : ℤ) ^ k := by
  have hd : (p : ℤ) ∣ a ^ 2 + 3 * b ^ 2 := by rw [h]; exact dvd_pow_self _ (by omega)
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert3_dvd h3 hp2 hd
  refine ⟨a', b', rfl, rfl, ?_⟩
  have hp2' : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  apply mul_left_cancel₀ hp2'
  rw [pow_add] at h
  linear_combination h

theorem c36_inert_step {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (hp2 : p ≠ 2) (k : ℕ) :
    c36 (p ^ (k + 2)) = -(p : ℤ) * c36 (p ^ k) := by
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hP3 : (p : ℤ) % 3 = 2 := by omega
  have hP2 : (p : ℤ) % 2 = 1 := by omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [c36_defM, c36_defM, Finset.mul_sum]
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (-(ab.1 / (p:ℤ)), -(ab.2 / (p:ℤ))))
    (fun ab : ℤ × ℤ => (-(p:ℤ) * ab.1, -(p:ℤ) * ab.2))
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    rw [mem_cS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert3_split h3 hp2 k h
    dsimp only at hn ⊢
    rw [Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0]
    push_cast
    exact ⟨by linear_combination h', (n3_neg_mul hP3 hP2).mp hn⟩
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    rw [mem_cS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h ⊢
    dsimp only at hn ⊢
    refine ⟨by linear_combination (p:ℤ) ^ 2 * h, ?_⟩
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    rw [e1, e2, n3_neg_mul hP3 hP2, neg_neg, neg_neg]
    exact hn
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert3_split h3 hp2 k h
    simp only [Int.mul_ediv_cancel_left _ hp0, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b⟩ hab
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    simp only [e1, e2, Int.mul_ediv_cancel_left _ hp0, neg_neg]
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert3_split h3 hp2 k h
    simp only [Int.mul_ediv_cancel_left _ hp0]
    ring

/-! ℤ√-3 -/
abbrev ZE := ℤ√(-3)

instance : NoZeroDivisors ZE where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have h1 := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul] at h1
    have h0 : Zsqrtd.norm (0 : ZE) = 0 := by simp [Zsqrtd.norm_def]
    rw [h0] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).mp h2)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp h2)

instance : IsDomain ZE := NoZeroDivisors.to_isDomain _

def NE (z : ZE) : Prop := N3 z.re z.im

lemma normE (z : ZE) : Zsqrtd.norm z = z.re ^ 2 + 3 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem ne_mul {z w : ZE} (hz : NE z) (hw : NE w) : NE (z * w) := by
  unfold NE at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  exact n3_mul hz hw

theorem ne_div {z w : ZE} (hz : NE z) (hzw : NE (z * w)) : NE w := by
  unfold NE at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at hzw
  exact n3_div hz hzw

theorem ne_one : NE 1 := by unfold NE N3; decide

lemma ne_star {z : ZE} (hz : NE z) : NE (star z) := by
  unfold NE N3 at *
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  omega

def toE (ab : ℤ × ℤ) : ZE := ⟨ab.1, ab.2⟩

lemma toE_injective : Function.Injective toE := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toE, Zsqrtd.mk.injEq] at h
  rw [h.1, h.2]

def eS (n : ℕ) : Finset ZE := (cS n).image toE

theorem c36_eq_E (n : ℕ) : c36 n = (eS n).sum (fun z => z.re) := by
  rw [c36_defM, eS, Finset.sum_image (fun x _ y _ h => toE_injective h)]
  rfl

theorem eS_spec {n : ℕ} {z : ZE} (hz : z ∈ eS n) : Zsqrtd.norm z = n ∧ NE z := by
  rw [eS, Finset.mem_image] at hz
  obtain ⟨ab, hab, rfl⟩ := hz
  rw [mem_cS] at hab
  refine ⟨?_, hab.2⟩
  rw [normE]
  simp only [toE]
  linear_combination hab.1

lemma ne_unit_eq_one {u w : ZE} (hu : NE u) (huw : NE (u * w)) (hw : Zsqrtd.norm w = 1) : w = 1 := by
  obtain ⟨x, y⟩ := w
  obtain ⟨a, b⟩ := u
  rw [normE] at hw
  simp only at hw
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  unfold NE at hu huw
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at huw
  simp only at hu huw
  unfold N3 at hu huw
  interval_cases x <;> interval_cases y <;> first
    | rfl
    | (exfalso; omega)
    | (exfalso; norm_num at hw; done)
    | (exfalso; ring_nf at huw; omega)
    | (exfalso; simp only [mul_neg, mul_one, mul_zero, neg_mul, one_mul, zero_mul, add_zero, zero_add, sub_zero, neg_zero, neg_neg] at huw; omega)

theorem isCoprime_of_norm_coprimeE {u v : ZE}
    (h : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v)) : IsCoprime u v := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨(a : ZE) * star u, (b : ZE) * star v, ?_⟩
  have h1 := Zsqrtd.norm_eq_mul_conj u
  have h2 := Zsqrtd.norm_eq_mul_conj v
  have h3 : ((a * Zsqrtd.norm u + b * Zsqrtd.norm v : ℤ) : ZE) = 1 := by rw [hab]; simp
  push_cast at h3
  rw [h1, h2] at h3
  linear_combination h3

lemma ne_ne_zero {z : ZE} (hz : NE z) : z ≠ 0 := by
  rintro rfl
  unfold NE N3 at hz
  simp at hz

theorem mul_injective_ne {m n : ℕ} (hmn : Nat.Coprime m n) {u u' v v' : ZE}
    (hu : u ∈ eS m) (hu' : u' ∈ eS m) (hv : v ∈ eS n) (hv' : v' ∈ eS n)
    (h : u * v = u' * v') : u = u' ∧ v = v' := by
  obtain ⟨Nu, Du⟩ := eS_spec hu
  obtain ⟨Nu', Du'⟩ := eS_spec hu'
  obtain ⟨Nv', -⟩ := eS_spec hv'
  have hcop : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v') := by
    rw [Nu, Nv']; exact Nat.isCoprime_iff_coprime.mpr hmn
  obtain ⟨w, hw⟩ := (isCoprime_of_norm_coprimeE hcop).dvd_of_dvd_mul_right ⟨v, h.symm⟩
  have hu0 : u ≠ 0 := ne_ne_zero Du
  have hn0 : Zsqrtd.norm u ≠ 0 := by
    intro h0
    exact hu0 ((Zsqrtd.norm_eq_zero_iff (by norm_num) u).mp h0)
  have hnw : Zsqrtd.norm w = 1 := by
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul, Nu', ← Nu] at this
    apply mul_left_cancel₀ hn0
    rw [mul_one]; exact this.symm
  have hw1 : w = 1 := ne_unit_eq_one Du (hw ▸ Du') hnw
  rw [hw1, mul_one] at hw
  refine ⟨hw.symm, ?_⟩
  rw [hw] at h
  exact mul_left_cancel₀ hu0 h

lemma star_mem_eS {n : ℕ} {z : ZE} (hz : z ∈ eS n) : star z ∈ eS n := by
  rw [eS, Finset.mem_image] at hz ⊢
  obtain ⟨ab, hab, rfl⟩ := hz
  refine ⟨(ab.1, -ab.2), ?_, rfl⟩
  rw [mem_cS] at hab ⊢
  obtain ⟨h1, h2⟩ := hab
  refine ⟨by simpa using h1, ?_⟩
  unfold N3 at h2 ⊢
  simp only
  omega

lemma mem_eS_of {n : ℕ} {w : ZE} (hN : Zsqrtd.norm w = n) (hD : NE w) : w ∈ eS n := by
  have h : w.re ^ 2 + 3 * w.im ^ 2 = (n : ℤ) := by rw [← hN, normE]
  exact Finset.mem_image.mpr ⟨(w.re, w.im), (mem_cS n _).mpr ⟨h, hD⟩, rfl⟩

/-! a normalized element of prime norm is a PRIME of ℤ√-3 (kernel of ℤ√-3 → ZMod p) -/
theorem prime_of_eS {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) : Prime z := by
  haveI := Fact.mk hp
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  have hz0 : z ≠ 0 := ne_ne_zero Dz
  have hzz : z * star z = ((p : ℤ) : ZE) := by rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hN : z.re ^ 2 + 3 * z.im ^ 2 = p := by rw [← normE, Nz]
  have hb : (z.im : ZMod p) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    have ha : (p : ℤ) ∣ z.re := by
      have : (p : ℤ) ∣ z.re ^ 2 := ⟨1 - 3 * p * c ^ 2, by rw [hc] at hN; linear_combination hN⟩
      exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow this
    obtain ⟨e, he⟩ := ha
    rw [he, hc] at hN
    have h2 : (p : ℤ) * (p * (e ^ 2 + 3 * c ^ 2)) = p * 1 := by linear_combination hN
    have h1 := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) h2
    have hd : (p : ℤ) ∣ 1 := ⟨_, h1.symm⟩
    have := Int.le_of_dvd one_pos hd
    have := hp.two_le
    omega
  have hN' : (z.re : ZMod p) ^ 2 + 3 * (z.im : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hN
    push_cast at this
    rw [this]; exact ZMod.natCast_self p
  set r : ZMod p := -(z.re : ZMod p) / z.im with hr
  have hrb : r * z.im = -(z.re : ZMod p) := div_mul_cancel₀ _ hb
  have hrr : r * r = ((-3 : ℤ) : ZMod p) := by
    have h0 : (r * r + 3) * (z.im : ZMod p) ^ 2 = 0 := by
      have e : (r * r + 3) * (z.im : ZMod p) ^ 2 = (r * z.im) ^ 2 + 3 * (z.im : ZMod p) ^ 2 := by ring
      rw [e, hrb, neg_sq]; exact hN'
    rcases mul_eq_zero.mp h0 with h | h
    · push_cast; linear_combination h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hb
  let φ : ZE →+* ZMod p := Zsqrtd.lift ⟨r, hrr⟩
  have hφ : ∀ x : ZE, φ x = (x.re : ZMod p) + (x.im : ZMod p) * r := fun x => by
    simp [φ, Zsqrtd.lift_apply_apply]
  have hφz : φ z = 0 := by rw [hφ]; linear_combination hrb
  have hsz0 : star z ≠ 0 := by
    intro h; apply hz0; have := congrArg star h; simpa using this
  have key : ∀ x : ZE, φ x = 0 → z ∣ x := by
    intro x hx
    rw [hφ] at hx
    have hre0 : ((x * star z).re : ZMod p) = 0 := by
      rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
      push_cast
      have hT : ((x.re : ZMod p) * z.re + -3 * x.im * -(z.im : ZMod p)) * (z.im : ZMod p) = 0 := by
        linear_combination ((z.re : ZMod p) * z.im) * hx - ((z.re : ZMod p) * x.im) * hrb
          + (x.im : ZMod p) * hN'
      rcases mul_eq_zero.mp hT with h | h
      · exact h
      · exact absurd h hb
    have him0 : ((x * star z).im : ZMod p) = 0 := by
      rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
      push_cast
      linear_combination (-(z.im : ZMod p)) * hx + (x.im : ZMod p) * hrb
    obtain ⟨c1, hc1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hre0
    obtain ⟨c2, hc2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp him0
    have hxt : x * star z = (z * ⟨c1, c2⟩) * star z := by
      rw [mul_comm z, mul_assoc, hzz]
      apply Zsqrtd.ext
      · rw [hc1]; simp [Zsqrtd.re_mul, mul_comm]
      · rw [hc2]; simp [Zsqrtd.im_mul, mul_comm]
    exact ⟨⟨c1, c2⟩, mul_right_cancel₀ hsz0 hxt⟩
  refine ⟨hz0, fun hu => ?_, fun a b hab => ?_⟩
  · have := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [Nz] at this
    have h1 : p = 1 := by simpa using this
    exact hp.one_lt.ne' h1
  · have h0 : φ (a * b) = 0 := by
      obtain ⟨c, hc⟩ := hab
      rw [hc, map_mul, hφz, zero_mul]
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (key a h)
    · exact Or.inr (key b h)

theorem eS_prime_unique {p : ℕ} (hp : p.Prime) {z z' : ZE}
    (hz : z ∈ eS p) (hz' : z' ∈ eS p) : z' = z ∨ z' = star z := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  obtain ⟨Nz', Dz'⟩ := eS_spec hz'
  have hpz : Prime z := prime_of_eS hp hz
  have hdiv : z ∣ z' * star z' := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz', ← Nz, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right z (star z)
  have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
  rcases hpz.dvd_or_dvd hdiv with ⟨w, hw⟩ | ⟨w, hw⟩
  · left
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := ne_unit_eq_one Dz (hw ▸ Dz') hnw
    rw [hw, this, mul_one]
  · right
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := ne_unit_eq_one Dz (hw ▸ ne_star Dz') hnw
    rw [this, mul_one] at hw
    rw [← hw, star_star]

lemma zE_ne_star {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) : z ≠ star z := by
  intro h
  have him : z.im = 0 := by
    have := congrArg Zsqrtd.im h
    rw [Zsqrtd.im_star] at this
    omega
  obtain ⟨Nz, -⟩ := eS_spec hz
  rw [Zsqrtd.norm_def, him] at Nz
  have hk : z.re.natAbs * z.re.natAbs = p := by
    have : z.re * z.re = (p : ℤ) := by linarith
    have h2 := congrArg Int.natAbs this
    rw [Int.natAbs_mul] at h2
    simpa using h2
  rw [← hk, Nat.prime_mul_iff] at hp
  rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)

theorem c36_prime_eq_two_re {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) :
    c36 p = 2 * z.re := by
  have hsub : eS p = {z, star z} := by
    ext w
    constructor
    · intro hw
      rcases eS_prime_unique hp hz hw with h | h <;> simp [h]
    · intro hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz
      · exact star_mem_eS hz
  rw [c36_eq_E, hsub, Finset.sum_pair (zE_ne_star hp hz), Zsqrtd.re_star]
  ring

theorem eS_ppow_form {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) :
    ∀ k : ℕ, ∀ w : ZE, w ∈ eS (p ^ k) → ∃ j m : ℕ, j + m = k ∧ w = z ^ j * star z ^ m := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  have hpz : Prime z := prime_of_eS hp hz
  have hzz : z * star z = ((p : ℤ) : ZE) := by rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro k
  induction k with
  | zero =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := eS_spec hw
    refine ⟨0, 0, rfl, ?_⟩
    have := ne_unit_eq_one ne_one (by simpa using Dw) (by simpa using Nw)
    simpa using this
  | succ k ih =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := eS_spec hw
    have hdiv : z ∣ w * star w := by
      rw [← Zsqrtd.norm_eq_mul_conj, Nw]
      push_cast
      rw [show (p : ZE) = ((p : ℤ) : ZE) from (Int.cast_natCast p).symm, ← hzz, mul_pow]
      exact Dvd.dvd.mul_right (dvd_pow_self z (Nat.succ_ne_zero k)) _
    have normcancel : ∀ v : ZE, Zsqrtd.norm (z * v) = ((p ^ (k + 1) : ℕ) : ℤ) →
        Zsqrtd.norm v = ((p ^ k : ℕ) : ℤ) := by
      intro v hv
      rw [Zsqrtd.norm_mul, Nz] at hv
      push_cast at hv ⊢
      apply mul_left_cancel₀ hp0
      rw [hv]; ring
    rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
    · have Dv : NE v := ne_div Dz (hv ▸ Dw)
      have Nv := normcancel v (hv ▸ Nw)
      obtain ⟨j, m, hjm, rfl⟩ := ih v (mem_eS_of Nv Dv)
      exact ⟨j + 1, m, by omega, by rw [hv]; ring⟩
    · have Dsw : NE (star w) := ne_star Dw
      have Dv : NE v := ne_div Dz (hv ▸ Dsw)
      have Nsw : Zsqrtd.norm (star w) = ((p ^ (k + 1) : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nw]
      have Nv := normcancel v (hv ▸ Nsw)
      have Nsv : Zsqrtd.norm (star v) = ((p ^ k : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nv]
      obtain ⟨j, m, hjm, hsv⟩ := ih (star v) (mem_eS_of Nsv (ne_star Dv))
      refine ⟨j, m + 1, by omega, ?_⟩
      have hw' : w = star z * star v := by
        have := congrArg star hv
        rw [star_star, star_mul'] at this
        rw [this]
      rw [hw', hsv]; ring

def powSumE (x y : ZE) (k : ℕ) : ZE :=
  ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)

lemma re_sumE (s : Finset ℕ) (f : ℕ → ZE) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

lemma ne_pow {z : ZE} (hz : NE z) (n : ℕ) : NE (z ^ n) := by
  induction n with
  | zero => simpa using ne_one
  | succ n ih => rw [pow_succ]; exact ne_mul ih hz

theorem towerE_inj {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    Set.InjOn (fun j => z ^ j * star z ^ (k - j)) (Finset.range (k + 1) : Set ℕ) := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  have hpz : Prime z := prime_of_eS hp hz
  have hz0 : z ≠ 0 := hpz.ne_zero
  have hsz0 : star z ≠ 0 := by
    intro h; apply hz0; have := congrArg star h; simpa using this
  have key : ∀ i j, i < j → j ≤ k → z ^ i * star z ^ (k - i) ≠ z ^ j * star z ^ (k - j) := by
    intro i j hij hjk heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have e1 : k - i = (k - (i + (d + 1))) + (d + 1) := by omega
    rw [e1, pow_add, pow_add] at heq
    have hc : z ^ i * star z ^ (k - (i + (d + 1))) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ hsz0)
    have heq2 : (z ^ i * star z ^ (k - (i + (d + 1)))) * star z ^ (d + 1)
        = (z ^ i * star z ^ (k - (i + (d + 1)))) * z ^ (d + 1) := by
      linear_combination heq
    have hpow := mul_left_cancel₀ hc heq2
    have hdvd : z ∣ star z := by
      apply hpz.dvd_of_dvd_pow (n := d + 1)
      rw [hpow]; exact dvd_pow_self z (Nat.succ_ne_zero d)
    obtain ⟨u, hu⟩ := hdvd
    have hnu : Zsqrtd.norm u = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul] at this
      have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have hu1 := ne_unit_eq_one Dz (hu ▸ ne_star Dz) hnu
    rw [hu1, mul_one] at hu
    exact zE_ne_star hp hz hu.symm
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j h (by omega))
  · exact h
  · exact absurd hij.symm (key j i h (by omega))

theorem eS_ppow_eq {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    eS (p ^ k) = (Finset.range (k + 1)).image (fun j => z ^ j * star z ^ (k - j)) := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨j, m, hjm, rfl⟩ := eS_ppow_form hp hz k w hw
    exact ⟨j, Finset.mem_range.mpr (by omega), by rw [show k - j = m by omega]⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    apply mem_eS_of
    · have hn : ∀ (x : ZE) (n : ℕ), Zsqrtd.norm (x ^ n) = (Zsqrtd.norm x) ^ n :=
        fun x n => map_pow Zsqrtd.normMonoidHom x n
      rw [Zsqrtd.norm_mul, hn, hn, Zsqrtd.norm_conj, Nz]
      push_cast
      rw [← pow_add, show j + (k - j) = k by omega]
    · exact ne_mul (ne_pow Dz j) (ne_pow (ne_star Dz) (k - j))

theorem c36_ppow_split {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    c36 (p ^ k) = (powSumE z (star z) k).re := by
  rw [c36_eq_E, eS_ppow_eq hp hz k, Finset.sum_image (towerE_inj hp hz k), powSumE, re_sumE]

lemma powSumE_succ (x y : ZE) (k : ℕ) :
    powSumE x y (k + 1) = x ^ (k + 1) + y * powSumE x y k := by
  unfold powSumE
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have : k + 1 - i = (k - i) + 1 := by omega
  rw [this, pow_succ]
  ring

lemma powSumE_rec (x y : ZE) (k : ℕ) :
    powSumE x y (k + 2) = (x + y) * powSumE x y (k + 1) - x * y * powSumE x y k := by
  rw [powSumE_succ x y (k + 1), powSumE_succ x y k]; ring

theorem c36_split_rec {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    c36 (p ^ (k + 2)) = c36 p * c36 (p ^ (k + 1)) - (p : ℤ) * c36 (p ^ k) := by
  obtain ⟨Nz, -⟩ := eS_spec hz
  have hsum : z + star z = ((2 * z.re : ℤ) : ZE) := by
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star] <;> ring
  have hprod : z * star z = ((p : ℤ) : ZE) := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hre : ∀ (c : ℤ) (X : ZE), ((c : ZE) * X).re = c * X.re := by
    intro c X; simp [Zsqrtd.re_mul]
  rw [c36_ppow_split hp hz, c36_ppow_split hp hz, c36_ppow_split hp hz, c36_prime_eq_two_re hp hz,
    powSumE_rec, hsum, hprod, Zsqrtd.re_sub, hre, hre]

theorem c36_rep_exists (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (h3 : p % 3 = 1) :
    ∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = p ∧ a % 3 = 1 := by
  obtain ⟨γ, hγ1, hinj, hsum⟩ := c36_exists_gen p
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 3 with hmdef
  have hm : p - 1 = 3 * m := by omega
  have hm0 : 0 < m := by omega
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hγ1
    exact zero_ne_one hγ1
  have hω3 : (γ ^ m) ^ 3 = 1 := by rw [← pow_mul, mul_comm, ← hm, hγ1]
  have hω1 : γ ^ m ≠ 1 := by
    intro h
    have := hinj m 0 (by omega) (by omega) (by rw [pow_zero]; exact h)
    omega
  set U : ℕ → ℤ := fun k => T36 p ((γ ^ k) ^ 2) with hU
  have hper : ∀ k, U (k + 3) = U k := by
    intro k
    simp only [hU]
    rw [show (γ ^ (k + 3)) ^ 2 = γ ^ 6 * (γ ^ k) ^ 2 by ring, T36_twist6 p _ γ hγ0]
  have hper2 : ∀ k, U (k + 3) ^ 2 = U k ^ 2 := fun k => by rw [hper]
  have e1 := hsum (fun s => T36 p (s ^ 2))
  rw [U36_sum p hp2, hm] at e1
  have e1' := c36_sum_period3 U hper m
  simp only [hU] at e1'
  rw [e1'] at e1
  have e2 := hsum (fun s => T36 p (s ^ 2) ^ 2)
  rw [U36_sq_sum p hp2 hω3 hω1, hm] at e2
  have e2' := c36_sum_period3 (fun k => U k ^ 2) hper2 m
  simp only [hU] at e2'
  rw [e2'] at e2
  have h00 : T36 p ((0 : ZMod p) ^ 2) = 0 := by
    rw [show (0 : ZMod p) ^ 2 = 0 by ring]; exact T36_zero p hp2
  simp only [h00, zero_add, pow_zero, one_pow, pow_one] at e1 e2
  set A := T36 p 1
  set B := T36 p (γ ^ 2)
  set C := T36 p ((γ ^ 2) ^ 2)
  have hpm : (p : ℤ) - 1 = 3 * m := by
    have : ((p - 1 : ℕ) : ℤ) = ((3 * m : ℕ) : ℤ) := by rw [hm]
    push_cast [Nat.cast_sub hp.out.one_le] at this; linarith
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  have s1 : A + B + C = 0 := by
    have : (m : ℤ) * (A + B + C) = m * 0 := by linarith
    exact mul_left_cancel₀ hmz this
  have s2 : A ^ 2 + B ^ 2 + C ^ 2 = 6 * p := by
    have : (m : ℤ) * (A ^ 2 + B ^ 2 + C ^ 2) = m * (6 * p) := by rw [hpm] at e2; linarith
    exact mul_left_cancel₀ hmz this
  have hC : C = -A - B := by linarith
  rw [hC] at s2
  have hq : A ^ 2 + A * B + B ^ 2 = 3 * p := by nlinarith
  have hA2 : A % 2 = 0 := T36_one_even p hp2 hω3 hω1
  obtain ⟨X, hX⟩ := T36_one_mod3 p γ hγ1 hsum m hm
  set a := -(A / 2) with ha
  have hAa : A = -2 * a := by omega
  have hkey : (B - a) ^ 2 + 3 * a ^ 2 = 3 * p := by rw [hAa] at hq; linear_combination hq
  have h3d : (3 : ℤ) ∣ (B - a) := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨(p : ℤ) - a ^ 2, by linear_combination hkey⟩
  obtain ⟨b, hb⟩ := h3d
  have hab : a ^ 2 + 3 * b ^ 2 = p := by
    rw [hb] at hkey
    have : (3 : ℤ) * (a ^ 2 + 3 * b ^ 2) = 3 * p := by linear_combination hkey
    exact mul_left_cancel₀ (by norm_num) this
  have ha3 : a % 3 = 1 := by omega
  exact ⟨a, b, hab, ha3⟩

theorem exists_eS_split {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) : ∃ z, z ∈ eS p := by
  haveI := Fact.mk hp
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  obtain ⟨a, b, hab, ha⟩ := c36_rep_exists p hp5 h1
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpar : (a + b) % 2 = 1 := by
    obtain ⟨k1, e1⟩ := Int.even_mul_pred_self a
    obtain ⟨k2, e2⟩ := Int.even_mul_pred_self b
    have : a + b = (p : ℤ) - 2 * b - 2 * k1 - 6 * k2 := by linear_combination hab - e1 - 3 * e2
    omega
  exact ⟨_, Finset.mem_image_of_mem toE ((mem_cS p (a, b)).mpr ⟨hab, ha, hpar⟩)⟩

theorem sum_im_eS (n : ℕ) : ∑ w ∈ eS n, w.im = 0 := by
  have h : ∑ w ∈ eS n, w.im = ∑ w ∈ eS n, (star w).im := by
    apply Finset.sum_nbij' star star
    · intro w hw; exact star_mem_eS hw
    · intro w hw; exact star_mem_eS hw
    · intro w _; simp
    · intro w _; simp
    · intro w _; simp
  simp only [Zsqrtd.im_star, Finset.sum_neg_distrib] at h
  linarith

theorem c36_mul_of_split {m n : ℕ} (hmn : Nat.Coprime m n)
    (hsurj : ∀ w ∈ eS (m * n), ∃ u ∈ eS m, ∃ v ∈ eS n, w = u * v) :
    c36 (m * n) = c36 m * c36 n := by
  have hset : eS (m * n) = (eS m ×ˢ eS n).image (fun uv => uv.1 * uv.2) := by
    ext w
    rw [Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hsurj w hw
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_product] at huv
      obtain ⟨Nu, Du⟩ := eS_spec huv.1
      obtain ⟨Nv, Dv⟩ := eS_spec huv.2
      apply mem_eS_of _ (ne_mul Du Dv)
      rw [Zsqrtd.norm_mul, Nu, Nv]; push_cast; ring
  have hinj : Set.InjOn (fun uv : ZE × ZE => uv.1 * uv.2) (eS m ×ˢ eS n : Finset _) := by
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at huv huv'
    obtain ⟨e1, e2⟩ := mul_injective_ne hmn huv.1 huv'.1 huv.2 huv'.2 h
    rw [e1, e2]
  rw [c36_eq_E, hset, Finset.sum_image hinj, Finset.sum_product, c36_eq_E, c36_eq_E,
    Finset.sum_mul_sum]
  have him := sum_im_eS n
  have hterm : ∀ u v : ZE, (u * v).re = u.re * v.re - 3 * (u.im * v.im) := by
    intro u v; rw [Zsqrtd.re_mul]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, him, mul_zero, Finset.sum_const_zero,
    sub_zero]

lemma ne_norm {w : ZE} (hD : NE w) : Zsqrtd.norm w % 2 = 1 ∧ Zsqrtd.norm w % 3 = 1 := by
  unfold NE N3 at hD
  obtain ⟨h3, h2⟩ := hD
  rw [normE]
  obtain ⟨s, hs⟩ : ∃ s, w.re = 3 * s + 1 := ⟨w.re / 3, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, w.re + w.im = 2 * u + 1 := ⟨(w.re + w.im) / 2, by omega⟩
  have e1 : w.re ^ 2 + 3 * w.im ^ 2 = 3 * (3 * s ^ 2 + 2 * s + w.im ^ 2) + 1 := by rw [hs]; ring
  have hre : w.re = 2 * u + 1 - w.im := by linarith
  have e2 : w.re ^ 2 + 3 * w.im ^ 2 = 2 * (2 * u ^ 2 + 2 * u - 2 * u * w.im - w.im + 2 * w.im ^ 2) + 1 := by
    rw [hre]; ring
  constructor
  · rw [e2]; omega
  · rw [e1]; omega

theorem eS_split : ∀ m n : ℕ, Nat.Coprime m n → ∀ w ∈ eS (m * n),
    ∃ u ∈ eS m, ∃ v ∈ eS n, w = u * v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n hmn w hw
  obtain ⟨Nw, Dw⟩ := eS_spec hw
  have hodd := (ne_norm Dw).1
  have hodd3 := (ne_norm Dw).2
  rw [Nw] at hodd hodd3
  have peel : ∀ (q : ℕ) (π w' : ZE), π ∈ eS q → q ∣ m → 1 < q → w = π * w' → NE w' →
      ∃ u ∈ eS m, ∃ v ∈ eS n, w = u * v := by
    intro q π w' hπ hqm hq1 hwe Dw'
    obtain ⟨Nπ, Dπ⟩ := eS_spec hπ
    obtain ⟨m', rfl⟩ := hqm
    have hm'0 : m' ≠ 0 := by rintro rfl; simp at hodd
    have hm'lt : m' < q * m' := by
      have : 0 < m' := Nat.pos_of_ne_zero hm'0
      nlinarith
    have Nw' : Zsqrtd.norm w' = ((m' * n : ℕ) : ℤ) := by
      have h := congrArg Zsqrtd.norm hwe
      rw [Zsqrtd.norm_mul, Nπ, Nw] at h
      push_cast at h ⊢
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      apply mul_left_cancel₀ hq0
      linear_combination -h
    obtain ⟨u', hu', v, hv, rfl⟩ :=
      ih m' hm'lt n (Nat.Coprime.coprime_mul_left hmn) w' (mem_eS_of Nw' Dw')
    obtain ⟨Nu', Du'⟩ := eS_spec hu'
    refine ⟨π * u', mem_eS_of ?_ (ne_mul Dπ Du'), v, hv, by rw [hwe]; ring⟩
    rw [Zsqrtd.norm_mul, Nπ, Nu']; push_cast; ring
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp at hodd
    · exact ⟨1, mem_eS_of (by simp) ne_one, w, by simpa using hw, by ring⟩
  · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    set p := m.minFac with hpdef
    have hmn2 : (m * n) % 2 = 1 := by omega
    have hmn3 : (m * n) % 3 = 1 := by omega
    have hp2 : p ≠ 2 := by
      intro h2
      have h2m : 2 ∣ m * n := Dvd.dvd.mul_right (h2 ▸ hpm) n
      omega
    have hp3 : p ≠ 3 := by
      intro h3
      have h3m : 3 ∣ m * n := Dvd.dvd.mul_right (h3 ▸ hpm) n
      omega
    have h13 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 this with h | h <;> omega
      omega
    rcases h13 with h1 | h3
    · obtain ⟨z, hz⟩ := exists_eS_split hp h1
      obtain ⟨Nz, Dz⟩ := eS_spec hz
      have hpz : Prime z := prime_of_eS hp hz
      have hzp : z ∣ ((p : ℤ) : ZE) :=
        ⟨star z, by rw [← Zsqrtd.norm_eq_mul_conj, Nz]⟩
      have hdiv : z ∣ w * star w := by
        rw [← Zsqrtd.norm_eq_mul_conj, Nw]
        obtain ⟨k, hk⟩ := hpm
        rw [hk]
        have : (((p * k * n : ℕ) : ℤ) : ZE) = ((p : ℤ) : ZE) * (((k * n : ℕ) : ℤ) : ZE) := by
          push_cast; ring
        rw [this]
        exact Dvd.dvd.mul_right hzp _
      rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact peel p z v hz hpm hp.one_lt hv (ne_div Dz (hv ▸ Dw))
      · have Dv : NE v := ne_div Dz (hv ▸ ne_star Dw)
        have hw' : w = star z * star v := by
          have := congrArg star hv
          rw [star_star, star_mul'] at this
          exact this
        exact peel p (star z) (star v) (star_mem_eS hz) hpm hp.one_lt hw' (ne_star Dv)
    · haveI := Fact.mk hp
      have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      have hsq : w.re ^ 2 + 3 * w.im ^ 2 = ((m * n : ℕ) : ℤ) := by rw [← Nw, normE]
      have hdvd : (p : ℤ) ∣ w.re ^ 2 + 3 * w.im ^ 2 := by
        rw [hsq]; obtain ⟨k, hk⟩ := hpm; rw [hk]; push_cast; exact ⟨k * n, by ring⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert3_dvd h3 hp2 hdvd
      set w0 : ZE := ⟨-a, -b⟩ with hw0
      set π : ZE := ⟨-(p : ℤ), 0⟩ with hπdef
      have hwe : w = π * w0 := by
        apply Zsqrtd.ext <;> simp [hπdef, hw0, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hb]
      have Dπ : NE π := by
        unfold NE N3; simp only [hπdef]; omega
      have Nπ : Zsqrtd.norm π = ((p ^ 2 : ℕ) : ℤ) := by
        rw [Zsqrtd.norm_def]; simp only [hπdef]; push_cast; ring
      have hp2m : p ^ 2 ∣ m := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) := by
          rw [← Nw, hwe, Zsqrtd.norm_mul, Nπ]; exact dvd_mul_right _ _
        have h2 : p ^ 2 ∣ m * n := Int.natCast_dvd_natCast.mp h1
        exact (Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpm hmn)).dvd_of_dvd_mul_right h2
      exact peel (p ^ 2) π w0 (mem_eS_of Nπ Dπ) hp2m (by nlinarith [hp.two_le]) hwe
        (ne_div Dπ (hwe ▸ Dw))

theorem c36_mul {m n : ℕ} (hmn : Nat.Coprime m n) : c36 (m * n) = c36 m * c36 n :=
  c36_mul_of_split hmn (eS_split m n hmn)

/-! TARGET 1 -/
def c36A : ArithmeticFunction ℤ := ⟨fun n => c36 n, c36_two_dvd (dvd_zero 2)⟩

theorem c36A_isMultiplicative : c36A.IsMultiplicative := by
  refine ⟨by show c36 1 = 1; exact c36_one, fun {m n} hmn => ?_⟩
  show c36 (m * n) = c36 m * c36 n
  exact c36_mul hmn

/-! TARGET 2 -/
theorem c36_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    c36A (p ^ (k + 2)) = c36A p * c36A (p ^ (k + 1)) -
      (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c36A (p ^ k) := by
  show c36 (p ^ (k + 2)) = c36 p * c36 (p ^ (k + 1)) -
      (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c36 (p ^ k)
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb]
    rcases hb with rfl | rfl
    · rw [c36_two_dvd (dvd_pow_self 2 (by omega)), c36_two_dvd (dvd_refl 2)]; ring
    · rw [c36_three_dvd (dvd_pow_self 3 (by omega)), c36_three_dvd (dvd_refl 3)]; ring
  · rw [if_neg hb]
    push_neg at hb
    have h13 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 this with h | h
        · omega
        · exact hb.2 h.symm
      omega
    rcases h13 with h1 | h3
    · obtain ⟨z, hz⟩ := exists_eS_split hp h1
      exact c36_split_rec hp hz k
    · haveI := Fact.mk hp
      rw [c36_inert_step h3 hb.1, c36_inert p h3]
      ring


/-- WEAK BSD FOR y^2 = x^3 + 1 (Cremona 36a1), NO HYPOTHESES. -/
theorem C36_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E :=
  C36_weakBSD_of_mult_rec c36A (fun n => rfl) c36A_isMultiplicative c36_rec

#print axioms C36_weakBSD


/-- UNIVERSAL AFFINE COUNT, any Weierstrass curve E over any finite field K: at most 2|K| affine solutions of
    y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆ (each x has ≤ 2 values of y: the other root is -y - a₁x - a₃). -/
theorem weierstrass_affine_count_le (K : Type*) [Field K] [Fintype K] [DecidableEq K] (E : WeierstrassCurve K) :
    (Finset.univ.filter fun xy : K × K =>
      xy.2 ^ 2 + E.a₁ * xy.1 * xy.2 + E.a₃ * xy.2 = xy.1 ^ 3 + E.a₂ * xy.1 ^ 2 + E.a₄ * xy.1 + E.a₆).card
      ≤ 2 * Fintype.card K := by
  set S := Finset.univ.filter fun xy : K × K =>
      xy.2 ^ 2 + E.a₁ * xy.1 * xy.2 + E.a₃ * xy.2 = xy.1 ^ 3 + E.a₂ * xy.1 ^ 2 + E.a₄ * xy.1 + E.a₆
  have hfib : ∀ x ∈ S.image Prod.fst, (S.filter fun xy => xy.1 = x).card ≤ 2 := by
    intro x _
    by_cases hne : (S.filter fun xy => xy.1 = x).Nonempty
    · obtain ⟨⟨x0, y0⟩, hm⟩ := hne
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hm
      obtain ⟨hy0, rfl⟩ := hm
      refine le_trans (Finset.card_le_card (t := {(x0, y0), (x0, -y0 - E.a₁ * x0 - E.a₃)}) ?_) Finset.card_le_two
      intro ⟨x1, y1⟩ h1
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at h1
      obtain ⟨hy1, rfl⟩ := h1
      have hfac : (y1 - y0) * (y1 + y0 + E.a₁ * x1 + E.a₃) = 0 := by linear_combination hy1 - hy0
      rcases mul_eq_zero.mp hfac with h | h
      · have : y1 = y0 := by linear_combination h
        simp [this]
      · have : y1 = -y0 - E.a₁ * x1 - E.a₃ := by linear_combination h
        simp [this]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have h := Finset.card_le_mul_card_image (f := Prod.fst) (s := S) 2 hfib
  calc S.card ≤ 2 * (S.image Prod.fst).card := by linarith
    _ ≤ 2 * Fintype.card K := by
      have := Finset.card_le_univ (S.image Prod.fst)
      omega

/-- UNIVERSAL POINT COUNT, any Weierstrass curve E over any finite field K: #E(K) ≤ 2|K| + 1. Hence the trace
    a = |K| + 1 - #E(K) satisfies a ≥ -|K|; with #E(K) ≥ 1 (the point at infinity), |a| ≤ |K| at every good prime of
    every elliptic curve - the family-wide coefficient bound input of the rank-one certificate. -/
theorem weierstrass_card_point_le (K : Type*) [Field K] [Fintype K] [DecidableEq K] (E : WeierstrassCurve K) :
    Nat.card E.toAffine.Point ≤ 2 * Fintype.card K + 1 := by
  classical
  set S := Finset.univ.filter fun xy : K × K =>
      xy.2 ^ 2 + E.a₁ * xy.1 * xy.2 + E.a₃ * xy.2 = xy.1 ^ 3 + E.a₂ * xy.1 ^ 2 + E.a₄ * xy.1 + E.a₆
  let f : E.toAffine.Point → Option S := fun P =>
    match P with
    | .zero => none
    | @WeierstrassCurve.Affine.Point.some _ _ _ x y h => some ⟨(x, y), by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        linear_combination this⟩
  have hf : Function.Injective f := by
    intro P Q hPQ
    cases P with
    | zero => cases Q with
      | zero => rfl
      | some h => simp [f] at hPQ
    | some hP => cases Q with
      | zero => simp [f] at hPQ
      | some hQ =>
        simp only [f, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hPQ
        obtain ⟨rfl, rfl⟩ := hPQ
        rfl
  have h1 := Nat.card_le_card_of_injective f hf
  have h3 : Nat.card (Option S) = S.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  have h2 : S.card ≤ 2 * Fintype.card K := weierstrass_affine_count_le K E
  calc Nat.card E.toAffine.Point ≤ Nat.card (Option S) := h1
    _ = S.card + 1 := h3
    _ ≤ 2 * Fintype.card K + 1 := by omega



/-- E(K) is finite over a finite field. -/
theorem weierstrass_point_finite (K : Type*) [Field K] [Fintype K] [DecidableEq K] (E : WeierstrassCurve K) :
    Finite E.toAffine.Point := by
  classical
  let f : E.toAffine.Point → Option (K × K) := fun P =>
    match P with
    | .zero => none
    | @WeierstrassCurve.Affine.Point.some _ _ _ x y _ => some (x, y)
  have hf : Function.Injective f := by
    intro P Q hPQ
    cases P with
    | zero => cases Q with
      | zero => rfl
      | some h => simp [f] at hPQ
    | some hP => cases Q with
      | zero => simp [f] at hPQ
      | some hQ =>
        simp only [f, Option.some.injEq, Prod.mk.injEq] at hPQ
        obtain ⟨rfl, rfl⟩ := hPQ
        rfl
  exact Finite.of_injective f hf

/-- UNIVERSAL HASSE-FREE BOUND, any elliptic curve E over ℚ at any prime of good reduction: |a_p| ≤ p, where a_p is
    Mathlib's own L-function coefficient. -/
theorem LFunction_abs_le_of_good (E : WeierstrassCurve ℚ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)) :
    |E.LFunction (Rat.HeightOneSpectrum.primesEquiv v : ℕ)| ≤ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) := by
  rw [WeierstrassCurve.LFunction_apply_prime_of_good E v hgood]
  set p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ) with hp
  have hpp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p :=
    card_residueField_adicCompletionIntegers_rat v
  haveI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hpp.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := Fintype.ofFinite _
  classical
  set C := ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
    (v.adicCompletionIntegers ℚ) with hC
  have hub := weierstrass_card_point_le (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) C
  haveI := weierstrass_point_finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) C
  have hlb : 1 ≤ Nat.card C.toAffine.Point := Nat.card_pos_iff.mpr ⟨⟨WeierstrassCurve.Affine.Point.zero⟩, inferInstance⟩
  have hfc : Fintype.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [← Nat.card_eq_fintype_card, hcard]
  rw [hfc] at hub
  rw [abs_le]
  constructor <;> omega

#print axioms LFunction_abs_le_of_good


section BadPrime
open PowerSeries (invOfUnit)

/-- at a place of BAD reduction the local polynomial is 1 - cX (+ 0·X²) with c ∈ {1, -1, 0}. -/
theorem localPolynomial_bad_form (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : ¬ (W.minimal R).HasGoodReduction R) :
    ∃ c : ℤ, |c| ≤ 1 ∧ W.localPolynomial R = (1 : Polynomial ℤ) - Polynomial.C c * Polynomial.X
      + Polynomial.C 0 * Polynomial.X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  simp only [if_neg h]
  split_ifs
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨-1, by norm_num, by simp⟩
  · exact ⟨0, by norm_num, by simp⟩

/-- BAD-PRIME RECURSION + BOUND for every curve at every place of bad reduction: the local Euler factor obeys
    b(q^{k+2}) = b(q)·b(q^{k+1}) - 0·b(q^k) and |b(q)| ≤ 1. -/
theorem localEulerFactor_bad (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : ¬ (W.minimal R).HasGoodReduction R) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    |W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R))| ≤ 1 ∧
    ∀ k : ℕ, W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ (k + 2)) =
      W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R)) *
        W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ (k + 1))
      - 0 * W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ k) := by
  obtain ⟨c, hc, hpoly⟩ := localPolynomial_bad_form R W h
  have hone : W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R)) = c := by
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    have key := ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq
      (invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1) 1
    rw [pow_one] at key
    rw [key, hpoly]
    exact WeierstrassCurve.coeff_one_inv_quad_poly c 0
  refine ⟨by rw [hone]; exact hc, fun k => ?_⟩
  rw [hone]
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq]
  rw [hpoly]
  have key := coeff_inv_quad_rec c 0 k
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  simp only [map_zero, zero_mul, add_zero, sub_zero] at key ⊢
  linarith [key]

end BadPrime

#print axioms localEulerFactor_bad


open ArithmeticFunction

/-- prime-power growth from a Hecke recursion: |b(p^k)| ≤ (2p)^k. -/
theorem hecke_ppow_le (b : ArithmeticFunction ℤ) (p : ℕ) (hp : p.Prime) (e : ℤ) (he0 : 0 ≤ e) (hep : e ≤ p)
    (h1 : b 1 = 1) (hbp : |b p| ≤ p)
    (hrec : ∀ k, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - e * b (p ^ k)) :
    ∀ k, |b (p ^ k)| ≤ (2 * (p : ℤ)) ^ k := by
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [h1]
    | 1 => simp only [pow_one]; nlinarith [abs_nonneg (b p)]
    | k + 2 =>
      rw [hrec k]
      have i1 := ih (k + 1) (by omega)
      have i0 := ih k (by omega)
      have hpos : (0 : ℤ) ≤ (2 * p) ^ k := by positivity
      calc |b p * b (p ^ (k + 1)) - e * b (p ^ k)|
          ≤ |b p| * |b (p ^ (k + 1))| + e * |b (p ^ k)| := by
            refine le_trans (abs_sub _ _) ?_
            rw [abs_mul, abs_mul, abs_of_nonneg he0]
        _ ≤ p * (2 * p) ^ (k + 1) + p * (2 * p) ^ k := by
            gcongr
        _ ≤ (2 * (p : ℤ)) ^ (k + 2) := by
            rw [pow_succ, pow_succ, pow_succ]
            nlinarith [mul_nonneg hpos (by linarith : (0 : ℤ) ≤ p)]

/-- THE COEFFICIENT BOUND the W1 certificate needs, any multiplicative ℤ-sequence with a Hecke recursion at every prime
    (|b p| ≤ p, b(p^{k+2}) = b p · b(p^{k+1}) - e_p · b(p^k), 0 ≤ e_p ≤ p): |b n| ≤ n². Elliptic-curve L-coefficients
    satisfy it (|a_p| ≤ p from 1 ≤ #E(F_p) ≤ 2p+1; e_p = p good, 0 bad). -/
theorem hecke_abs_le_sq (b : ArithmeticFunction ℤ) (hb : b.IsMultiplicative)
    (e : ℕ → ℤ) (he0 : ∀ p, 0 ≤ e p) (hep : ∀ p, e p ≤ p)
    (hbp : ∀ p, p.Prime → |b p| ≤ p)
    (hrec : ∀ p, p.Prime → ∀ k, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - e p * b (p ^ k))
    (n : ℕ) : |b n| ≤ (n : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpp : ∀ p k, p.Prime → |b (p ^ k)| ≤ ((p ^ k : ℕ) : ℤ) ^ 2 := by
    intro p k hp
    have h := hecke_ppow_le b p hp (e p) (he0 p) (hep p) hb.map_one (hbp p hp) (hrec p hp) k
    refine le_trans h ?_
    push_cast
    rw [← pow_mul, mul_comm k 2, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  rw [hb.multiplicative_factorization b hn.ne']
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  rw [Nat.cast_finsuppProd, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  refine le_trans (Finset.abs_prod _ _).le ?_
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => ?_)
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  simpa using hpp p (n.factorization p) hpr



section UnivBound
open IsDedekindDomain

/-- THE UNIVERSAL COEFFICIENT BOUND, every elliptic curve E over ℚ, every n: |E.LFunction n| ≤ n²
    (Mathlib's own L-function coefficients; no Hasse bound - good primes by point counting, bad primes by the local
    polynomial 1 - cX, glued by multiplicativity and the Hecke recursion). -/
theorem LFunction_abs_le_sq (E : WeierstrassCurve ℚ) (n : ℕ) : |E.LFunction n| ≤ (n : ℤ) ^ 2 := by
  classical
  let V : ∀ p : ℕ, p.Prime → HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    fun p hp => (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
  have hpv : ∀ p (hp : p.Prime), (Rat.HeightOneSpectrum.primesEquiv (V p hp) : ℕ) = p := fun p hp => by
    simp only [V]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let good : ∀ p : ℕ, p.Prime → Prop := fun p hp =>
    ((E.baseChange ((V p hp).adicCompletion ℚ)).minimal ((V p hp).adicCompletionIntegers ℚ)).HasGoodReduction
      ((V p hp).adicCompletionIntegers ℚ)
  let e : ℕ → ℤ := fun p => if hp : p.Prime then (if good p hp then (p : ℤ) else 0) else 0
  have hq : ∀ p (hp : p.Prime), 1 < Nat.card (IsLocalRing.ResidueField ((V p hp).adicCompletionIntegers ℚ)) :=
    fun p hp => by rw [card_residueField_adicCompletionIntegers_rat, hpv]; exact hp.one_lt
  have hcardq : ∀ p (hp : p.Prime), Nat.card (IsLocalRing.ResidueField ((V p hp).adicCompletionIntegers ℚ)) = p :=
    fun p hp => by rw [card_residueField_adicCompletionIntegers_rat, hpv]
  refine hecke_abs_le_sq E.LFunction (WeierstrassCurve.LFunction_isMultiplicative E) e
    (fun p => by simp only [e]; split_ifs <;> positivity)
    (fun p => by simp only [e]; split_ifs <;> simp)
    (fun p hp => ?_) (fun p hp k => ?_) n
  · by_cases hg : good p hp
    · have := LFunction_abs_le_of_good E (V p hp) hg
      rwa [hpv] at this
    · obtain ⟨hb1, -⟩ := localEulerFactor_bad _ _ hg (hq p hp)
      have hloc := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) 1
      rw [pow_one, pow_one, hpv] at hloc
      rw [hloc]
      have : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
      linarith
  · by_cases hg : good p hp
    · have h := WeierstrassCurve.LFunction_rec_of_good E (V p hp) hg k
      simp only [hpv] at h
      simp only [e, dif_pos hp, if_pos hg]
      exact h
    · obtain ⟨-, hrec⟩ := localEulerFactor_bad _ _ hg (hq p hp)
      have h1 := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) 1
      have h2 := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) (k + 1)
      have h3 := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) (k + 2)
      have h0 := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) k
      rw [hpv] at h0 h1 h2 h3
      simp only [pow_one] at h1
      simp only [e, dif_pos hp, if_neg hg]
      rw [h3, h2, h0, h1]
      exact hrec k

end UnivBound

#print axioms LFunction_abs_le_sq

section KC
open Complex MeasureTheory Set
/-! /solve (third BSD session) step 1: the FREE half of a rank-one close. For a self-dual weight-2 pair
(g = f, f₀ = g₀ = 0) with root number ε = -1, Λ(1) = 0 from the functional equation alone; the analytic
order at s = 1 is then exactly 1 as soon as Λ'(1) ≠ 0 (THE GAP of a rank-one weak BSD close). -/

theorem WeakFEPair.Λ_eq_mellin_of_zero' (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.Λ s = mellin P.f s := by
  have hΛ : P.Λ s = P.Λ₀ s := by simp [WeakFEPair.Λ, h0, hg]
  rw [hΛ]
  unfold WeakFEPair.Λ₀ mellin
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [hnull] with x hx1 hx0
  congr 1
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

theorem selfdual_symm_Λ (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.symm.Λ s = P.Λ s := by
  rw [WeakFEPair.Λ_eq_mellin_of_zero' P.symm (by simp [hg]) (by simp [h0]),
    WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg]
  show mellin P.g s = mellin P.f s
  rw [hfg]

/-- ROOT NUMBER -1 FORCES A ZERO: Λ(1) = 0 for every self-dual weight-2 pair with ε = -1. -/
theorem selfdual_Λ_one_eq_zero (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) : P.Λ 1 = 0 := by
  have hfe := P.functional_equation 1
  have hk' : ((P.k : ℝ) : ℂ) - 1 = 1 := by rw [hk]; norm_num
  rw [hk', selfdual_symm_Λ P hfg h0 hg, he] at hfe
  have h2 : (2 : ℂ) * P.Λ 1 = 0 := by
    have : P.Λ 1 = -P.Λ 1 := by simpa using hfe
    linear_combination this
  simpa using h2

/-- ORDER EXACTLY ONE once Λ'(1) ≠ 0. -/
theorem order_one_of_deriv {L : ℂ → ℂ} (hL : Differentiable ℂ L) (h0 : L 1 = 0) (h1 : deriv L 1 ≠ 0) :
    meromorphicOrderAt L 1 = 1 := by
  have ha : AnalyticAt ℂ L 1 := hL.analyticAt 1
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 h1]
  rfl

/-- THE RANK-ONE ANALYTIC CLOSE for any self-dual ε = -1 weight-2 pair: order 1 given Λ'(1) ≠ 0. -/
theorem selfdual_order_one (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (hd : deriv P.Λ 1 ≠ 0) : meromorphicOrderAt P.Λ 1 = 1 := by
  have hdiff : Differentiable ℂ P.Λ := fun s =>
    P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact order_one_of_deriv hdiff (selfdual_Λ_one_eq_zero P hfg h0 hg hk he) hd
/-- the kernel is negative on (0,1): f(x) = -(1/x)²·f(1/x). -/
theorem selfdual_kernel_neg (P : WeakFEPair ℂ) (hfg : P.g = P.f) (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : F x < 0 := by
  have hy : 1 < 1 / x := by rw [lt_div_iff₀ hx0]; linarith
  have h := P.h_feq (1 / x) (by simp [hx0])
  rw [one_div_one_div, hfg, he, hk, hF, hF, smul_eq_mul] at h
  have hr : F x = -((1 / x) ^ (2 : ℝ)) * F (1 / x) := by
    have h' : ((F x : ℝ) : ℂ) = ((-((1 / x) ^ (2 : ℝ)) * F (1 / x) : ℝ) : ℂ) := by
      rw [h]; push_cast; ring
    exact_mod_cast h'
  have hp : 0 < (1 / x) ^ (2 : ℝ) := by positivity
  rw [hr]
  nlinarith [hpos _ hy, mul_pos hp (hpos _ hy)]

theorem selfdual_log_mul_pos (P : WeakFEPair ℂ) (hfg : P.g = P.f) (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x)
    {x : ℝ} (hx0 : 0 < x) : 0 ≤ Real.log x * F x := by
  rcases lt_trichotomy x 1 with h | h | h
  · have := selfdual_kernel_neg P hfg hk he F hF hpos hx0 h
    exact (mul_pos_of_neg_of_neg (Real.log_neg hx0 h) this).le
  · simp [h]
  · exact (mul_pos (Real.log_pos h) (hpos x h)).le

/-- THE GAP, CLOSED IN GENERAL: Λ'(1) ≠ 0 for every self-dual ε = -1 weight-2 pair whose real kernel is
positive on (1,∞). -/
theorem selfdual_deriv_ne_zero (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x) :
    deriv P.Λ 1 ≠ 0 := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  have hΛ : P.Λ = mellin P.f := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int (hP.hf_top (-2))
    (by norm_num) (by simpa using hP.hf_zero 0) (by norm_num)
  rw [hΛ, hd.2.deriv]
  have hconv := hd.1
  unfold MellinConvergent at hconv
  have hfun : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.log t • P.f t)) =
      ((Real.log t * F t : ℝ) : ℂ) := by
    intro t _; rw [hF]; simp [Complex.real_smul]
  have hm : mellin (fun t => Real.log t • P.f t) 1 = ∫ t in Ioi (0 : ℝ), ((Real.log t * F t : ℝ) : ℂ) := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hfun
  have hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0) := by
    have : IntegrableOn (fun t => ((Real.log t * F t : ℝ) : ℂ)) (Ioi 0) :=
      hconv.congr_fun hfun measurableSet_Ioi
    exact this.re
  have hpos' : 0 < ∫ t in Ioi (0 : ℝ), Real.log t * F t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun x hx => selfdual_log_mul_pos P hfg hk he F hF hpos hx)) hint).mpr ?_
    have hsub : Ioi (1 : ℝ) ⊆ Function.support (fun t => Real.log t * F t) ∩ Ioi 0 := by
      intro x hx
      exact ⟨(mul_pos (Real.log_pos hx) (hpos x hx)).ne', mem_Ioi.mpr (lt_trans one_pos hx)⟩
    have := measure_mono (μ := volume) hsub
    rw [Real.volume_Ioi] at this
    exact lt_of_lt_of_le ENNReal.zero_lt_top this
  rw [hm, integral_complex_ofReal]
  exact_mod_cast hpos'.ne'

/-- THE RANK-ONE ANALYTIC CLOSE, FAMILY-WIDE: every self-dual weight-2 pair with root number -1 whose real
    kernel is positive on (1,∞) has analytic order exactly 1 at s = 1. -/
theorem selfdual_rank_one_analytic_close (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x) :
    meromorphicOrderAt P.Λ 1 = 1 :=
  selfdual_order_one P hfg h0 hg hk he (selfdual_deriv_ne_zero P hfg h0 hg hk he F hF hpos)


/-- W1 WITHOUT POSITIVITY, any self-dual weight-2 pair: Λ'(1) ≠ 0 as soon as the real log-moment
    ∫_{(0,∞)} log t · F t is nonzero - so a certified T_n ≠ 0 (not kernel positivity) closes rank one analytically. -/
theorem selfdual_deriv_ne_zero_of_logint (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hT : ∫ t in Ioi (0 : ℝ), Real.log t * F t ≠ 0) :
    deriv P.Λ 1 ≠ 0 := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  have hΛ : P.Λ = mellin P.f := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int (hP.hf_top (-2))
    (by norm_num) (by simpa using hP.hf_zero 0) (by norm_num)
  rw [hΛ, hd.2.deriv]
  have hfun : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.log t • P.f t)) =
      ((Real.log t * F t : ℝ) : ℂ) := by
    intro t _; rw [hF]; simp [Complex.real_smul]
  have hm : mellin (fun t => Real.log t • P.f t) 1 = ∫ t in Ioi (0 : ℝ), ((Real.log t * F t : ℝ) : ℂ) := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hfun
  rw [hm, integral_complex_ofReal]
  exact_mod_cast hT

/-- RANK-ONE ANALYTIC CLOSE FROM A CERTIFIED LOG-MOMENT: ε = -1 self-dual pair, ∫ log t · F t ≠ 0 ⇒ order exactly 1. -/
theorem selfdual_order_one_of_logint (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hT : ∫ t in Ioi (0 : ℝ), Real.log t * F t ≠ 0) :
    meromorphicOrderAt P.Λ 1 = 1 :=
  selfdual_order_one P hfg h0 hg hk he (selfdual_deriv_ne_zero_of_logint P h0 hg F hF hT)




/-- W1 HALVING, any ε = -1 weight-2 kernel F (F(1/x) = -x² F(x)): the full log-moment is twice the moment over
    (1,∞): ∫_{(0,∞)} log t F t = 2 ∫_{(1,∞)} log t F t. Turns T_n (an integral over (1,∞)) into the hT of
    selfdual_order_one_of_logint. -/
theorem logmoment_half (F : ℝ → ℝ) (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.log t * F t = 2 * ∫ t in Ioi (1 : ℝ), Real.log t * F t := by
  set h : ℝ → ℝ := fun t => Real.log t * F t with hh
  have key : ∀ x ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Set.Ioc (0 : ℝ) 1).indicator h (x ^ (-1 : ℝ))
      = (Set.Ici (1 : ℝ)).indicator h x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hinv : x ^ (-1 : ℝ) = x⁻¹ := Real.rpow_neg_one x
    have hm2 : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show ((-1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    rw [hinv, hm2, smul_eq_mul]
    by_cases h1 : 1 ≤ x
    · have hmem : x⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ h1⟩
      rw [indicator_of_mem hmem, indicator_of_mem (show x ∈ Set.Ici (1 : ℝ) from h1)]
      simp only [hh]
      have hF := hFE x hx0
      rw [one_div] at hF
      rw [hF, Real.log_inv]
      field_simp
      ring
    · have hnot : x⁻¹ ∉ Set.Ioc (0 : ℝ) 1 := by
        intro hm
        have := hm.2
        rw [inv_le_one₀ hx0] at this
        exact h1 this
      rw [indicator_of_notMem hnot, indicator_of_notMem (show x ∉ Set.Ici (1 : ℝ) from h1)]
      simp
  have hcv := integral_comp_rpow_Ioi ((Set.Ioc (0 : ℝ) 1).indicator h) (p := -1) (by norm_num)
  rw [setIntegral_congr_fun measurableSet_Ioi key] at hcv
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_indicator measurableSet_Ioc] at hcv
  have e1 : Ioi (0 : ℝ) ∩ Set.Ici 1 = Set.Ici 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le one_pos h, h⟩
  have e2 : Ioi (0 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1, h⟩
  rw [e1, e2, integral_Ici_eq_integral_Ioi] at hcv
  have hsplit : ∫ t in Ioi (0 : ℝ), h t = (∫ t in Set.Ioc (0 : ℝ) 1, h t) + ∫ t in Ioi (1 : ℝ), h t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
  show ∫ t in Ioi (0 : ℝ), h t = 2 * ∫ t in Ioi (1 : ℝ), h t
  rw [hsplit, ← hcv]
  ring



/-- The one-term weight is integrable and small, any rate b > 0: t ↦ log t · e^{-b t} is integrable on (1,∞) and its
    absolute integral is at most 1/b² (log t ≤ t and ∫_0^∞ t e^{-bt} = 1/b²). -/
theorem logexp_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num) (by norm_num) hb
    simpa using this
  have hg1 : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 1) :=
    hg.mono_set (Ioi_subset_Ioi zero_le_one)
  refine hg1.mono' ?_ ?_
  · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 < t := ht
    have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl0, abs_of_pos (Real.exp_pos _), Real.rpow_one,
      show -(b * t) = -b * t by ring]
    exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le

/-- SWAP for the W1 log-moment, any coefficients and any per-term functions: if each term is integrable on (1,∞)
    and the absolute integrals are summable, ∫_(1,∞) Σ' f_k = Σ' ∫_(1,∞) f_k. -/
theorem logmoment_swap (f : ℕ → ℝ → ℝ) (hi : ∀ k, IntegrableOn (f k) (Ioi 1))
    (hs : Summable fun k => ∫ t in Ioi (1 : ℝ), ‖f k t‖) :
    ∫ t in Ioi (1 : ℝ), ∑' k, f k t = ∑' k, ∫ t in Ioi (1 : ℝ), f k t :=
  (integral_tsum_of_summable_integral_norm hi hs).symm



/-- W1 WEIGHT ENVELOPE, any rate b > 0: ∫_(1,∞) log t · e^{-bt} ≤ 4 e^{-b} / b². (log t ≤ t - 1 ≤ (2/b) e^{(b/2)(t-1)},
    then one exponential integral.) With b = c(k+1) and |a_k| ≤ k+1 the W1 tail is geometric. -/
theorem logexp_weight_le (b : ℝ) (hb : 0 < b) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ 4 * Real.exp (-b) / b ^ 2 := by
  set g : ℝ → ℝ := fun t => (2 / b) * Real.exp (-(b / 2)) * Real.exp ((-(b / 2)) * t) with hg
  have hdom : ∀ t ∈ Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ g t := by
    intro t ht
    have ht1 : 1 < t := ht
    have hl : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hy : (b / 2) * (t - 1) ≤ Real.exp ((b / 2) * (t - 1)) := by
      have := Real.add_one_le_exp ((b / 2) * (t - 1)); linarith
    have hl2 : Real.log t ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) := by
      have h2b : 0 < 2 / b := by positivity
      calc Real.log t ≤ t - 1 := hl
        _ = (2 / b) * ((b / 2) * (t - 1)) := by field_simp
        _ ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) := mul_le_mul_of_nonneg_left hy h2b.le
    calc Real.log t * Real.exp (-(b * t))
        ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) * Real.exp (-(b * t)) :=
          mul_le_mul_of_nonneg_right hl2 (Real.exp_pos _).le
      _ = g t := by
          simp only [hg]
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hgI : IntegrableOn g (Ioi 1) := by
    have h := integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 1
    exact h.const_mul _
  have hfI : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
    refine hgI.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _)]
      exact hdom t ht
  refine le_trans (setIntegral_mono_on hfI hgI measurableSet_Ioi hdom) (le_of_eq ?_)
  simp only [hg]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(b / 2) < 0) 1]
  have : Real.exp (-(b / 2)) * Real.exp (-(b / 2) * 1) = Real.exp (-b) := by
    rw [← Real.exp_add]; ring_nf
  field_simp
  have e2 : Real.exp (-(b / 2)) ^ 2 = Real.exp (-b) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [e2]; norm_num


/-- W1 CERTIFICATE SHAPE (rank-1 L'(1) ≠ 0), any coefficients a and any nonnegative weights w: if the weighted head
    Σ_{n<K} a n · w n is at least lo, and the weighted tail beyond K is bounded by |a n| ≤ n+1 against a geometric
    envelope w n ≤ C r^(n+1) with closed form C (r^(K+1)(K+1)/(1-r) + r^(K+2)/(1-r)^2) < lo, then Σ' a n · w n > 0.
    This is exactly certify_T.py's shape: head computed, tail <= e^{-c(K+1)}/(c^2 (K+1)(1-e^{-c})). -/
theorem tsum_pos_of_head_and_tail (a w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => a n * w n)) (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ n ∈ Finset.range K, a n * w n)
    (htail : ∀ M, ∑ n ∈ Finset.range M, |a (n + K)| * w (n + K) ≤ T)
    (hlt : T < lo) :
    0 < ∑' n, a n * w n := by
  rw [← hs.sum_add_tsum_nat_add K]
  have hs' : Summable (fun n => a (n + K) * w (n + K)) := (summable_nat_add_iff K).2 hs
  have habs : Summable (fun n => |a (n + K)| * w (n + K)) := by
    refine Summable.of_norm ?_
    have : (fun n => ‖|a (n + K)| * w (n + K)‖) = fun n => ‖a (n + K) * w (n + K)‖ := by
      funext n; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
    rw [this]
    -- summability of the absolute tail follows from the partial-sum bound
    refine summable_of_sum_range_le (fun n => norm_nonneg _) (c := T) (fun M => ?_)
    refine le_trans (le_of_eq ?_) (htail M)
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _)]
  have hle : ∑' n, -(a (n + K) * w (n + K)) ≤ ∑' n, |a (n + K)| * w (n + K) := by
    refine hs'.neg.tsum_le_tsum (fun n => ?_) habs
    have := neg_abs_le (a (n + K))
    have h := mul_le_mul_of_nonneg_right (neg_le.mp (le_trans (neg_le_abs (a (n + K))) le_rfl)) (hw (n + K))
    nlinarith [abs_nonneg (a (n + K)), hw (n + K), neg_abs_le (a (n + K)), le_abs_self (a (n + K)),
      neg_le_abs (a (n + K))]
  have hT : ∑' n, |a (n + K)| * w (n + K) ≤ T := habs.tsum_le_of_sum_range_le htail
  rw [tsum_neg] at hle
  linarith



/-- envelope: |a k| w_k ≤ (4/c²) e^{-c}^(k+1) when |a k| ≤ (k+1)^2, w_k = ∫_(1,∞) log t e^{-c(k+1)t}. -/
theorem w1_env (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2) (k : ℕ) :
    |a k| * (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
      ≤ (4 / c ^ 2) * Real.exp (-c) ^ (k + 1) := by
  have hb : 0 < c * ((k : ℝ) + 1) := by positivity
  have hw := logexp_weight_le (c * (k + 1)) hb
  have hw0 : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hpow : Real.exp (-c) ^ (k + 1) = Real.exp (-(c * (k + 1))) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hpow]
  have hk1 : (1 : ℝ) ≤ k + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  calc |a k| * (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
      ≤ ((k : ℝ) + 1) ^ 2 * (4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 2) :=
        mul_le_mul (ha k) hw hw0 (by positivity)
    _ = (4 / c ^ 2) * Real.exp (-(c * (k + 1))) := by field_simp

/-- THE RANK-ONE ANALYTIC CLOSE FROM THE T_n CERTIFICATE, any self-dual ε = -1 weight-2 pair whose real kernel is a
    q-series Σ a_k e^{-c(k+1)t} on (1,∞) with |a_k| ≤ k+1: a head lower bound lo on Σ_{k<K} a_k w_k and a tail bound
    T < lo (w_k = ∫_(1,∞) log t e^{-c(k+1)t}) give analytic order EXACTLY 1 at s = 1. This is certify_T.py, in the kernel. -/
theorem rank_one_of_T_cert (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0))
    (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)))
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K,
      a k * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ M, ∑ n ∈ Finset.range M,
      |a (n + K)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hgeo : Summable (fun k : ℕ => (4 / c ^ 2) * Real.exp (-c) ^ (k + 1)) := by
    have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have := (summable_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left (4 / c ^ 2 * Real.exp (-c))
    refine this.congr fun k => ?_
    ring
  have habs : Summable (fun k => |a k| * w k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (hw0 k)) (fun k => w1_env a c hc ha k) hgeo
  have hs : Summable (fun k => a k * w k) := by
    refine Summable.of_norm ?_
    refine habs.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 k)]
  -- the per-term functions and the swap
  set f : ℕ → ℝ → ℝ := fun k t => a k * (Real.log t * Real.exp (-(c * (k + 1) * t))) with hfdef
  have hi : ∀ k, IntegrableOn (f k) (Ioi 1) := fun k =>
    (logexp_integrable (c * (k + 1)) (by positivity)).const_mul (a k)
  have hnorm : ∀ k, ∫ t in Ioi (1 : ℝ), ‖f k t‖ = |a k| * w k := by
    intro k
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hfdef, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (Real.log_nonneg (le_of_lt ht)), abs_of_pos (Real.exp_pos _)]
  have hsn : Summable fun k => ∫ t in Ioi (1 : ℝ), ‖f k t‖ := by
    simp_rw [hnorm]; exact habs
  have hswap := logmoment_swap f hi hsn
  have hint1 : ∫ t in Ioi (1 : ℝ), Real.log t * F t = ∑' k, a k * w k := by
    have e1 : ∫ t in Ioi (1 : ℝ), Real.log t * F t = ∫ t in Ioi (1 : ℝ), ∑' k, f k t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [hfdef]
      rw [hser t ht, ← tsum_mul_left]
      congr 1; funext k; ring
    rw [e1, hswap]
    congr 1; funext k
    simp only [hfdef]
    rw [integral_const_mul]
  have hpos : 0 < ∫ t in Ioi (1 : ℝ), Real.log t * F t := by
    rw [hint1]
    exact tsum_pos_of_head_and_tail a w hw0 hs K lo T hhead (fun M => by
      refine le_trans (le_of_eq ?_) (htail M)
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hwdef]) hlt
  refine selfdual_order_one_of_logint P hfg h0 hg hk he F hF ?_
  rw [logmoment_half F hFE hint]
  positivity



/-- W1 HEAD LOWER BOUND, any rate b > 0 and any cut X ≥ 1: ∫_(1,∞) log t e^{-bt} ≥ log X · e^{-bX} / b
    (drop (1,X], use log t ≥ log X beyond X). For E_5 (b = c = 2π/√800, X = 4) this gives w_0 ≥ 2.566. -/
theorem logexp_weight_ge (b X : ℝ) (hb : 0 < b) (hX : 1 ≤ X) :
    Real.log X * Real.exp (-(b * X)) / b ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) := by
  have hdomI : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 1) := by
    have := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num) (by norm_num)
      hb).mono_set (Ioi_subset_Ioi zero_le_one)
    simpa [Real.rpow_one] using this
  have hfI : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
    refine hdomI.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 < t := ht
      have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _),
        Real.rpow_one, show -(b * t) = -b * t by ring]
      exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le
  -- ∫_(1,∞) ≥ ∫_(X,∞) ≥ ∫_(X,∞) log X e^{-bt} = log X e^{-bX}/b
  have hnn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ Real.log t * Real.exp (-(b * t)) := fun t ht =>
    mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hsub : ∫ t in Ioi X, Real.log t * Real.exp (-(b * t)) ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) :=
    setIntegral_mono_set hfI (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Filter.Eventually.of_forall (Ioi_subset_Ioi hX))
  refine le_trans ?_ hsub
  have hexpI : IntegrableOn (fun t => Real.log X * Real.exp (-b * t)) (Ioi X) :=
    (integrableOn_exp_mul_Ioi (a := -b) (by linarith) X).const_mul _
  have hfX : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi X) := hfI.mono_set (Ioi_subset_Ioi hX)
  have hmono := setIntegral_mono_on hexpI hfX measurableSet_Ioi (fun t ht => by
    have htX : X < t := ht
    rw [show -(b * t) = -b * t by ring]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) htX.le) (Real.exp_pos _).le)
  refine le_trans (le_of_eq ?_) hmono
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -b < 0) X]
  rw [show -(b * X) = -b * X by ring]
  field_simp



theorem expneg_le_quad (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Real.quadratic_le_exp_of_nonneg hx)

/-- envelope at a rational floor: for b ≥ b0 > 0, 4 e^{-b}/b² ≤ 4 / (b0² (1 + b0 + b0²/2)). -/
theorem env_num (b b0 : ℝ) (hb0 : 0 < b0) (h : b0 ≤ b) :
    4 * Real.exp (-b) / b ^ 2 ≤ 4 / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2)) := by
  have hb : 0 < b := lt_of_lt_of_le hb0 h
  have he : Real.exp (-b) ≤ 1 / (1 + b0 + b0 ^ 2 / 2) := by
    refine le_trans (expneg_le_quad b hb.le) ?_
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : 0 < 1 + b0 + b0 ^ 2 / 2 := by positivity
  have he' : Real.exp (-b) * (1 + b0 + b0 ^ 2 / 2) ≤ 1 := by
    rw [le_div_iff₀ hq] at he; linarith
  have hsq : b0 ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith [Real.exp_pos (-b), sq_nonneg b0]

/-- THE T_5 NUMERIC CERTIFICATE + RANK-ONE CLOSE, any self-dual ε = -1 weight-2 pair whose kernel is
    Σ a_k e^{-c(k+1)t} with c ∈ [0.2221, 0.2222] (E_5: c = 2π/√800 = 0.22214...) and coefficient sign pattern of E_5
    below index 30 (a_0 = 1; only a_8 ≥ -3, a_12 ≥ -6, a_16 ≥ -2 may be negative): analytic order EXACTLY 1. -/
theorem rank_one_of_E5_pattern (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0))
    (a : ℕ → ℝ) (c : ℝ) (hc1 : 2221 / 10000 ≤ c) (hc2 : c ≤ 2222 / 10000) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)))
    (ha0 : a 0 = 1) (ha8 : -3 ≤ a 8) (ha12 : -6 ≤ a 12) (ha16 : -2 ≤ a 16) (ha28 : -10 ≤ a 28)
    (hsign : ∀ k, k < 30 → k ≠ 0 → k ≠ 8 → k ≠ 12 → k ≠ 16 → k ≠ 28 → 0 ≤ a k) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  -- weight bounds
  have hwle : ∀ k : ℕ, w k ≤ 4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 2 := fun k =>
    logexp_weight_le (c * (k + 1)) (by positivity)
  have W0 : 17 / 10 ≤ w 0 := by
    have h := logexp_weight_ge (c * ((0 : ℕ) + 1)) 2 (by positivity) (by norm_num)
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    have hl : (6931 / 10000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hE : 1 - 2 * c ≤ Real.exp (-(c * 2)) := by
      have := Real.add_one_le_exp (-(c * 2)); linarith
    have hpos : (0 : ℝ) < 1 - 2 * c := by linarith
    have key : 17 / 10 ≤ Real.log 2 * Real.exp (-(c * 2)) / c := by
      rw [le_div_iff₀ hc]
      nlinarith [mul_le_mul hl.le hE hpos.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    simpa [w] using le_trans key h
  have W8 : w 8 ≤ 21 / 100 := by
    refine le_trans (hwle 8) (le_trans (env_num _ (9 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W12 : w 12 ≤ 6 / 100 := by
    refine le_trans (hwle 12) (le_trans (env_num _ (13 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W16 : w 16 ≤ 24 / 1000 := by
    refine le_trans (hwle 16) (le_trans (env_num _ (17 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W28 : w 28 ≤ 35 / 10000 := by
    refine le_trans (hwle 28) (le_trans (env_num _ (29 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  -- head
  set L : ℕ → ℝ := fun k => if k = 0 then w 0 else if k = 8 then -3 * w 8 else if k = 12 then -6 * w 12
    else if k = 16 then -2 * w 16 else if k = 28 then -10 * w 28 else 0 with hL
  have hterm : ∀ k ∈ Finset.range 30, L k ≤ a k * w k := by
    intro k hk
    have hk30 : k < 30 := Finset.mem_range.mp hk
    simp only [hL]
    by_cases e0 : k = 0
    · subst e0; simp [ha0]
    by_cases e8 : k = 8
    · subst e8; simp; nlinarith [hw0 8]
    by_cases e12 : k = 12
    · subst e12; simp; nlinarith [hw0 12]
    by_cases e16 : k = 16
    · subst e16; simp; nlinarith [hw0 16]
    by_cases e28 : k = 28
    · subst e28; simp; nlinarith [hw0 28]
    simp only [e0, e8, e12, e16, e28, if_false]
    exact mul_nonneg (hsign k hk30 e0 e8 e12 e16 e28) (hw0 k)
  have hLsum : ∑ k ∈ Finset.range 30, L k = w 0 - 3 * w 8 - 6 * w 12 - 2 * w 16 - 10 * w 28 := by
    simp [hL, Finset.sum_range_succ]; ring
  have hhead : (31 / 50 : ℝ) ≤ ∑ k ∈ Finset.range 30,
      a k * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
    have := Finset.sum_le_sum hterm
    rw [hLsum] at this
    show (31 / 50 : ℝ) ≤ ∑ k ∈ Finset.range 30, a k * w k
    linarith
  -- tail
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrq : r ≤ 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) := by
    refine le_trans (expneg_le_quad c hc.le) ?_
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hr1 : r < 1 := lt_of_le_of_lt hrq (by norm_num)
  have hC : 4 / c ^ 2 ≤ 4 / (2221 / 10000) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  have htail : ∀ M, ∑ n ∈ Finset.range M,
      |a (n + 30)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 30 : ℕ) + 1) * t)) ≤ 9 / 20 := by
    intro M
    have hgeo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    calc ∑ n ∈ Finset.range M, |a (n + 30)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 30 : ℕ) + 1) * t))
        ≤ ∑ n ∈ Finset.range M, (4 / c ^ 2) * r ^ 31 * r ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          have := w1_env a c hc ha (n + 30)
          refine le_trans this (le_of_eq ?_)
          rw [hr, mul_assoc, ← pow_add]; ring_nf
      _ = (4 / c ^ 2) * r ^ 31 * ∑ n ∈ Finset.range M, r ^ n := by rw [Finset.mul_sum]
      _ ≤ (4 / c ^ 2) * r ^ 31 * (1 - r)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact hgeo.sum_le_tsum _ (fun n _ => pow_nonneg hr0 n)
      _ ≤ (4 / (2221 / 10000) ^ 2) * (1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2)) ^ 31 *
            (1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2))⁻¹ := by
          have h1 : (1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) : ℝ) ≤ 1 - r := by linarith
          have hpos : (0 : ℝ) < 1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) := by norm_num
          gcongr
      _ ≤ 9 / 20 := by norm_num
  exact rank_one_of_T_cert P hfg h0 hg hk he F hF hFE hint a c hc ha hser 30 (31 / 50) (9 / 20) hhead htail
    (by norm_num)



/-- THE RANK-ONE CLOSE FOR ANY CURVE, any W over ℚ: a self-dual ε = -1 weight-2 pair whose completed function times an
    entire G (G 1 ≠ 0) is W's L-series past Re s = 3/2, with real kernel F obeying the FE, log-moment integrability
    and the q-series of W's own coefficients a k = W.LFunction (k+1) (|a k| ≤ (k+1)²), plus ONE numeric head/tail
    certificate and rank 1 ⇒ WeakBSD W. Per curve: the pair, the certificate numbers, the rank. -/
theorem weakBSD_of_T_cert (W : WeierstrassCurve ℚ) (P : WeakFEPair ℂ) (G : ℂ → ℂ)
    (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = W.toAffine.LSeries s)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : MeasureTheory.IntegrableOn (fun t => Real.log t * F t) (Set.Ioi 0))
    (c : ℝ) (hc : 0 < c)
    (ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) * Real.exp (-(c * (k + 1) * t)))
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ M, ∑ n ∈ Finset.range M, |((W.LFunction (n + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hord : meromorphicOrderAt P.Λ 1 = 1 :=
    rank_one_of_T_cert P hfg h0 hg hk he F hF hFE hint (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) c hc ha hser
      K lo T hhead htail hlt
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  refine ⟨fun s => P.Λ s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hGo : meromorphicOrderAt G 1 = 0 := by
    rw [(hG.analyticAt 1).meromorphicOrderAt_eq, (hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1]
    all_goals rfl
  have hmul : meromorphicOrderAt (fun s => P.Λ s * G s) 1 = meromorphicOrderAt P.Λ 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hGo, hrank]
  all_goals rfl


section KBridge
open Filter Asymptotics MeasureTheory Set Real
/-! e5p_bridge: a general self-dual eps = -1 weight-2 WeakFEPair from any real kernel with the
    functional equation F(1/x) = -x^2 F(x) and exponential decay, plus the log-moment integrability. -/

theorem kernel_top_bigO (F : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) (r : ℝ) :
    (fun x : ℝ => ((F x : ℂ) - 0)) =O[atTop] (fun x : ℝ => x ^ r) := by
  have h1 : (fun x : ℝ => ((F x : ℂ) - 0)) =O[atTop] (fun x => F x) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp [Complex.norm_real]
  exact h1.trans (hdec.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO)

noncomputable def selfDualPair (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) : WeakFEPair ℂ where
  f x := (F x : ℂ)
  g x := (F x : ℂ)
  k := 2
  ε := -1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := by norm_num
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    rw [hFE x hx', smul_eq_mul, show (x ^ (2 : ℝ)) = x ^ (2 : ℕ) by norm_cast]
    push_cast; ring
  hf_top r := kernel_top_bigO F hc hdec r
  hg_top r := kernel_top_bigO F hc hdec r

theorem selfDualPair_f (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    (selfDualPair F hcont hFE hc hdec).g = (selfDualPair F hcont hFE hc hdec).f ∧
    (selfDualPair F hcont hFE hc hdec).f₀ = 0 ∧ (selfDualPair F hcont hFE hc hdec).g₀ = 0 ∧
    (selfDualPair F hcont hFE hc hdec).k = 2 ∧ (selfDualPair F hcont hFE hc hdec).ε = -1 ∧
    ∀ x, (selfDualPair F hcont hFE hc hdec).f x = (F x : ℂ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem logF_integrableOn_Ioi_one (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0)) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    IntegrableOn (fun t => Real.log t * F t) (Ioi 1) := by
  have hco : ContinuousOn (fun t => Real.log t * F t) (Set.Ici 1) := by
    refine ContinuousOn.mul ?_ (hcont.mono fun x (hx : 1 ≤ x) => show 0 < x by linarith)
    exact Real.continuousOn_log.mono fun x (hx : 1 ≤ x) => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
  refine integrable_of_isBigO_exp_neg (b := c / 2) (by linarith) hco ?_
  have hl : (fun t => Real.log t) =O[atTop] (fun t => Real.exp (c / 2 * t)) :=
    isLittleO_log_id_atTop.isBigO.trans
      (((isLittleO_pow_exp_pos_mul_atTop 1 (by linarith : 0 < c / 2)).isBigO).congr_left fun t => pow_one t)
  refine (hl.mul hdec).congr_right fun t => ?_
  rw [← Real.exp_add]; ring_nf

theorem logF_integrableOn (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    IntegrableOn (fun t => Real.log t * F t) (Ioi 0) := by
  set g : ℝ → ℝ := fun t => Real.log t * F t with hg
  have hi1 := logF_integrableOn_Ioi_one F hcont hc hdec
  set h : ℝ → ℝ := (Ioi (1 : ℝ)).indicator g with hh
  have hhI : IntegrableOn h (Ioi 0) := by
    have : Integrable h := (integrable_indicator_iff measurableSet_Ioi).2 hi1
    exact this.integrableOn
  have ht := (integrableOn_Ioi_comp_rpow_iff' h (p := -1) (by norm_num)).2 hhI
  have hlow : IntegrableOn g (Set.Ioc 0 1) := by
    have ht' : IntegrableOn (fun x : ℝ => x ^ ((-1 : ℝ) - 1) • h (x ^ (-1 : ℝ))) (Set.Ioc 0 1) :=
      ht.mono_set Ioc_subset_Ioi_self
    refine ht'.congr_fun (fun x hx => ?_) measurableSet_Ioc
    obtain ⟨hx0, hx1⟩ := hx
    have hinv : x ^ (-1 : ℝ) = 1 / x := by rw [Real.rpow_neg_one, one_div]
    have hp : x ^ ((-1 : ℝ) - 1) = 1 / x ^ 2 := by
      rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast, one_div]
    simp only [smul_eq_mul, hinv, hp, hh, hg]
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · simp
    · have hm : (1 / x) ∈ Ioi (1 : ℝ) := by
        show 1 < 1 / x; rw [lt_div_iff₀ hx0]; linarith
      rw [Set.indicator_of_mem hm, hFE x hx0, one_div x, Real.log_inv]
      have : x ^ 2 ≠ 0 := by positivity
      field_simp
  have := hlow.union hi1
  rwa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at this

/-- THE E_5 PAIR WIRING, any kernel in race normalization: a real kernel Fr with the root-number -1 law
    Fr(1/x) = -(M x²) Fr(M x) (from G(x) = -M F(M x) and the cmFEPair FE), continuous, exponentially decaying, with
    q-series Fr(x) = κ Σ a_k e^{-(c/√M)(k+1) x} and Mellin match mellin Fr · Gr = L on Re s > 3/2, yields every
    PAIR hypothesis of E5_weakBSD_of_pair (for the normalized kernel F t = κ⁻¹ Fr(√M t)). -/
theorem pair_of_scaled_kernel (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0) (hc : 0 < c)
    (a : ℕ → ℝ) (Lfun Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, a k * Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = Lfun s) :
    ∃ (P : WeakFEPair ℂ) (G : ℂ → ℂ) (F : ℝ → ℝ),
      P.g = P.f ∧ P.f₀ = 0 ∧ P.g₀ = 0 ∧ P.k = 2 ∧ P.ε = -1 ∧
      Differentiable ℂ G ∧ G 1 ≠ 0 ∧ (∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = Lfun s) ∧
      (∀ x, P.f x = (F x : ℂ)) ∧ (∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) ∧
      IntegrableOn (fun t => Real.log t * F t) (Ioi 0) ∧
      (∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t))) := by
  set u := Real.sqrt M with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr hM
  have huu : u * u = M := Real.mul_self_sqrt hM.le
  set F : ℝ → ℝ := fun t => κ⁻¹ * Fr (u * t) with hFdef
  -- continuity
  have hmap : Set.MapsTo (fun t : ℝ => u * t) (Ioi 0) (Ioi 0) := fun t ht => by
    have : (0 : ℝ) < t := ht
    show 0 < u * t; positivity
  have hcF : ContinuousOn F (Ioi 0) :=
    continuousOn_const.mul (hcont.comp (continuous_const.mul continuous_id).continuousOn hmap)
  -- unit FE
  have hFEF : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x := by
    intro x hx
    have hy : 0 < x / u := by positivity
    have h := hFE (x / u) hy
    have e1 : 1 / (x / u) = u * (1 / x) := by field_simp
    have e2 : M * (x / u) = u * x := by rw [← huu]; field_simp
    have e3 : M * (x / u) ^ 2 = x ^ 2 := by rw [← huu]; field_simp
    rw [e1, e2, e3] at h
    simp only [hFdef]
    rw [h]; ring
  -- decay
  have hdecF : (fun x => F x) =O[atTop] (fun x => Real.exp (-(d * u) * x)) := by
    have ht : Tendsto (fun x : ℝ => u * x) atTop atTop := tendsto_id.const_mul_atTop hu0
    have h1 := (hdec.comp_tendsto ht).const_mul_left κ⁻¹
    refine h1.congr_left (fun x => rfl) |>.congr_right (fun x => ?_)
    simp only [Function.comp]; ring_nf
  have hdu : 0 < d * u := by positivity
  -- q-series
  have hserF : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)) := by
    intro t ht
    simp only [hFdef]
    rw [hser (u * t) (by positivity), ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    congr 1; funext k; congr 2
    field_simp
  -- the pair
  refine ⟨selfDualPair F hcF hFEF hdu hdecF, fun s => (κ : ℂ) * (u : ℂ) ^ s * Gr s, F, ?_⟩
  obtain ⟨hfg, h0, hg, hk, he, hf⟩ := selfDualPair_f F hcF hFEF hdu hdecF
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  refine ⟨hfg, h0, hg, hk, he, ?_, ?_, ?_, hf, hFEF, logF_integrableOn F hcF hFEF hdu hdecF, hserF⟩
  · exact (differentiable_const _).mul ((differentiable_id.const_cpow (Or.inl huC))) |>.mul hGr
  · refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hκ) ?_) hGr1
    rw [Complex.cpow_one]; exact huC
  · intro s hs
    rw [WeakFEPair.Λ_eq_mellin_of_zero' _ h0 hg]
    have hfun : (selfDualPair F hcF hFEF hdu hdecF).f = fun x => ((κ⁻¹ : ℝ) : ℂ) • ((Fr (u * x) : ℝ) : ℂ) := by
      funext x; rw [hf x]; simp only [hFdef, smul_eq_mul]; push_cast; ring
    rw [hfun, mellin_const_smul, mellin_comp_mul_left (fun x => ((Fr x : ℝ) : ℂ)) s hu0]
    rw [← hmatch s hs]
    have hcp : (u : ℂ) ^ (-s) * (u : ℂ) ^ s = 1 := by
      rw [Complex.cpow_neg, inv_mul_cancel₀]
      rw [Complex.cpow_def_of_ne_zero huC]; exact Complex.exp_ne_zero _
    simp only [smul_eq_mul]
    push_cast
    have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    calc (κ : ℂ)⁻¹ * ((u : ℂ) ^ (-s) * mellin (fun x => ((Fr x : ℝ) : ℂ)) s) * ((κ : ℂ) * (u : ℂ) ^ s * Gr s)
        = ((κ : ℂ)⁻¹ * κ) * ((u : ℂ) ^ (-s) * (u : ℂ) ^ s) * (mellin (fun x => ((Fr x : ℝ) : ℂ)) s * Gr s) := by
          ring
      _ = mellin (fun x => ((Fr x : ℝ) : ℂ)) s * Gr s := by rw [inv_mul_cancel₀ hκC, hcp]; ring

end KBridge


/-- THE GAP REDUCED TO KERNEL FACTS, any curve W over ℚ: a real theta kernel Fr in race normalization
    (Fr(1/x) = -(M x²) Fr(M x)), continuous, exponentially decaying, whose q-series is κ Σ a_k e^{-(c/√M)(k+1)x} with
    a_k = W.LFunction (k+1) (|a_k| ≤ (k+1)²), whose Mellin transform times an entire Gr (Gr 1 ≠ 0) is W's L-series on
    Re s > 3/2, plus a numeric head/tail certificate at rate c and rank 1 ⇒ WeakBSD W. For each congruent curve the
    remaining input is exactly its kernel's FE and q-series (the n = 5 instance is kernel-CLEAN). -/
theorem weakBSD_of_kernel_cert (W : WeierstrassCurve ℚ) (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0)
    (hc : 0 < c) (Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Set.Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s)
    (ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2)
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr M κ c hM hκ hc (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) W.toAffine.LSeries Gr
      hcont hFE hd hdec hser hGr hGr1 hmatch
  exact weakBSD_of_T_cert W P G hfg h0 hg hk he hG hG1 hm F hF hFEF hint c hc ha hserF K lo T hhead htail hlt hrank

end KC


/-- RANK-ONE WEAK BSD FROM A THETA KERNEL, any elliptic curve W over ℚ, with NO coefficient hypothesis (discharged
    for every curve by LFunction_abs_le_sq): kernel FE / continuity / decay / q-series in W's coefficients / Mellin
    match, one numeric head/tail certificate, rank 1 ⇒ WeakBSD W. -/
theorem weakBSD_of_kernel_cert' (W : WeierstrassCurve ℚ) (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0)
    (hc : 0 < c) (Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Set.Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s)
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := LFunction_abs_le_sq W (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  exact weakBSD_of_kernel_cert W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch ha K lo T hhead htail hlt
    hrank

#print axioms weakBSD_of_kernel_cert'

section GA39
/-! /solve#6 step 4 (/thinkbigger): B1 — for every finitely generated abelian group M and every set T2 of
2-torsion elements, 2^rank(M) · |T2| ≤ |M / 2M|. Structure theorem + surjection + finite-group count. -/

theorem card_quot_two_eq_card_ker (N : Type*) [AddCommGroup N] [Finite N] :
    Nat.card (N ⧸ (zsmulAddGroupHom (α := N) 2).range) =
      Nat.card (zsmulAddGroupHom (α := N) 2).ker := by
  set f := zsmulAddGroupHom (α := N) 2
  have h1 : Nat.card N = Nat.card f.ker * Nat.card f.range := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker).trans (mul_comm _ _)
  have h2 : Nat.card N = Nat.card (N ⧸ f.range) * Nat.card f.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [h1] at h2
  exact (Nat.eq_of_mul_eq_mul_right hpos h2).symm

/-- the general bound, stated for an explicit decomposition M ≃ (Fin n →₀ ℤ) × N with N finite. -/
theorem two_pow_mul_card_le_of_equiv (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Finite N] (n : ℕ)
    (φ : M ≃+ (Fin n →₀ ℤ) × N) (T2 : Finset M) (hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0) :
    2 ^ n * T2.card ≤ Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
  classical
  set fN := zsmulAddGroupHom (α := N) 2
  -- target: (Fin n → ZMod 2) × (N ⧸ 2N)
  let red : (Fin n →₀ ℤ) →+ (Fin n → ZMod 2) :=
    { toFun := fun f i => (f i : ZMod 2), map_zero' := by ext; simp, map_add' := by intros; ext; simp }
  let g : M →+ (Fin n → ZMod 2) × (N ⧸ fN.range) :=
    AddMonoidHom.prod (red.comp ((AddMonoidHom.fst _ _).comp φ.toAddMonoidHom))
      ((QuotientAddGroup.mk' fN.range).comp ((AddMonoidHom.snd _ _).comp φ.toAddMonoidHom))
  have hkill : (zsmulAddGroupHom (α := M) 2).range ≤ g.ker := by
    rintro _ ⟨m, rfl⟩
    rw [AddMonoidHom.mem_ker, zsmulAddGroupHom_apply, map_zsmul]
    generalize g m = z
    obtain ⟨v, q⟩ := z
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      refine Prod.ext ?_ ?_
      · funext i
        simp [two_zsmul, CharTwo.add_self_eq_zero]
        try exact Or.inl (by decide)
      · show (2 : ℤ) • (QuotientAddGroup.mk y : N ⧸ fN.range) = 0
        rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨y, rfl⟩
  let gbar := QuotientAddGroup.lift _ g hkill
  have hsurj : Function.Surjective gbar := by
    rintro ⟨v, q⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective fN.range q
    let f0 : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun i => ((v i).val : ℤ))
    refine ⟨QuotientAddGroup.mk (φ.symm (f0, y)), ?_⟩
    simp only [gbar, QuotientAddGroup.lift_mk, g, AddMonoidHom.prod_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    ext i
    · simp [red, f0]
    · rfl
  have hcard1 : Nat.card ((Fin n → ZMod 2) × (N ⧸ fN.range)) ≤
      Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
    haveI : Finite (N ⧸ fN.range) := inferInstance
    haveI : Finite ((Fin n → ZMod 2) × (N ⧸ fN.range)) := inferInstance
    by_cases hfin : Finite (M ⧸ (zsmulAddGroupHom (α := M) 2).range)
    · exact Nat.card_le_card_of_surjective _ hsurj
    · exfalso
      apply hfin
      -- the quotient injects into the finite target
      refine Finite.of_injective gbar ?_
      rw [injective_iff_map_eq_zero]
      intro q hq
      induction q using QuotientAddGroup.induction_on with
      | H m =>
        rw [QuotientAddGroup.eq_zero_iff]
        have hg : g m = 0 := hq
        have hf : ∀ i, ((φ m).1 i : ZMod 2) = 0 := fun i => by
          have := congrArg (fun z => z.1 i) hg; simpa [g, red] using this
        have hy : (QuotientAddGroup.mk (φ m).2 : N ⧸ fN.range) = 0 := by
          have := congrArg Prod.snd hg; simpa [g] using this
        rw [QuotientAddGroup.eq_zero_iff] at hy
        obtain ⟨y', hy'⟩ := hy
        have hdiv : ∀ i, 2 ∣ (φ m).1 i := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (hf i)
        let f' : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun i => (φ m).1 i / 2)
        refine ⟨φ.symm (f', y'), ?_⟩
        apply φ.injective
        simp only [zsmulAddGroupHom_apply, map_zsmul, AddEquiv.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · ext i
          simp [f']
          exact Int.mul_ediv_cancel' (hdiv i)
        · simpa [fN] using hy'
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
    card_quot_two_eq_card_ker] at hcard1
  -- T2 injects into N[2]
  have hinj : T2.card ≤ Nat.card fN.ker := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun t => ⟨(φ t.1).2, ?_⟩) ?_
    · rw [AddMonoidHom.mem_ker]; simp only [fN, zsmulAddGroupHom_apply]
      have := congrArg Prod.snd (congrArg φ (hT2 t.1 t.2))
      simpa [map_zsmul] using this
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      simp only [Subtype.mk.injEq] at h
      apply Subtype.ext
      apply φ.injective
      have hf : ∀ s ∈ T2, (2 : ℤ) • (φ s).1 = 0 := fun s hs => by
        have := congrArg Prod.fst (congrArg φ (hT2 s hs)); simpa [map_zsmul] using this
      have h1 : (φ t).1 = 0 := by
        have := hf t ht; ext i; have := congrArg (· i) this; simp at this; omega
      have h2 : (φ t').1 = 0 := by
        have := hf t' ht'; ext i; have := congrArg (· i) this; simp at this; omega
      exact Prod.ext (h1.trans h2.symm) h
  calc 2 ^ n * T2.card ≤ 2 ^ n * Nat.card fN.ker := Nat.mul_le_mul_left _ hinj
    _ ≤ _ := hcard1



/-- **B1 (general)**: every finitely generated abelian group M and set T2 of 2-torsion elements satisfy
2^rank(M) · |T2| ≤ |M / 2M|. -/
theorem two_pow_finrank_mul_card_le (M : Type) [AddCommGroup M] [Module.Finite ℤ M]
    (T2 : Finset M) (hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0) :
    2 ^ Module.finrank ℤ M * T2.card ≤ Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
  obtain ⟨n, ι, hι, p, hp, e, ⟨φ⟩⟩ := Module.equiv_free_prod_directSum ℤ M
  set N := DirectSum ι fun i => ℤ ⧸ ℤ ∙ p i ^ e i
  haveI : ∀ i, Finite (ℤ ⧸ ℤ ∙ p i ^ e i) := fun i => by
    have hne : p i ^ e i ≠ 0 := pow_ne_zero _ (hp i).ne_zero
    haveI : NeZero (p i ^ e i).natAbs := ⟨Int.natAbs_ne_zero.mpr hne⟩
    exact Finite.of_equiv _ (Int.quotientSpanEquivZMod (p i ^ e i)).toEquiv.symm
  haveI : Finite N := Finite.of_equiv _ (DirectSum.linearEquivFunOnFintype ℤ ι _).toEquiv.symm
  have hN : Module.rank ℤ N = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    refine ⟨(Nat.card N : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
    rw [natCast_zsmul]; exact card_nsmul_eq_zero'
  have hrank : Module.finrank ℤ M = n := by
    set K := LinearMap.ker (LinearMap.fst ℤ (Fin n →₀ ℤ) N)
    have hK : Module.rank ℤ K = 0 := by
      refine (rank_eq_zero_iff (R := ℤ) (M := K)).mpr ?_
      rintro ⟨⟨a, b⟩, hab⟩
      have ha : a = 0 := hab
      subst ha
      refine ⟨(Nat.card N : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
      apply Subtype.ext
      simp only [SetLike.val_smul, Submodule.coe_zero, Prod.smul_mk, smul_zero, Prod.mk_eq_zero, true_and]
      rw [natCast_zsmul]; exact card_nsmul_eq_zero'
    have hq := rank_quotient_add_rank_of_isDomain K
    rw [hK, add_zero,
      ((LinearMap.fst ℤ (Fin n →₀ ℤ) N).quotKerEquivOfSurjective LinearMap.fst_surjective).rank_eq,
      rank_finsupp_self] at hq
    rw [Module.finrank, φ.rank_eq, ← hq]
    simp
  rw [hrank]
  exact two_pow_mul_card_le_of_equiv M N n φ.toAddEquiv T2 hT2

/-! GENERAL rank-one close (any rational elliptic curve E): an entire completed L-function Lam of analytic order 1
at s = 1, an entire normalization G with G(1) ≠ 0 matching E's L-series on Re s > 3/2, and rank E(ℚ) = 1
give WeakBSD E. This is the last link E5_weakBSD instantiates. -/

open HasseWeil

theorem weakBSD_of_order_one_rank_one (E : WeierstrassCurve.Affine ℚ) (Lam : ℂ → ℂ) (G : ℂ → ℂ)
    (hLam : Differentiable ℂ Lam) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Lam s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Lam 1 = 1)
    (hrank : Module.finrank ℤ E.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨fun s => Lam s * G s, ⟨fun z => ((hLam.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hG0 : meromorphicOrderAt G 1 = 0 := by
    first
    | exact (meromorphicOrderAt_eq_zero_iff (hG.analyticAt 1).meromorphicAt).mpr hG1
    | (rw [(hG.analyticAt 1).meromorphicOrderAt_eq]; simp [(hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1])
  have hmul : meromorphicOrderAt (fun s => Lam s * G s) 1 = meromorphicOrderAt Lam 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hLam.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hG0, hrank]
  rfl


/-- THE FAMILY CLOSE (any rational elliptic curve with full 2-torsion): a 2-descent image of size ≤ 15, a
non-torsion point (rank ≥ 1), and an entire completed L-function of order 1 matching E's L-series give
WeakBSD E. E5 is the first instance; every rank-1 congruent curve y² = x³ − n²x is a candidate. -/
theorem weakBSD_of_descent15_and_order_one (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 15)
    (hpos : 1 ≤ Module.finrank ℤ E.Point)
    (Lam G : ℂ → ℂ) (hLam : Differentiable ℂ Lam) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Lam s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Lam 1 = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hrank : Module.finrank ℤ E.Point = 1 := by
    apply le_antisymm _ hpos
    have h1 := two_pow_finrank_mul_card_le E.Point T2 ht
    rw [hT] at h1
    have h2 := h1.trans hq
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  exact weakBSD_of_order_one_rank_one E Lam G hLam hG hG1 hmatch hord hrank


theorem one_le_rank_of_nontorsion (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (P : E.Point) (hP : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0) :
    1 ≤ Module.finrank ℤ E.Point := by
  by_contra h
  push_neg at h
  have h0 : Module.finrank ℤ E.Point = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h0
  obtain ⟨a, ha0, ha⟩ := h0 P
  exact hP a ha0 ha

/-- THE FAMILY CLOSE (any rational curve): full 2-torsion, a 2-descent bound of 15 classes, ONE point of
infinite order, and an entire completed L-function of order 1 at s = 1 matched to E's L-series give WeakBSD E.
Every rank-one congruent-number curve with |Sel2| <= 16 reduces to: a point, and its kernel FE. -/
theorem weakBSD_of_descent15_point_order_one (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 15)
    (P : E.Point) (hP : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0)
    (Lam G : ℂ → ℂ) (hLam : Differentiable ℂ Lam) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Lam s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Lam 1 = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  weakBSD_of_descent15_and_order_one E T2 hT ht hq (one_le_rank_of_nontorsion E P hP)
    Lam G hLam hG hG1 hmatch hord

end GA39


/-- RANK-ONE WEAK BSD WITH NO RANK OR COEFFICIENT HYPOTHESIS, any finitely generated elliptic curve E over ℚ:
    the theta kernel (FE, continuity, decay, q-series in E's coefficients, Mellin match), ONE numeric head/tail
    certificate, full 2-torsion, a 2-descent bound of 15 classes, and ONE point of infinite order ⇒ WeakBSD E.
    Per curve: a kernel, certificate numbers, a descent count, a point. -/
theorem weakBSD_of_kernel_point (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0) (hc : 0 < c) (Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Set.Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s)
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo)
    (T2 : Finset W.toAffine.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15)
    (Pt : W.toAffine.Point) (hPt : ∀ n : ℤ, n ≠ 0 → n • Pt ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := LFunction_abs_le_sq W (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr M κ c hM hκ hc (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) W.toAffine.LSeries Gr
      hcont hFE hd hdec hser hGr hGr1 hmatch
  have hord : meromorphicOrderAt P.Λ 1 = 1 :=
    rank_one_of_T_cert P hfg h0 hg hk he F hF hFEF hint (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) c hc ha hserF
      K lo T hhead htail hlt
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact weakBSD_of_descent15_point_order_one W.toAffine T2 hT ht hq Pt hPt P.Λ G hΛ hG hG1 hm hord

#print axioms weakBSD_of_kernel_point


/-- FULL RATIONAL 2-TORSION FOR THE WHOLE CONGRUENT FAMILY, any curve W = y² = x³ - n²x with n ≠ 0 over ℚ: the four
    points O, (0,0), (n,0), (-n,0) are distinct and each has order dividing 2 - the T2 input of En_data_gap for every n. -/
theorem En_two_torsion (W : WeierstrassCurve ℚ) (n : ℚ) (hn : n ≠ 0) (hW : W = ⟨0, 0, 0, -(n ^ 2), 0⟩) :
    ∃ T2 : Finset W.toAffine.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
  classical
  subst hW
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have hns : ∀ x : ℚ, x ^ 3 - n ^ 2 * x = 0 → 3 * x ^ 2 - n ^ 2 ≠ 0 →
      (WeierstrassCurve.toAffine (⟨0, 0, 0, -(n ^ 2), 0⟩ : WeierstrassCurve ℚ)).Nonsingular x 0 := by
    intro x hx hd
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; simp; linear_combination -hx, ?_⟩
    left; simp; intro h; apply hd; linear_combination -h
  have hO := hns 0 (by ring) (by simpa using hn2)
  have hP := hns n (by ring) (by intro h; apply hn2; linear_combination h / 2)
  have hM := hns (-n) (by ring) (by intro h; apply hn2; linear_combination h / 2)
  have two_tors : ∀ (x : ℚ) (h : (WeierstrassCurve.toAffine (⟨0, 0, 0, -(n ^ 2), 0⟩ : WeierstrassCurve ℚ)).Nonsingular x 0),
      (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x 0 h) = 0 := by
    intro x h
    rw [two_zsmul]
    have hneg : -(WeierstrassCurve.Affine.Point.some x 0 h) = WeierstrassCurve.Affine.Point.some x 0 h := by
      rw [WeierstrassCurve.Affine.Point.neg_some]; congr 1; simp [WeierstrassCurve.Affine.negY]
    nth_rewrite 2 [← hneg]
    exact add_neg_cancel _
  have hn' : n ≠ -n := by intro h; apply hn; linarith
  refine ⟨{0, .some 0 0 hO, .some n 0 hP, .some (-n) 0 hM}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; simp only [WeierstrassCurve.Affine.Point.some.injEq] at h; exact hn' h.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, WeierstrassCurve.Affine.Point.some.injEq, not_or]
      exact ⟨fun h => hn h.1.symm, fun h => hn (by linarith [h.1])⟩
    · simp
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact zsmul_zero 2
    · exact two_tors 0 hO
    · exact two_tors n hP
    · exact two_tors (-n) hM

/-! GAP CONJUNCT "point of infinite order", discharged for the WHOLE congruent family with n odd:
    any rational point with 2-adic valuation of x negative has infinite order (2-adic doubling chain,
    generalised from the closed E5 proof), plus the n = 13 instance from 13's rational right triangle
    (780/323, 323/30, 106921/9690). -/

open WeierstrassCurve WeierstrassCurve.Affine

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem v2_four' : padicValRat 2 (4 : ℚ) = 2 := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, h2]; norm_num

theorem dbl_v2' (n x y : ℚ) (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (hv : padicValRat 2 x < 0) :
    padicValRat 2 (((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x) = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  set v := padicValRat 2 x
  have hid : ((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x = (x ^ 2 + n ^ 2) ^ 2 / (4 * y ^ 2) := by
    field_simp
    rw [h]; ring
  rw [hid]
  have hA : padicValRat 2 (x ^ 2) = 2 * v := by rw [padicValRat.pow]; push_cast; rfl
  have hB : padicValRat 2 (n ^ 2) = 0 := by rw [padicValRat.pow, hn]; norm_num
  have hAB0 : x ^ 2 + n ^ 2 ≠ 0 := by positivity
  have hAB : padicValRat 2 (x ^ 2 + n ^ 2) = 2 * v :=
    (padicValRat.add_eq_of_lt hAB0 (pow_ne_zero 2 hx0) (pow_ne_zero 2 hn0) (by rw [hA, hB]; linarith)).trans hA
  have hC : padicValRat 2 (x ^ 3) = 3 * v := by rw [padicValRat.pow]; push_cast; rfl
  have hD : padicValRat 2 (-(n ^ 2 * x)) = v := by
    rw [padicValRat.neg, padicValRat.mul (pow_ne_zero 2 hn0) hx0, hB, zero_add]
  have hy2 : padicValRat 2 (y ^ 2) = 3 * v := by
    rw [h, sub_eq_add_neg]
    have hne : x ^ 3 + -(n ^ 2 * x) ≠ 0 := by rw [← sub_eq_add_neg, ← h]; exact pow_ne_zero 2 hy
    exact (padicValRat.add_eq_of_lt hne (pow_ne_zero 3 hx0) (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hn0) hx0))
      (by rw [hC, hD]; linarith)).trans hC
  rw [padicValRat.div (pow_ne_zero 2 hAB0) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)),
    padicValRat.pow, hAB, padicValRat.mul (by norm_num) (pow_ne_zero 2 hy), v2_four', hy2]
  push_cast; ring

namespace EnR

abbrev Ecn (n : ℚ) : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -(n ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine

variable (n : ℚ)

theorem eqn {x y : ℚ} (h : (Ecn n).Nonsingular x y) : y ^ 2 = x ^ 3 - n ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp at he
  linear_combination he

theorem addX_E (x y : ℚ) (hny : y ≠ (Ecn n).negY x y) :
    (Ecn n).addX x x ((Ecn n).slope x x y y) = ((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x := by
  rw [Affine.addX, Affine.slope_of_Y_ne rfl hny]
  simp only [Affine.negY]
  have hy : y - (-y) ≠ 0 := by
    intro h0; apply hny; simp only [Affine.negY]; linarith
  field_simp
  ring

theorem dbl_step (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (x y : ℚ) (h : (Ecn n).Nonsingular x y)
    (hv : padicValRat 2 x < 0) :
    ∃ (x' y' : ℚ) (h' : (Ecn n).Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have he := eqn n h
  have hy : y ≠ 0 := by
    rintro rfl
    have h3 : padicValRat 2 (x ^ 3) = padicValRat 2 (n ^ 2 * x) := by
      have : x ^ 3 = n ^ 2 * x := by linear_combination -he
      rw [this]
    rw [padicValRat.pow, padicValRat.mul (pow_ne_zero 2 hn0) hx0, padicValRat.pow, hn] at h3
    push_cast at h3; linarith
  have hny : y ≠ (Ecn n).negY x y := by
    simp only [Affine.negY]; intro h'; apply hy; linarith
  have hd := Point.add_self_of_Y_ne (h₁ := h) hny
  refine ⟨_, _, _, hd, ?_⟩
  rw [addX_E n x y hny]
  exact dbl_v2' n x y hn0 hn hy he hv

theorem chain (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (x0 y0 : ℚ) (h0 : (Ecn n).Nonsingular x0 y0)
    (hv0 : padicValRat 2 x0 < 0) (k : ℕ) :
    ∃ (x y : ℚ) (h : (Ecn n).Nonsingular x y),
      (2 ^ k) • (Point.some x0 y0 h0) = Point.some x y h ∧ padicValRat 2 x = padicValRat 2 x0 - 2 * k := by
  induction k with
  | zero => exact ⟨x0, y0, h0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, y, h, hk, hv⟩ := ih
    obtain ⟨x', y', h', hd, hv'⟩ := dbl_step n hn0 hn x y h (by rw [hv]; push_cast; linarith)
    refine ⟨x', y', h', ?_, ?_⟩
    · rw [pow_succ, mul_nsmul, two_nsmul, hk, hd]
    · rw [hv', hv]; push_cast; ring

/-- **GENERAL: every point with negative 2-adic x-valuation on y² = x³ − n²x (n a 2-adic unit) has infinite
    order.** -/
theorem infinite_order (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (x0 y0 : ℚ) (h0 : (Ecn n).Nonsingular x0 y0)
    (hv0 : padicValRat 2 x0 < 0) : ∀ z : ℤ, z ≠ 0 → z • (Point.some x0 y0 h0 : (Ecn n).Point) ≠ 0 := by
  intro z hz hzP
  have hfin : IsOfFinAddOrder (Point.some x0 y0 h0 : (Ecn n).Point) :=
    (isOfFinAddOrder_iff_zsmul_eq_zero).2 ⟨z, hz, hzP⟩
  set P : (Ecn n).Point := Point.some x0 y0 h0
  set N := addOrderOf P
  have hN : 0 < N := hfin.addOrderOf_pos
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := Finset.range N) (f := fun k => 2 ^ k % N)
    (by simp) (fun k _ => by simp [Nat.mod_lt _ hN])
  have hpt : (2 ^ a) • P = (2 ^ b) • P := by
    rw [← mod_addOrderOf_nsmul, ← mod_addOrderOf_nsmul (n := 2 ^ b)]
    exact congrArg (· • P) heq
  obtain ⟨xa, ya, ha', hka, hva⟩ := chain n hn0 hn x0 y0 h0 hv0 a
  obtain ⟨xb, yb, hb', hkb, hvb⟩ := chain n hn0 hn x0 y0 h0 hv0 b
  rw [hka, hkb] at hpt
  simp only [Point.some.injEq] at hpt
  rw [hpt.1] at hva
  rw [hva] at hvb
  have : (a : ℤ) = b := by linarith
  exact hab (by exact_mod_cast this)

/-- the gap's point conjunct in the exact form of En_data_gap5, for every odd n with a point of negative
    2-adic x-valuation. -/
theorem En_point_conjunct (W : WeierstrassCurve ℚ) (m : ℚ) (hW : W = ⟨0, 0, 0, -(m ^ 2), 0⟩) (hn0 : m ≠ 0)
    (hn : padicValRat 2 m = 0) (x0 y0 : ℚ) (h0 : W.toAffine.Nonsingular x0 y0) (hv0 : padicValRat 2 x0 < 0) :
    ∃ Pt : W.toAffine.Point, ∀ z : ℤ, z ≠ 0 → z • Pt ≠ 0 := by
  subst hW
  exact ⟨_, infinite_order m hn0 hn x0 y0 h0 hv0⟩

/-! n = 13 (squarefree, 13 % 8 = 5): the point from 13's triangle. -/

theorem v2_13 : padicValRat 2 (13 : ℚ) = 0 := by
  rw [show (13 : ℚ) = ((13 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 13 by norm_num)]

theorem P13_ns : (Ecn 13).Nonsingular (11432100241 / 375584400) (1105240264347961 / 7278825672000) := by
  rw [Affine.nonsingular_iff]
  refine ⟨by rw [Affine.equation_iff]; norm_num, ?_⟩
  left; norm_num

theorem v2_P13 : padicValRat 2 (11432100241 / 375584400 : ℚ) = -4 := by
  have hA : padicValRat 2 (11432100241 : ℚ) = 0 := by
    rw [show (11432100241 : ℚ) = ((11432100241 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 11432100241 by norm_num)]
  have hB : padicValRat 2 (23474025 : ℚ) = 0 := by
    rw [show (23474025 : ℚ) = ((23474025 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 23474025 by norm_num)]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (375584400 : ℚ) = 2 ^ 4 * 23474025 by norm_num, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, hA, hB, h2]
  norm_num

/-- **E13 HAS A POINT OF INFINITE ORDER** (rank of y² = x³ − 169x is at least 1 once Mordell-Weil is in hand). -/
theorem E13_point_infinite_order :
    ∃ Pt : (Ecn 13).Point, ∀ z : ℤ, z ≠ 0 → z • Pt ≠ 0 :=
  ⟨_, infinite_order 13 (by norm_num) v2_13 _ _ P13_ns (by rw [v2_P13]; norm_num)⟩

end EnR

#print axioms EnR.infinite_order
#print axioms EnR.En_point_conjunct
#print axioms EnR.E13_point_infinite_order


/-! Round 4: torsion of y² = x³ − n²x (n a 2-adic unit) is only the 2-torsion - every point with y ≠ 0 has
    infinite order (doubling lands at v₂(x) ≤ -2, then the 2-adic chain). -/
namespace EnR
open WeierstrassCurve WeierstrassCurve.Affine

theorem v2_double_neg (n x y : ℚ) (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (hv : 0 ≤ padicValRat 2 x) :
    padicValRat 2 (((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x) < 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy
    have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hid : ((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x = (x ^ 2 + n ^ 2) ^ 2 / (4 * y ^ 2) := by
    field_simp
    rw [h]; ring
  rw [hid]
  have hu0 : x ^ 2 + n ^ 2 ≠ 0 := by positivity
  have hw0 : x ^ 2 - n ^ 2 ≠ 0 := by
    intro hw; apply hy
    have : y ^ 2 = 0 := by rw [h]; linear_combination x * hw
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hA : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by rw [padicValRat.pow]; push_cast; rfl
  have hB : padicValRat 2 (n ^ 2) = 0 := by rw [padicValRat.pow, hn]; norm_num
  have hy2 : padicValRat 2 (y ^ 2) = padicValRat 2 x + padicValRat 2 (x ^ 2 - n ^ 2) := by
    rw [show y ^ 2 = x * (x ^ 2 - n ^ 2) by rw [h]; ring, padicValRat.mul hx0 hw0]
  have hyev : padicValRat 2 (y ^ 2) = 2 * padicValRat 2 y := by rw [padicValRat.pow]; push_cast; ring
  have hfinal : padicValRat 2 ((x ^ 2 + n ^ 2) ^ 2 / (4 * y ^ 2)) =
      2 * padicValRat 2 (x ^ 2 + n ^ 2) - 2 - padicValRat 2 (y ^ 2) := by
    rw [padicValRat.div (pow_ne_zero 2 hu0) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)),
      padicValRat.pow, padicValRat.mul (by norm_num) (pow_ne_zero 2 hy), v2_four']
    push_cast; ring
  rw [hfinal]
  rcases lt_or_eq_of_le hv with hpos | hzero
  · have ha : padicValRat 2 (x ^ 2 + n ^ 2) = 0 := by
      rw [add_comm]
      exact (padicValRat.add_eq_of_lt (by rw [add_comm]; exact hu0) (pow_ne_zero 2 hn0) (pow_ne_zero 2 hx0)
        (by rw [hA, hB]; linarith)).trans hB
    have hb : padicValRat 2 (x ^ 2 - n ^ 2) = 0 := by
      have hne : -(n ^ 2) + x ^ 2 ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact hw0
      have hB' : padicValRat 2 (-(n ^ 2)) = 0 := by rw [padicValRat.neg, hB]
      rw [sub_eq_add_neg, add_comm]
      exact (padicValRat.add_eq_of_lt hne (neg_ne_zero.mpr (pow_ne_zero 2 hn0)) (pow_ne_zero 2 hx0)
        (by rw [hA, hB']; linarith)).trans hB'
    rw [hy2, ha, hb]; linarith
  · have hvx : padicValRat 2 x = 0 := hzero.symm
    have hsum : (x ^ 2 + n ^ 2) + (x ^ 2 - n ^ 2) = 2 * x ^ 2 := by ring
    have hs0 : (x ^ 2 + n ^ 2) + (x ^ 2 - n ^ 2) ≠ 0 := by
      rw [hsum]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hx0)
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
    have hsv : padicValRat 2 ((x ^ 2 + n ^ 2) + (x ^ 2 - n ^ 2)) = 1 := by
      rw [hsum, padicValRat.mul (by norm_num) (pow_ne_zero 2 hx0), hA, hvx, h2]; norm_num
    have ha0 : 0 ≤ padicValRat 2 (x ^ 2 + n ^ 2) := by
      have := padicValRat.min_le_padicValRat_add (p := 2) hu0
      rw [hA, hB, hvx] at this; simpa using this
    obtain ⟨k, hk⟩ : ∃ k : ℤ, padicValRat 2 (x ^ 2 - n ^ 2) = 2 * k := ⟨padicValRat 2 y, by
      rw [← hyev, hy2, hvx, zero_add]⟩
    rw [hy2, hvx]
    by_cases hab : padicValRat 2 (x ^ 2 + n ^ 2) = padicValRat 2 (x ^ 2 - n ^ 2)
    · have hle := padicValRat.min_le_padicValRat_add (p := 2) hs0
      rw [hsv, hab, min_self] at hle
      omega
    · have heq := padicValRat.add_eq_min (p := 2) hs0 hu0 hw0 hab
      rw [hsv] at heq
      rcases le_total (padicValRat 2 (x ^ 2 + n ^ 2)) (padicValRat 2 (x ^ 2 - n ^ 2)) with hle | hle
      · rw [min_eq_left hle] at heq; omega
      · rw [min_eq_right hle] at heq; omega

/-- **GENERAL: on y² = x³ − n²x (n a nonzero 2-adic unit) EVERY rational point with y ≠ 0 has infinite order.** -/
theorem nontorsion_of_y_ne (n : ℚ) (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (x y : ℚ)
    (h : (Ecn n).Nonsingular x y) (hy : y ≠ 0) :
    ∀ z : ℤ, z ≠ 0 → z • (Point.some x y h : (Ecn n).Point) ≠ 0 := by
  by_cases hv : padicValRat 2 x < 0
  · exact infinite_order n hn0 hn x y h hv
  push_neg at hv
  have he := eqn n h
  have hny : y ≠ (Ecn n).negY x y := by
    simp only [Affine.negY]; intro h'; apply hy; linarith
  obtain ⟨x', y', h', hd', hv'⟩ : ∃ (x' y' : ℚ) (h' : (Ecn n).Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ padicValRat 2 x' < 0 :=
    ⟨_, _, _, Point.add_self_of_Y_ne (h₁ := h) hny, by
      rw [addX_E n x y hny]; exact v2_double_neg n x y hn0 hn hy he hv⟩
  have hinf := infinite_order n hn0 hn x' y' h' hv'
  intro z hz hzP
  apply hinf z hz
  rw [← hd', zsmul_add, hzP, add_zero]

/-- the gap's point conjunct from ANY rational point with y ≠ 0. -/
theorem En_point_of_y_ne (W : WeierstrassCurve ℚ) (m : ℚ) (hW : W = ⟨0, 0, 0, -(m ^ 2), 0⟩) (hn0 : m ≠ 0)
    (hn : padicValRat 2 m = 0) (x0 y0 : ℚ) (h0 : W.toAffine.Nonsingular x0 y0) (hy : y0 ≠ 0) :
    ∃ Pt : W.toAffine.Point, ∀ z : ℤ, z ≠ 0 → z • Pt ≠ 0 := by
  subst hW
  exact ⟨_, nontorsion_of_y_ne m hn0 hn x0 y0 h0 hy⟩

end EnR

#print axioms EnR.nontorsion_of_y_ne
#print axioms EnR.En_point_of_y_ne

open WeierstrassCurve

namespace E13R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -169, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -169, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := by unfold E; infer_instance

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 13 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E] at he
  linear_combination he

end E13R

namespace E13R
open WeierstrassCurve WeierstrassCurve.Affine

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 13) (h3 : r3 ^ 2 = r1 ^ 2 + 13)
    (hns : E.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
  have h12 : r1 + r2 ≠ 0 := by
    intro h; have : r2 = -r1 := by linarith
    rw [this] at h2; nlinarith
  have h13 : r1 + r3 ≠ 0 := by
    intro h; have : r3 = -r1 := by linarith
    rw [this] at h3; nlinarith
  have h23 : r2 + r3 ≠ 0 := by
    intro h; have : r3 = -r2 := by linarith
    rw [this] at h3; nlinarith
  set xQ := r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3 with hxQ
  set yQ := (r1 + r2) * (r1 + r3) * (r2 + r3) with hyQdef
  have hyQ : yQ ≠ 0 := mul_ne_zero (mul_ne_zero h12 h13) h23
  -- Q on the curve: yQ² = xQ³ − 169 xQ
  have hcurve : yQ ^ 2 = xQ ^ 3 - 169 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 13)) * h2 + (xQ * (xQ - 13) + xQ * (r2 ^ 2 - (r1 ^ 2 - 13))) * h3
  have heq : E.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E]; linear_combination hcurve
  have hQ : E.Nonsingular xQ yQ := (E.equation_iff_nonsingular).1 heq
  -- the tangent slope at Q is r1 + r2 + r3
  have hslope : (3 * xQ ^ 2 - 169) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 13) * h2 + (-2 * xQ + 13 - (r2 ^ 2 - (r1 ^ 2 - 13))) * h3
  have hny : yQ ≠ E.negY xQ yQ := by
    simp only [E, Affine.negY]; intro h; apply hyQ; linarith
  refine ⟨Point.some xQ yQ hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hny]
  have hl : E.slope xQ xQ yQ yQ = r1 + r2 + r3 := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    rw [div_eq_iff (by intro h; apply hyQ; linarith)]
    linear_combination hslope
  congr 1
  · rw [Affine.addX, hl]; simp only [E, hxQ]
    first | linear_combination h2 + h3 | linear_combination -h2 - h3
  · rw [Affine.addY, Affine.negAddY, Affine.addX, hl]; simp only [E, Affine.negY, hxQ, hyQdef]
    first | linear_combination (-(r1 + r2 + r3)) * h2 + (-(r1 + r2 + r3)) * h3 | linear_combination (r1 + r2 + r3) * h2 + (r1 + r2 + r3) * h3

/-- B2 kernel direction: x, x−13, x+13 squares ⇒ P ∈ 2E. -/
theorem halve (x y : ℚ) (h : E.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 13) (hr3 : r3 ^ 2 = x + 13) :
    ∃ Q : E.Point, Q + Q = Point.some x y h := by
  have he := eqn h
  have hy2 : y ^ 2 = (r1 * r2 * r3) ^ 2 := by rw [he]; rw [mul_pow, mul_pow, hr1, hr2, hr3]; ring
  have hsq : y = r1 * r2 * r3 ∨ y = -(r1 * r2 * r3) := sq_eq_sq_iff_eq_or_eq_neg.1 hy2
  subst hr1
  rcases hsq with hy | hy
  · subst hy
    exact halve_core r1 r2 r3 (by rw [hr2]) (by rw [hr3]) h
  · have hy' : y = (-r1) * r2 * r3 := by rw [hy]; ring
    subst hy'
    have := halve_core (-r1) r2 r3 (by rw [hr2]; ring) (by rw [hr3]; ring) (by simpa using h)
    simpa using this

end E13R

theorem chord_vieta (n x1 y1 x2 y2 : ℚ) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2) :
    let l := (y1 - y2) / (x1 - x2)
    let ν := y1 - l * x1
    let x3 := l ^ 2 - x1 - x2
    x1 * x2 * x3 = ν ^ 2 ∧ (x1 - n) * (x2 - n) * (x3 - n) = (l * n + ν) ^ 2 := by
  intro l ν x3
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  -- key: y2 = l*x2 + ν as well
  have hy2 : y2 = l * x2 + ν := by simp only [ν, l]; field_simp; ring
  -- the cubic minus the line square has roots x1, x2, x3
  have key : ∀ t : ℚ, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 = (t - x1) * (t - x2) * (t - x3) := by
    intro t
    -- compare coefficients: degree-2 coefficient gives x3; the rest from h1, h2
    have e1 : x1 ^ 3 - n ^ 2 * x1 - (l * x1 + ν) ^ 2 = 0 := by
      have : l * x1 + ν = y1 := by simp only [ν]; ring
      rw [this, ← h1]; ring
    have e2 : x2 ^ 3 - n ^ 2 * x2 - (l * x2 + ν) ^ 2 = 0 := by rw [← hy2, ← h2]; ring
    -- the polynomial P(t) - (t-x1)(t-x2)(t-x3) is of degree ≤ 1 (cubic and quadratic terms cancel)
    -- and vanishes at x1, x2 with x1 ≠ x2, hence identically
    have lin : ∀ t, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 - (t - x1) * (t - x2) * (t - x3) =
        (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * t + (-(ν ^ 2) + x1 * x2 * x3) := by
      intro t; simp only [x3]; ring
    have hA := lin x1
    have hB := lin x2
    rw [e1] at hA; rw [e2] at hB
    simp only [sub_self, mul_zero, zero_mul, sub_zero] at hA hB
    have hc : -(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0 := by
      have := hA.symm.trans hB
      have h' : (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
        linear_combination this
      rcases mul_eq_zero.mp h' with h | h
      · exact h
      · exact absurd h hd
    have hc0 : -(ν ^ 2) + x1 * x2 * x3 = 0 := by rw [hc, zero_mul, zero_add] at hA; linarith
    have := lin t
    rw [hc, hc0, zero_mul, zero_add] at this
    linarith
  constructor
  · have := key 0; ring_nf at this ⊢; linarith
  · have := key n; ring_nf at this ⊢; linarith

theorem card_quot_two_le_of_descent {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (δ : G →+ H) (hker : δ.ker = (zsmulAddGroupHom (α := G) 2).range)
    (S : Finset H) (himg : ∀ g, δ g ∈ S) :
    Nat.card (G ⧸ (zsmulAddGroupHom (α := G) 2).range) ≤ S.card := by
  classical
  rw [← hker]
  -- G / ker δ ≃ range δ ⊆ S
  have e := QuotientAddGroup.quotientKerEquivRange δ
  rw [Nat.card_congr e.toEquiv]
  have hsub : (δ.range : Set H) ⊆ (S : Set H) := by
    rintro _ ⟨g, rfl⟩; exact himg g
  calc Nat.card δ.range = Nat.card (δ.range : Set H) := rfl
    _ ≤ Nat.card (S : Set H) := Nat.card_mono (S.finite_toSet) hsub
    _ = S.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

namespace E13R
open WeierstrassCurve WeierstrassCurve.Affine

theorem double_squares (x y : ℚ) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 169) / (2 * y)) ^ 2 ∧
      x3 - 13 = ((x ^ 2 - 26 * x - 169) / (2 * y)) ^ 2 ∧
      x3 + 13 = ((x ^ 2 + 26 * x - 169) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E.slope x x y y = (3 * x ^ 2 - 169) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    congr 1 <;> ring
  have hX : E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 169) / (2 * y)) ^ 2 - 2 * x := by
    rw [Affine.addX, hl]; simp [E]; ring
  rw [hX]
  have h2y : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  have gen : ∀ a b c : ℚ, a ^ 2 - 8 * x * y ^ 2 + 4 * c * y ^ 2 = b ^ 2 →
      (a / (2 * y)) ^ 2 - 2 * x + c = (b / (2 * y)) ^ 2 := by
    intro a b c hab
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 h2y)]
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    linear_combination hab
  refine ⟨?_, ?_, ?_⟩
  · have := gen (3 * x ^ 2 - 169) (x ^ 2 + 169) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 169) (x ^ 2 - 26 * x - 169) (-13)
      (by linear_combination (-(8 * x + 52)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 169) (x ^ 2 + 26 * x - 169) 13
      (by linear_combination (-(8 * x - 52)) * he)
    linear_combination this

end E13R

namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E13R.E.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-169) else sq x, if x = 13 then sq 338 else sq (x - 13))
end E13D

namespace E13D

theorem sq_mul (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq (a * b) = sq a + sq b := by
  unfold sq
  rw [dif_neg (mul_ne_zero ha hb), dif_neg ha, dif_neg hb, ← ofMul_mul, ← QuotientGroup.mk_mul]
  congr 2
  ext; simp

theorem sq_pow_two (s : ℚ) (hs : s ≠ 0) : sq (s ^ 2) = 0 := by
  unfold sq
  rw [dif_neg (pow_ne_zero 2 hs)]
  show Additive.ofMul _ = Additive.ofMul 1
  congr 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 s hs, by ext; simp⟩

theorem sq_self_add (a : ℚ) (ha : a ≠ 0) : sq a + sq a = 0 := by
  rw [← sq_mul a a ha ha, ← pow_two]; exact sq_pow_two a ha

/-- the generic chord step of δ in one coordinate: abc = s² ⇒ [c] = [a] + [b]. -/
theorem sq_chord (a b c s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a * b * c = s ^ 2) :
    sq c = sq a + sq b := by
  have hs : s ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
    rcases h with (h | h) | h <;> contradiction
  have h0 : sq a + sq b + sq c = 0 := by
    rw [← sq_mul a b ha hb, ← sq_mul (a * b) c (mul_ne_zero ha hb) hc, h]
    exact sq_pow_two s hs
  have hab := sq_self_add a ha
  have hbb := sq_self_add b hb
  have hsum : sq a + sq b + (sq a + sq b) = 0 := by
    calc sq a + sq b + (sq a + sq b) = (sq a + sq a) + (sq b + sq b) := by abel
      _ = 0 := by rw [hab, hbb, add_zero]
  calc sq c = -(sq a + sq b) := eq_neg_of_add_eq_zero_right h0
    _ = sq a + sq b := neg_eq_of_add_eq_zero_right hsum

end E13D

namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine

theorem five_not_square (r : ℚ) : r ^ 2 ≠ 13 := by
  intro h
  have : IsSquare (13 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  first
  | (rw [Rat.isSquare_iff]; decide)
  | (rw [Rat.isSquare_iff]; norm_num)
  | (intro hs
     have hirr := Nat.prime_thirteen.irrational_sqrt
     obtain ⟨q, hq⟩ := hs
     apply hirr
     refine ⟨|q|, ?_⟩
     rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
     congr 1
     have : ((13 : ℚ) : ℝ) = ((q * q : ℚ) : ℝ) := by rw [hq]
     push_cast at this ⊢; rw [this]; ring)


theorem δ_self (x y : ℚ) (h : E13R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx13 : x ≠ 13) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx13, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx13))

/-- doubling: δ(2P) = 0 = δP + δP (generic x). -/
theorem δ_double (x y : ℚ) (h : E13R.E.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx13 : x ≠ 13) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx13]
  obtain ⟨x3, y3, h3, hsum, e0, e13, -⟩ := E13R.double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n13 : x3 ≠ 13 := by
    intro h13; rw [e0] at h13; exact five_not_square _ h13
  have n13' : x3 - 13 ≠ 0 := sub_ne_zero.2 n13
  simp only [δfun, if_neg n0, if_neg n13]
  have z0 : (x ^ 2 + 169) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z13 : (x ^ 2 - 26 * x - 169) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e13; simp at e13; exact n13' e13
  rw [e13, e0, sq_pow_two _ z0, sq_pow_two _ z13]; rfl

/-- inverse pair: δ(P + (-P)) = δ 0 = 0 = δP + δ(-P) (generic x). -/
theorem δ_neg_pair (x y : ℚ) (h : E13R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx13 : x ≠ 13) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx13, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx13))).symm

end E13D

namespace E13D

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha13 : a ≠ 13) (hb13 : b ≠ 13)
    (hab : a * b = -169) (ht : (a - 13) * (b - 13) * (-13) = t ^ 2) :
    ((sq (-169), sq (-13)) : Q2 × Q2) = (sq a, sq (a - 13)) + (sq b, sq (b - 13)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-169) 169 ha hb (by norm_num) ?_) ?_
  · show a * b * (-169) = 169 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha13) (sub_ne_zero.2 hb13) (by norm_num) ht

end E13D



/- /solve#6 step 19 kbk r1: the (13,0) chord class identity (twin of δ_origin_classes):
(x1-13)(x2-13) = 338 (n_chord_vieta, n = 13) ⇒ δ(13,0) = (sq 13, sq 338) = δP1 + δP2. -/
namespace E13D

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha13 : a ≠ 13) (hb13 : b ≠ 13)
    (hab : (a - 13) * (b - 13) = 338) (hs : a * b * 13 = s ^ 2) :
    ((sq 13, sq 338) : Q2 × Q2) = (sq a, sq (a - 13)) + (sq b, sq (b - 13)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 13 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 338 338 (sub_ne_zero.2 ha13) (sub_ne_zero.2 hb13) (by norm_num)
    (by rw [hab]; norm_num)

end E13D

theorem origin_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * x2 = y2 * x1) : x1 * x2 = -n ^ 2 := by
  set l := y1 / x1 with hl
  have hy1 : y1 = l * x1 := by rw [hl]; field_simp
  have hy2 : y2 = l * x2 := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hx1]; linear_combination -hcol
  have q1 : x1 ^ 2 - l ^ 2 * x1 - n ^ 2 = 0 := by
    have : x1 * (x1 ^ 2 - l ^ 2 * x1 - n ^ 2) = 0 := by rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx1
    · exact h
  have q2 : x2 ^ 2 - l ^ 2 * x2 - n ^ 2 = 0 := by
    have : x2 * (x2 ^ 2 - l ^ 2 * x2 - n ^ 2) = 0 := by rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx2
    · exact h
  have hsum : l ^ 2 = x1 + x2 := by
    have : (x1 - x2) * (x1 + x2 - l ^ 2) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination -h
  rw [hsum] at q1
  linear_combination -q1

/-! /solve#6 step 18 GENERAL shot at GAP B2.1a-torsion, the (n,0) twin: a line through (n,0) meets
y² = x³ − n²x again at x1, x2 with (x1 − n)(x2 − n) = 2n² (every congruent curve, every field). -/

theorem n_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ n) (hx2 : x2 ≠ n)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * (x2 - n) = y2 * (x1 - n)) : (x1 - n) * (x2 - n) = 2 * n ^ 2 := by
  have d1 : x1 - n ≠ 0 := sub_ne_zero.2 hx1
  have d2 : x2 - n ≠ 0 := sub_ne_zero.2 hx2
  set l := y1 / (x1 - n) with hl
  have hy1 : y1 = l * (x1 - n) := by rw [hl]; field_simp
  have hy2 : y2 = l * (x2 - n) := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff d1]; linear_combination -hcol
  have q1 : (x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2 = 0 := by
    have : (x1 - n) * ((x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2) = 0 := by
      rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d1
    · exact h
  have q2 : (x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2 = 0 := by
    have : (x2 - n) * ((x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2) = 0 := by
      rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d2
    · exact h
  have hsum : 3 * n - l ^ 2 = -((x1 - n) + (x2 - n)) := by
    have : (x1 - x2) * ((x1 - n) + (x2 - n) + (3 * n - l ^ 2)) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination h
  rw [hsum] at q1
  linear_combination -q1


namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δfun_some (x y : ℚ) (h : E13R.E.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-169) else sq x, if x = 13 then sq 338 else sq (x - 13)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E13R.E.Nonsingular x1 y1) (h2 : E13R.E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a13 : x1 ≠ 13) (b0 : x2 ≠ 0) (b13 : x2 ≠ 13) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E13R.E.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E13R.E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E13R.E.addX x1 x2 (E13R.E.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E13R.E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 13 x1 y1 x2 y2 hx (E13R.eqn h1) (E13R.eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a13, if_neg b0, if_neg b13, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c13 : x3 ≠ 13 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c13]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 13 x1 y1 x2 y2 hx a0 b0 (E13R.eqn h1) (E13R.eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 13 + (y1 - l * x1)) a0 b0 a13 b13 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c13 : x3 = 13
    · rw [if_neg c0, if_pos c13, c13]
      rw [c13] at A B
      have hν : l * 13 + (y1 - l * x1) = 0 := by
        have : (l * 13 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 13) = y2 * (x1 - 13) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 13 x1 y1 x2 y2 hx a13 b13 (E13R.eqn h1) (E13R.eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a13 b13 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c13]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a13) (sub_ne_zero.2 b13) (sub_ne_zero.2 c13) B)

end E13D



/- /solve#6 step 21 (/winner) push: δ_add with the 2-torsion point T0 = (0,0) as a summand
(P generic, y ≠ 0): P + T0 = (-169/x, ·) and δ(P + T0) = δP + δT0. -/
namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_origin (x y : ℚ) (h : E13R.E.Nonsingular x y) (h0 : E13R.E.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a13 : x ≠ 13) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := E13R.eqn h
  have am13 : x ≠ -13 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E13R.E.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E13R.E.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E13R.E.addX x 0 (E13R.E.slope x 0 y 0) = -169 / x := by
    rw [Affine.addX, hl]; simp [E13R.E]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-169 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c13 : (-169 / x : ℚ) ≠ 13 := by
    intro hc; apply am13; field_simp at hc; linarith
  have c13' : (-169 / x : ℚ) - 13 ≠ 0 := sub_ne_zero.2 c13
  rw [if_neg c0, if_neg c13, if_neg a0, if_neg a13, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 13),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-169) _ 169 a0 (by norm_num) c0 ?_) ?_
  · show x * (-169) * (-169 / x) = 169 ^ 2
    field_simp
  · show sq (-169 / x - 13) = sq (x - 13) + sq (0 - 13)
    rw [show (0 : ℚ) - 13 = -13 by norm_num]
    refine sq_chord (x - 13) (-13) _ (13 * y / x) (sub_ne_zero.2 a13) (by norm_num) c13' ?_
    field_simp
    linear_combination (-13) * he

end E13D

theorem den_is_square (m e n Y : ℤ) (he : 0 < e) (hco : IsCoprime e m)
    (h : Y ^ 2 = e * (m * (m - n * e) * (m + n * e))) : ∃ a : ℤ, e = a ^ 2 := by
  have c1 : IsCoprime e (m - n * e) := by
    rw [show m - n * e = m + e * (-n) by ring]; exact hco.add_mul_left_right (-n)
  have c2 : IsCoprime e (m + n * e) := by
    rw [show m + n * e = m + e * n by ring]; exact hco.add_mul_left_right n
  have hc : IsCoprime e (m * (m - n * e) * (m + n * e)) := (hco.mul_right c1).mul_right c2
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h.symm
  · exact ⟨a, ha⟩
  · exfalso
    have : -a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
    omega

/-! COWBOY R3 (GAP B2.3, δ_image second coordinate): the generic square-class engine, and its use for
x − n: if (m−ne)·(m(m+ne)) = W², m, e coprime, then m − ne = ± g·s² with g ∣ 2n². -/

theorem square_class_of_mul (u V W K : ℤ) (hu : u ≠ 0) (h : W ^ 2 = u * V)
    (hdiv : ∀ g : ℤ, g ∣ u → g ∣ V → g ∣ K) :
    ∃ g s : ℤ, g ∣ K ∧ (u = g * s ^ 2 ∨ u = -(g * s ^ 2)) := by
  have hpos : 0 < Int.gcd u V := Int.gcd_pos_of_ne_zero_left V hu
  obtain ⟨g, m1, R1, hg, hgcd, hm1, hR1⟩ := Int.exists_gcd_one' hpos
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hgu : (g : ℤ) ∣ u := ⟨m1, by rw [hm1]; ring⟩
  have hgV : (g : ℤ) ∣ V := ⟨R1, by rw [hR1]; ring⟩
  have hgK := hdiv g hgu hgV
  have hW : W ^ 2 = (g : ℤ) ^ 2 * (m1 * R1) := by rw [h, hm1, hR1]; ring
  have hgW : (g : ℤ) ∣ W := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨m1 * R1, hW⟩
  obtain ⟨w, hw⟩ := hgW
  have hmR : m1 * R1 = w ^ 2 := by
    have : (g : ℤ) ^ 2 * (m1 * R1) = (g : ℤ) ^ 2 * w ^ 2 := by rw [← hW, hw]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) this
  obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hgcd hmR
  · exact ⟨g, s, hgK, Or.inl (by rw [hm1, hs]; ring)⟩
  · exact ⟨g, s, hgK, Or.inr (by rw [hm1, hs]; ring)⟩

theorem second_class (m n e W : ℤ) (hu : m - n * e ≠ 0) (hco : IsCoprime m e)
    (h : W ^ 2 = (m - n * e) * (m * (m + n * e))) :
    ∃ g s : ℤ, g ∣ 2 * n ^ 2 ∧ (m - n * e = g * s ^ 2 ∨ m - n * e = -(g * s ^ 2)) := by
  refine square_class_of_mul _ _ W _ hu h ?_
  intro g h1 h2
  have hce : IsCoprime (m - n * e) e := by
    rw [show m - n * e = m + (-n) * e by ring]
    exact (IsCoprime.add_mul_right_left_iff).2 hco
  have hge : IsCoprime g e := by
    obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
  have hd : g ∣ 2 * n ^ 2 * e ^ 2 := by
    have : 2 * n ^ 2 * e ^ 2 = m * (m + n * e) - (m - n * e) * (m + 2 * n * e) := by ring
    rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
  exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right hd

/-! COWBOY R4 (GAP B2.3, the cut that makes |image| ≤ 15): the conic u² − 2v² = 13 has NO rational
point (13-adic descent: 2 is not a square mod 13). Kills the class (1, 2) of the 2-descent of E13. -/

theorem mod13_key : ∀ a b : ZMod 13, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem no_int_sol : ∀ (k : ℕ) (U V W : ℤ), W.natAbs = k → U ^ 2 - 2 * V ^ 2 = 13 * W ^ 2 → W = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W hk h
    by_contra hW
    have hz : ((U : ZMod 13)) ^ 2 = 2 * ((V : ZMod 13)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 13)) h
      push_cast at this
      have h13 : ((13 : ℤ) : ZMod 13) = 0 := by decide
      simp only [Int.cast_ofNat] at h13
      rw [show ((13 : ZMod 13)) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this
    obtain ⟨hU, hV⟩ := mod13_key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = 13 * (U1 ^ 2 - 2 * V1 ^ 2) := by
      have h' : (13 : ℤ) * W ^ 2 = 13 * (13 * (U1 ^ 2 - 2 * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have h13W : (13 : ℤ) ∣ W := by
      have : (13 : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := h13W
    have h3 : U1 ^ 2 - 2 * V1 ^ 2 = 13 * W1 ^ 2 := by
      have h' : (13 : ℤ) * (U1 ^ 2 - 2 * V1 ^ 2) = 13 * (13 * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    have hlt : W1.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have : W1.natAbs ≠ 0 := by
        intro h0; apply hW; rw [Int.natAbs_eq_zero.1 h0]; ring
      simp; omega
    have := ih _ hlt U1 V1 W1 rfl h3
    apply hW; rw [this]; ring

theorem no_rat_conic (u v : ℚ) : u ^ 2 - 2 * v ^ 2 ≠ 13 := by
  intro h
  set d : ℤ := (u.den : ℤ) * v.den with hd
  have hd0 : (d : ℚ) ≠ 0 := by rw [hd]; push_cast; exact mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)
  have hu : u * d = (u.num * v.den : ℤ) := by
    rw [hd]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hv : v * d = (v.num * u.den : ℤ) := by
    rw [hd]; push_cast; rw [mul_comm (u.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have key : ((u.num * v.den : ℤ) : ℚ) ^ 2 - 2 * ((v.num * u.den : ℤ) : ℚ) ^ 2 = 13 * (d : ℚ) ^ 2 := by
    rw [← hu, ← hv]; linear_combination (d : ℚ) ^ 2 * h
  have keyZ : (u.num * v.den) ^ 2 - 2 * (v.num * u.den) ^ 2 = 13 * d ^ 2 := by exact_mod_cast key
  have := no_int_sol _ _ _ d rfl keyZ
  exact hd0 (by rw [this]; simp)



/- COWBOY R13 (GAP B2.3 on E13 itself): every affine point with y ≠ 0 has x = g·r² with g ∣ 169 and
x − 13 = g'·r'² with g' ∣ 338 (num/den clearing + den_is_square + square_class_of_mul). -/
namespace E13Img

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 169 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 13 * x.den) * (x.num + 13 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 169 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 169 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 13 * x.den) * (x.num + 13 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 13 * x.den) * (x.num + 13 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem first_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 169 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 169 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 13 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - 13 * e) * (m + 13 * e))) Z 169 hm0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 13 * e) * (m + 13 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 169 * e ^ 2 := by
        have : 169 * e ^ 2 = m * m - (m - 13 * e) * (m + 13 * e) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 m) h3
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hm0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp

theorem second_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 169 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 338 ∧ ∃ r : ℚ, r ≠ 0 ∧ x - 13 = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 13 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  have hu0 : m - 13 * e ≠ 0 := by
    intro h0
    have hx13 : x = 13 := by
      rw [hxe]; have : (m : ℚ) = 13 * e := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    apply hy; have : y ^ 2 = 0 := by rw [h, hx13]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul (m - 13 * e) (e * (m * (m + 13 * e))) Z 338 hu0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 13 * e) e := by
        rw [show m - 13 * e = m + (-13) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 13 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 338 * e ^ 2 := by
        have : 338 * e ^ 2 = m * (m + 13 * e) - (m - 13 * e) * (m + 26 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hu0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hx13e : x - 13 = ((m - 13 * e : ℤ) : ℚ) / e := by
    rw [hxe]; push_cast; field_simp
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx13e, h', hea]; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx13e, h', hea]; push_cast; field_simp

end E13Img

namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

theorem sq169 : sq (169 : ℚ) = sq 1 := by
  rw [show (169 : ℚ) = 1 * 13 ^ 2 by norm_num, sq_scale 1 13 one_ne_zero (by norm_num)]
theorem sqm169 : sq (-169 : ℚ) = sq (-1) := by
  rw [show (-169 : ℚ) = -1 * 13 ^ 2 by norm_num, sq_scale (-1) 13 (by norm_num) (by norm_num)]
theorem sq338 : sq (338 : ℚ) = sq 2 := by
  rw [show (338 : ℚ) = 2 * 13 ^ 2 by norm_num, sq_scale 2 13 (by norm_num) (by norm_num)]
theorem sqm338 : sq (-338 : ℚ) = sq (-2) := by
  rw [show (-338 : ℚ) = -2 * 13 ^ 2 by norm_num, sq_scale (-2) 13 (by norm_num) (by norm_num)]

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 1, sq 13), (sq 1, sq 26), (sq 13, sq 1), (sq 13, sq 2), (sq 13, sq 13), (sq 13, sq 26),
   (sq (-1), sq (-1)), (sq (-1), sq (-2)), (sq (-1), sq (-13)), (sq (-1), sq (-26)),
   (sq (-13), sq (-1)), (sq (-13), sq (-2)), (sq (-13), sq (-13)), (sq (-13), sq (-26))].toFinset

theorem S_card : S.card ≤ 15 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

theorem div169 (g : ℤ) (hg : g ∣ 169) : g = 1 ∨ g = -1 ∨ g = 13 ∨ g = -13 ∨ g = 169 ∨ g = -169 := by
  have hb : g.natAbs ≤ 169 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -169 ≤ g := by omega
  have h2 : g ≤ 169 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

theorem div338 (g : ℤ) (hg : g ∣ 338) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 ∨ g = 13 ∨ g = -13 ∨ g = 26 ∨
    g = -26 ∨ g = 169 ∨ g = -169 ∨ g = 338 ∨ g = -338 := by
  have hb : g.natAbs ≤ 338 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -338 ≤ g := by omega
  have h2 : g ≤ 338 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 4000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 169 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 13)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx13 : x ≠ 13 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hprod : 0 ≤ x * (x - 13) * (x + 13) := by nlinarith [sq_nonneg y]
  have hA : 0 < x → 0 < x - 13 := by
    intro hx; by_contra hc; push_neg at hc
    have : x - 13 < 0 := lt_of_le_of_ne hc (sub_ne_zero.2 hx13)
    have h1 : x * (x - 13) < 0 := mul_neg_of_pos_of_neg hx this
    have h2 : x * (x - 13) * (x + 13) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  have hB : 0 < x - 13 → 0 < x := by intro h; linarith
  obtain ⟨g1, hg1, r1, hr1, hx1⟩ := E13Img.first_coord x y he hy
  obtain ⟨g2, hg2, r2, hr2, hx2⟩ := E13Img.second_coord x y he hy
  have p1 : 0 < r1 ^ 2 := by positivity
  have p2 : 0 < r2 ^ 2 := by positivity
  have g10 : (g1 : ℚ) ≠ 0 := by
    have : g1 ≠ 0 := by rintro rfl; norm_num at hg1
    exact_mod_cast this
  have g20 : (g2 : ℚ) ≠ 0 := by
    have : g2 ≠ 0 := by rintro rfl; norm_num at hg2
    exact_mod_cast this
  rw [hx2, hx1, sq_scale _ _ g10 hr1, sq_scale _ _ g20 hr2]
  rcases div169 g1 hg1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases div338 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  push_cast at hx1 hx2 ⊢ <;>
  first
  | (simp only [sq169, sqm169, sq338, sqm338, S]; simp; done)
  | (exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith)
  | (exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith)
  | (exfalso; exact no_rat_conic r1 r2 (by linarith))
  | (exfalso; exact no_rat_conic (13 * r1) r2 (by linarith))
  | (exfalso; exact no_rat_conic r1 (13 * r2) (by linarith))
  | (exfalso; exact no_rat_conic (13 * r1) (13 * r2) (by linarith))

end E13D



/- COWBOY R7: GAP B2 CLOSED - δ is a homomorphism on ALL of E13(ℚ), ker δ = 2E, image ⊆ S (15),
hence |E13/2E13| ≤ 15, rank ≤ 1, rank = 1. -/
namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem G_two (w : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) : w * w = 1 := by
  induction w using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, by simp [pow_two]⟩

theorem Q2_two (z : Q2) : z + z = 0 := G_two (Additive.toMul z)

theorem Q2P_two (z : Q2 × Q2) : z + z = 0 := Prod.ext (Q2_two _) (Q2_two _)

theorem sq_zero_imp (q : ℚ) (hq : q ≠ 0) (h : sq q = 0) : ∃ r : ℚ, r ≠ 0 ∧ q = r ^ 2 := by
  unfold sq at h
  rw [dif_neg hq] at h
  have h1 : (QuotientGroup.mk (Units.mk0 q hq) : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) = 1 := h
  rw [QuotientGroup.eq_one_iff] at h1
  obtain ⟨u, hu⟩ := h1
  refine ⟨(u : ℚ), u.ne_zero, ?_⟩
  have := congrArg Units.val hu
  simp at this
  rw [← this]

theorem sq_neg_ne (q : ℚ) (hq : q < 0) : sq q ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp q hq.ne h
  nlinarith [sq_nonneg r]

theorem sq_five_ne : sq (13 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 13 (by norm_num) h
  exact five_not_square r hr.symm

/-- the product rule on explicit nonzero numerals -/
theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E13R.E.negY x 0 = 0 := by simp [E13R.E, Affine.negY]

/-- addition of two points with y = 0 and different x: the third 2-torsion point (x3 = -x1-x2). -/
theorem add_tors (x1 x2 : ℚ) (h1 : E13R.E.Nonsingular x1 0) (h2 : E13R.E.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-169) else sq (-x1 - x2),
       if -x1 - x2 = 13 then sq 338 else sq (-x1 - x2 - 13)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E13R.E.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E13R.E.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E13R.E.addX x1 x2 (E13R.E.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E13R.E]
  rw [hX]

end E13D


/- COWBOY R8: δ is a homomorphism on all of E13(ℚ); ker = 2E; image ⊆ S; GAP B2 CLOSED. -/
namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E13R.E.Nonsingular x 0) : x = 0 ∨ x = 13 ∨ x = -13 := by
  have he := E13R.eqn h
  have : x * (x - 13) * (x + 13) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x013 (x y : ℚ) (h : E13R.E.Nonsingular x y) (hx : x = 0 ∨ x = 13) : y = 0 := by
  have he := E13R.eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E13R.E.Nonsingular x1 y1) (h2 : E13R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a13 : x1 ≠ 13) (b0 : x2 ≠ 0) (b13 : x2 ≠ 13) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E13R.eqn h1
    have e2 := E13R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E13R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a13).symm
      · exact δ_double x1 y2 h1 hy0 a0 a13
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E13R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E13R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a13
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a13 b0 b13

theorem δ_add_P_T13 (x y : ℚ) (h : E13R.E.Nonsingular x y) (h13 : E13R.E.Nonsingular 13 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a13 : x ≠ 13) :
    δfun (.some x y h + .some 13 0 h13) = δfun (.some x y h) + δfun (.some 13 0 h13) := by
  have he := E13R.eqn h
  have am13 : x ≠ -13 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d13 : x - 13 ≠ 0 := sub_ne_zero.2 a13
  have p13 : x + 13 ≠ 0 := by intro h'; apply am13; linarith
  have hxy : ¬(x = 13 ∧ y = E13R.E.negY 13 0) := fun h' => a13 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E13R.E.slope x 13 y 0 = (y - 0) / (x - 13) := Affine.slope_of_X_ne a13
  have hX : E13R.E.addX x 13 (E13R.E.slope x 13 y 0) = 13 * (x + 13) / (x - 13) := by
    rw [Affine.addX, hl]; simp [E13R.E]
    rw [div_pow, eq_div_iff d13]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 13) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 13)) * he
  rw [hX]
  have c0 : 13 * (x + 13) / (x - 13) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p13) d13
  have c13' : 13 * (x + 13) / (x - 13) - 13 = 338 / (x - 13) := by field_simp; ring
  have c13 : 13 * (x + 13) / (x - 13) ≠ 13 := by
    intro hc; have : 338 / (x - 13) = 0 := by rw [← c13', hc]; ring
    exact (div_ne_zero (by norm_num) d13) this
  rw [if_neg c0, if_neg c13, if_neg a0, if_neg a13, if_neg (by norm_num : (13 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c13']
  refine Prod.ext (sq_chord x 13 _ (13 * y / (x - 13)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 13) 338 _ 338 d13 (by norm_num) (div_ne_zero (by norm_num) d13) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-169 * (x - 13)) * he
    | linear_combination (-169) * he
  · field_simp

theorem δ_add_T0 (P : E13R.E.Point) (h0 : E13R.E.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x013 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx13 : x = 13
  · subst hx13
    have := y_of_x013 13 y h (Or.inr rfl); subst this
    rw [add_tors 13 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-13) = sq 13 + sq (-169)
      rw [sqm 13 (-169) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-13) _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-26) = sq 338 + sq (-13)
      rw [sqm 338 (-13) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-26) _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -13 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    subst hm13
    rw [add_tors (-13) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq 13 = sq (-13) + sq (-169)
      rw [sqm (-13) (-169) (by norm_num) (by norm_num)]
      exact (sq_eq_of 13 _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 338 = sq (-26) + sq (-13)
      rw [sqm (-26) (-13) (by norm_num) (by norm_num)]
      exact (sq_eq_of 338 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx13

theorem δ_add_T13 (P : E13R.E.Point) (h13 : E13R.E.Nonsingular 13 0) :
    δfun (P + .some 13 0 h13) = δfun P + δfun (.some 13 0 h13) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x013 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 13 h h13 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-13) = sq (-169) + sq 13
      rw [sqm (-169) 13 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-13) _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-26) = sq (-13) + sq 338
      rw [sqm (-13) 338 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-26) _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx13 : x = 13
  · subst hx13
    have := y_of_x013 13 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 13).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -13 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    subst hm13
    rw [add_tors (-13) 13 h h13 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-169) = sq (-13) + sq 13
      rw [sqm (-13) 13 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-169) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-13) = sq (-26) + sq 338
      rw [sqm (-26) 338 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-13) _ 26 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T13 x y h h13 hy hx0 hx13

theorem δ_add_all (P Q : E13R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x013 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b13 : x2 = 13
  · subst b13; have := y_of_x013 13 y2 h2 (Or.inr rfl); subst this; exact δ_add_T13 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x013 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a13 : x1 = 13
  · subst a13; have := y_of_x013 13 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T13, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a13 b0 b13

noncomputable def δh : E13R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E13R.E.Point) 2).range := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hP
    change δfun P = 0 at hP
    rcases P with _ | @⟨x, y, h⟩
    · exact ⟨0, by rw [zsmulAddGroupHom_apply, zsmul_zero]; rfl⟩
    rw [δfun_some] at hP
    have h1 := congrArg Prod.fst hP
    have h2 := congrArg Prod.snd hP
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    by_cases hx0 : x = 0
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-169) (by norm_num))
    by_cases hx13 : x = 13
    · rw [if_neg hx0, hx13] at h1; exact absurd h1 sq_five_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx13] at h2
    by_cases hy : y = 0
    · subst hy
      have hm13 : x = -13 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
      rw [hm13] at h1; exact absurd h1 (sq_neg_ne (-13) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 13) (sub_ne_zero.2 hx13) h2
    have he := E13R.eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 13 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := E13R.halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E13R.E.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]; norm_num; rw [sqm169]; simp [S]
  by_cases hx13 : x = 13
  · rw [if_neg hx0, if_pos hx13, hx13, sq338]; simp [S]
  rw [if_neg hx0, if_neg hx13]
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -13 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    rw [hm13]; norm_num; simp [S]
  exact image_generic x y (by have := E13R.eqn h; linear_combination this) hy

end E13D

theorem E13_descent_bound15_E :
    Nat.card (E13R.E.Point ⧸ (zsmulAddGroupHom (α := E13R.E.Point) 2).range) ≤ 15 :=
  (card_quot_two_le_of_descent E13D.δh E13D.δh_ker E13D.S E13D.δh_img).trans E13D.S_card

/-- the goal, stated on the literal curve y^2 = x^3 - 169x. -/
theorem E13_descent_bound15 :
    Nat.card ((⟨0,0,0,-169,0⟩ : WeierstrassCurve ℚ).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (⟨0,0,0,-169,0⟩ : WeierstrassCurve ℚ).toAffine.Point) 2).range) ≤ 15 :=
  E13_descent_bound15_E

#print axioms E13_descent_bound15
#print axioms E13_descent_bound15_E


/-- THE GAP for E13, shrunk to the analytic half: theta kernel facts + numeric head/tail certificate.
    (2-torsion: En_two_torsion; point: EnR.En_point_of_y_ne; descent: E13_descent_bound15 - all CLEAN.) -/
theorem E13_kernel_cert (W : WeierstrassCurve ℚ) (hW : W = ⟨0, 0, 0, -169, 0⟩) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ) (K : ℕ) (lo T : ℝ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) ∧
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) ∧
      (∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo := by
  sorry

/-- WEAK BSD FOR E13 (y² = x³ − 169x), reduced EXACTLY to E13_kernel_cert. -/
theorem E13_weakBSD7 (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (hW : W = ⟨0, 0, 0, -169, 0⟩) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hW' : W = ⟨0, 0, 0, -(((13 : ℕ) : ℚ) ^ 2), 0⟩ := by rw [hW]; norm_num
  have hn0 : (((13 : ℕ) : ℚ)) ≠ 0 := by norm_num
  have hv : padicValRat 2 (((13 : ℕ) : ℚ)) = 0 := by
    rw [padicValRat.of_nat]; simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 13 by norm_num)]
  obtain ⟨T2, hT, ht⟩ := En_two_torsion W _ hn0 hW'
  have h0 : W.toAffine.Nonsingular (-36 / 25) (1938 / 125) := by
    subst hW
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  obtain ⟨Pt, hPt⟩ := EnR.En_point_of_y_ne W _ hW' hn0 hv _ _ h0 (by norm_num)
  have hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15 := by
    subst hW; exact E13_descent_bound15
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, hhead,
    htail, hlt⟩ := E13_kernel_cert W hW
  exact weakBSD_of_kernel_point W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch K lo T hhead htail hlt
    T2 hT ht hq Pt hPt

#print axioms E13_weakBSD7
