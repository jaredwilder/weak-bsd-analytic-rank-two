import FormalConjectures.Millennium.BSD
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
#check @HasSum.nat_add_neg_add_one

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
#check @AnalyticAt.meromorphicOrderAt_eq
#check @Complex.differentiable_one_div_Gamma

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

#print axioms E32_weakBSD_of_analytic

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

#print axioms E32_weakBSD_of_normalization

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

#print axioms E32_weakBSD_of_matching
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

#print axioms E32_weakBSD_of_two_walls

/- /solve#3 step 8 (/thinkbigger): the close stated on the PEER'S curve object ⟨0,0,0,-1,0⟩, so its wall-(A)
   assembly snaps straight in. -/
theorem E32R_LFunction_eq :
    E32R.E.LFunction = (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction := rfl

theorem E32_weakBSD_of_two_walls' (c : ℂ)
    (hA : ∀ n : ℕ, (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction n = hc n)
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_two_walls c (fun n => by rw [E32R_LFunction_eq]; exact hA n) hB

#print axioms E32_weakBSD_of_two_walls'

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

#print axioms WeierstrassCurve.LFunction_isMultiplicative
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

#print axioms E32_weakBSD_close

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

#print axioms E32_weakBSD_close_odd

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

#print axioms E32_weakBSD_close4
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

#print axioms hc_inert_step
#print axioms hc_inert_pow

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

#print axioms fiber_tsum

/- /solve#3 step 2 (/thinkbigger): the normalized lattice sum IS the Hecke Dirichlet series. -/
theorem lseries_hc_eq {s : ℂ} (hs : Summable (latF s)) :
    LSeries (fun m => (hc m : ℂ)) s = ∑' ab, latF s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [fiber_tsum] at h
  exact h.tsum_eq

#print axioms lseries_hc_eq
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

#print axioms E32_hB

/- /solve run 6 step 18 (/thinkbigger): THE CLOSE WITH THE ANALYTIC WALL DISCHARGED.
WeakBSD E32 now rests only on the hc arithmetic at odd primes. -/
theorem E32_weakBSD_close5 (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_close4 (Complex.log ((Real.pi / 16 : ℝ) : ℂ)) hm hprime hrec (fun s hs => E32_hB hs)

#print axioms E32_weakBSD_close5

/-! /solve#2 step 19 (/kbk rapid r1): the normalization engine on Mathlib's GaussianInt (ℤ[i] = Zsqrtd (-1)). -/
#check @GaussianInt
#check @Zsqrtd.norm_mul
#check @Zsqrtd.norm_def
#check @GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime
#check (inferInstance : EuclideanDomain GaussianInt)
#check (inferInstance : UniqueFactorizationMonoid GaussianInt)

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

#print axioms hc_eq_gauss
#print axioms gaussS_spec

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

#print axioms normdG_unit_eq_one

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

#print axioms dvd_of_dvd_mul_coprime_norm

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

#print axioms mul_injective_normd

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

#print axioms star_mem_gaussS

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

#print axioms gaussS_prime_unique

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

#print axioms hc_prime_eq_two_re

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

#print axioms two_sq_odd_eq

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

#print axioms normdG_div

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

#print axioms gaussS_ppow_form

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

#print axioms hc_ppow_split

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

#print axioms hc_split_rec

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

#print axioms exists_gaussS_split
#print axioms sum_im_gaussS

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

#print axioms hc_mul_of_split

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

#print axioms gaussS_split

/- /solve#4 step 11b: THE HECKE COEFFICIENT IS MULTIPLICATIVE. -/
theorem hc_mul {m n : ℕ} (hmn : Nat.Coprime m n) : hc (m * n) = hc m * hc n :=
  hc_mul_of_split hmn (gaussS_split m n hmn)

def hcM : ArithmeticFunction ℤ := ⟨fun n => hc n, hc_even (by decide)⟩

theorem hcM_isMultiplicative : hcM.IsMultiplicative := by
  refine ⟨by show hc 1 = 1; exact hc_one, fun {m n} hmn => ?_⟩
  show hc (m * n) = hc m * hc n
  exact hc_mul hmn

#print axioms hcM_isMultiplicative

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

#print axioms hm6
#print axioms hrec6
#print axioms E32_weakBSD_of_hprime
/-! /solve step 13 (/kbk rapid r1): #{(x,y) ∈ F_p² : y² = x³ - x} = p for every prime p ≡ 3 mod 4
(so #E32(F_p) = p + 1 and a_p = 0, matching heckeCoeff_eq_zero_of_mod_four). -/
open Finset

#check @quadraticChar_card_sqrts
#check @quadraticChar_neg_one
#check @ZMod.χ₄_nat_three_mod_four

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
#check @ZMod.exists_sq_eq_neg_one_iff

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

#print axioms hc_split_from_jacobsthal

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

#print axioms hc_split_prime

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

#print axioms E32_weakBSD_of_count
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

#print axioms E32_ap_formula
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

#print axioms card_point_map_ringEquiv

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

#print axioms card_point_eq_zmod

/- /solve run 7 step 2 (/thinkbigger): the reduction count at every prime p >= 5 is the ZMod p count + 1. -/
open WeierstrassCurve IsDedekindDomain in
theorem E32_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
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
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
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
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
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

#print axioms E32_red_count_ge5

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

#print axioms WeierstrassCurve.valuation_r_le_one_E32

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

#print axioms card_point_minimal_reduction_E32

/- /solve#4 step 20: THE REDUCTION COUNT AT EVERY ODD PRIME (p = 3 included, via the E32 join), and the CLOSE. -/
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
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc4 : (W'.baseChange K).a₄ = -1 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_E32 R W' hc1 hc2 hc3 hc4 hc6 hW hv2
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

#print axioms E32_red_count_odd

/-- **WEAK BSD FOR y² = x³ - x**, unconditional. -/
theorem E32_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  apply E32_weakBSD_of_count
  intro p hpF hp2
  have hap := E32_ap_formula p hpF.out hp2
  simp only at hap
  rw [hap]
  have hc := E32_red_count_odd p hp2
  simp only at hc
  rw [hc]
  push_cast
  ring

#print axioms E32_weakBSD

/-- /solve#5 step 5 (/jspace): coefficients decide everything - any E' whose a_n agree with E32's
at every n, and with E32's rank, satisfies WeakBSD. -/
theorem weakBSD_E32_of_coeff (E' : WeierstrassCurve.Affine ℚ)
    (hc : E32R.E.LFunction = E'.LFunction)
    (hr : Module.finrank ℤ E32R.E.Point = Module.finrank ℤ E'.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' := by
  have hL : E32R.E.LSeries = E'.LSeries := by
    first
    | (unfold WeierstrassCurve.Affine.LSeries; rw [hc])
    | (simp only [WeierstrassCurve.Affine.LSeries, hc])
    | (show LSeries _ = LSeries _; rw [hc])
  obtain ⟨L, ⟨hm, hs⟩, ho⟩ := E32_weakBSD
  exact ⟨L, ⟨hm, fun s hs' => (hs s hs').trans (by rw [hL])⟩, by rw [ho, hr]⟩

#print axioms weakBSD_E32_of_coeff
/-! /solve#5 step 10 (/thinkbigger): the L-function of ANY curve over ANY number field is a function of
its local minimal models alone - the universal model-invariance reduction. -/
open IsDedekindDomain

theorem localEulerFactor_congr_minimal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W W' : WeierstrassCurve K)
    (h : WeierstrassCurve.minimal R W = WeierstrassCurve.minimal R W') :
    WeierstrassCurve.localEulerFactor R W = WeierstrassCurve.localEulerFactor R W' := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    WeierstrassCurve.localPolynomial
  congr!

theorem LFunction_congr_minimal {K : Type*} [Field K] [NumberField K] (W W' : WeierstrassCurve K)
    (h : ∀ p : HeightOneSpectrum (NumberField.RingOfIntegers K),
      WeierstrassCurve.minimal (p.adicCompletionIntegers K) (W.baseChange (p.adicCompletion K)) =
      WeierstrassCurve.minimal (p.adicCompletionIntegers K) (W'.baseChange (p.adicCompletion K))) :
    W.LFunction = W'.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  exact localEulerFactor_congr_minimal _ _ _ (h p)

#print axioms LFunction_congr_minimal

/-- /solve#5 step 12 (/thinkbigger): the E32 close spreads to EVERY curve over Q whose local minimal
models agree with E32's at every place and whose rank matches - no L-function analysis left. -/
theorem weakBSD_E32_of_minimal (E' : WeierstrassCurve.Affine ℚ)
    (h : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E32R.E.baseChange (p.adicCompletion ℚ)) =
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E'.baseChange (p.adicCompletion ℚ)))
    (hr : Module.finrank ℤ E32R.E.Point = Module.finrank ℤ E'.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' :=
  weakBSD_E32_of_coeff E' (LFunction_congr_minimal _ _ h) hr

#print axioms weakBSD_E32_of_minimal
section TwistPart
open ArithmeticFunction

/-! /solve#2 step 2: W2(b) GENERAL. A twist of a multiplicative coefficient sequence is decided on prime
powers: if b(p^k) = χ(p)^k · a(p^k) for every prime power, then b(n) = χ(n) · a(n) for every n. With
twist_charsum (a_p level) and the Hecke recursion this gives the full L-series coefficient match for every E_n. -/

theorem twist_of_prime_powers {R : Type*} [CommRing R] {a b : ArithmeticFunction R} (χ : ℕ →* R)
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative)
    (hpp : ∀ p k : ℕ, p.Prime → b (p ^ k) = χ p ^ k * a (p ^ k)) (n : ℕ) (hn : n ≠ 0) :
    b n = χ n * a n := by
  set c : ArithmeticFunction R := ⟨fun m => if m = 0 then 0 else χ m * a m, by simp⟩ with hc
  have hcm : c.IsMultiplicative := by
    refine ⟨by simp [c, ha.map_one], fun {m n} hmn => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [c]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c]
    simp [c, Nat.mul_ne_zero hm.ne' hn.ne', hm.ne', hn.ne', ha.map_mul_of_coprime hmn]
    ring
  have heq : b = c := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers b hb c hcm]
    intro p k hp
    simp only [c, coe_mk, pow_ne_zero k hp.ne_zero, if_false, map_pow]
    exact hpp p k hp
  rw [heq]
  simp [c, hn]

/-! /solve#2 step 3: THE PRIME-POWER TWIST STEP. Two sequences obeying the same Hecke recursion
u(k+2) = a_p·u(k+1) - p·u(k) and v(k+2) = (e·a_p)·v(k+1) - p·v(k) with u 0 = v 0 = 1, u 1 = a_p, v 1 = e·a_p
and e² = 1 satisfy v k = e^k · u k for every k. Feeds twist_of_prime_powers (t3_r27) from twist_charsum (t3_r12). -/

theorem hecke_twist {R : Type*} [CommRing R] (ap p e : R) (he : e * e = 1) (u v : ℕ → R)
    (hu0 : u 0 = 1) (hu1 : u 1 = ap) (hu : ∀ k, u (k + 2) = ap * u (k + 1) - p * u k)
    (hv0 : v 0 = 1) (hv1 : v 1 = e * ap) (hv : ∀ k, v (k + 2) = (e * ap) * v (k + 1) - p * v k) :
    ∀ k, v k = e ^ k * u k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [hu0, hv0]
    | 1 => simp [hu1, hv1]
    | k + 2 =>
      rw [hv, hu, ih (k + 1) (by omega), ih k (by omega)]
      have he2 : e ^ (k + 2) = e ^ k * (e * e) := by ring
      have he1 : e ^ (k + 1) = e ^ k * e := by ring
      rw [he2, he1, he]
      ring_nf
      rw [show e ^ 2 = e * e by ring, he]
      ring

/-- /solve#2 step 4: THE COEFFICIENT TWIST, COMPOSED. Multiplicative a, b with b(p^k) given at bad primes as
χ(p)^k a(p^k), and at good primes both obeying the Hecke recursion with traces a_p and χ(p) a_p (χ(p)² = 1):
then b = χ · a everywhere. Feeds the E_n = twist-of-32a coefficient match from point counts. -/
theorem twist_of_hecke {R : Type*} [CommRing R] {a b : ArithmeticFunction R} (χ : ℕ →* R)
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (good : ℕ → Prop) (q : ℕ → R)
    (hsq : ∀ p, p.Prime → good p → χ p * χ p = 1)
    (hag : ∀ p k, p.Prime → good p → a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - q p * a (p ^ k))
    (hbg : ∀ p k, p.Prime → good p → b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - q p * b (p ^ k))
    (hp1 : ∀ p, p.Prime → good p → b p = χ p * a p)
    (hbad : ∀ p k, p.Prime → ¬ good p → b (p ^ k) = χ p ^ k * a (p ^ k))
    (n : ℕ) (hn : n ≠ 0) : b n = χ n * a n := by
  refine twist_of_prime_powers χ ha hb (fun p k hp => ?_) n hn
  by_cases hg : good p
  · have := hecke_twist (a p) (q p) (χ p) (hsq p hp hg) (fun k => a (p ^ k)) (fun k => b (p ^ k))
      (by simp [ha.map_one]) (by simp) (fun k => hag p k hp hg)
      (by simp [hb.map_one]) (by simp [hp1 p hp hg]) (fun k => by rw [hbg p k hp hg, hp1 p hp hg]) k
    exact this
  · exact hbad p k hp hg
end TwistPart

/-- /solve#2 step 6: THE TWIST ON MATHLIB'S LFunction. For any two curves E, E' over ℚ and any ±1 character χ:
if both LFunctions obey the Hecke recursion at good primes with E.LFunction p = χ p · E'.LFunction p there, and
the bad prime powers twist correctly, then E.LFunction n = χ n · E'.LFunction n for every n ≠ 0.
(Multiplicativity is the peers' WeierstrassCurve.LFunction_isMultiplicative.) -/
theorem LFunction_twist (E E' : WeierstrassCurve ℚ) (χ : ℕ →* ℤ) (good : ℕ → Prop) (q : ℕ → ℤ)
    (hsq : ∀ p, p.Prime → good p → χ p * χ p = 1)
    (hrec : ∀ p k, p.Prime → good p →
      E'.LFunction (p ^ (k + 2)) = E'.LFunction p * E'.LFunction (p ^ (k + 1)) - q p * E'.LFunction (p ^ k))
    (hrec' : ∀ p k, p.Prime → good p →
      E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) - q p * E.LFunction (p ^ k))
    (hp1 : ∀ p, p.Prime → good p → E.LFunction p = χ p * E'.LFunction p)
    (hbad : ∀ p k, p.Prime → ¬ good p → E.LFunction (p ^ k) = χ p ^ k * E'.LFunction (p ^ k))
    (n : ℕ) (hn : n ≠ 0) : E.LFunction n = χ n * E'.LFunction n :=
  twist_of_hecke χ (WeierstrassCurve.LFunction_isMultiplicative E')
    (WeierstrassCurve.LFunction_isMultiplicative E) good q hsq hrec hrec' hp1 hbad n hn

/-! /solve#2 step 7 kbk r1: E_5 : y² = x³ - 25x, the Hecke recursion of its Mathlib LFunction at every
prime p ∤ 10 (Δ = 10⁶), cloned from the peers' E32 pattern. -/
section E5part
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

def E5Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -25, 0⟩

theorem E5Q_Δ : E5Q.Δ = 1000000 := by
  simp [E5Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance E5_isIntegral (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (E5Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -25, 0⟩, by
    ext <;> simp [E5Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;>
      first | rfl | norm_cast | (push_cast; rfl) | simp⟩⟩

theorem E5_good_at (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (h5 : ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hD : ((1000000 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases v.isPrime.mem_or_mem this with h' | h'
    · exact h2 (v.isPrime.mem_of_pow_mem 6 h')
    · exact h5 (v.isPrime.mem_of_pow_mem 6 h')
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E5Q_Δ, map_ofNat]
    have := dvr_val_unit v hD
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

theorem E5_LFunction_rec (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (k : ℕ) :
    E5Q.LFunction (p ^ (k + 2)) =
      E5Q.LFunction p * E5Q.LFunction (p ^ (k + 1)) - (p : ℤ) * E5Q.LFunction (p ^ k) := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have := WeierstrassCurve.LFunction_rec_of_good E5Q v
    (E5_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 5 (by norm_num) (Ne.symm h5))) k
  simpa only [hpv] using this
end E5part

/-! /solve#2 step 8: E_5 ADDITIVE AT 2. v₂(Δ) = v₂(10⁶) = 6 and v₂(c₄) = v₂(1200) = 4, the exact E32 pattern,
so Mathlib's local factor is 1 and E5Q.LFunction (2^k) = 0 for k ≥ 1. -/
section E5two
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem E5Q_c₄ : E5Q.c₄ = 1200 := by
  simp [E5Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem E5_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (2 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h2 := dvr_val_two v hv
  have h5 := hu 15625 (by decide)
  have h75 := hu 75 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E5Q_Δ, E5Q_c₄, map_ofNat]
  constructor
  · rw [show (1000000 : v.adicCompletion ℚ) = 2 ^ 6 * ((15625 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h5, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (1200 : v.adicCompletion ℚ) = 2 ^ 4 * ((75 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h75, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem E5_localEulerFactor_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (k : ℕ) (hk : 1 ≤ k) :
    (E5Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_hasGoodReduction_minimal _ _ (E5_vals_at_two v hv).1)
    (not_hasMultiplicativeReduction_minimal _ _ (E5_vals_at_two v hv).1 (E5_vals_at_two v hv).2)
    (fun h => not_hasMultiplicativeReduction_minimal _ _ (E5_vals_at_two v hv).1 (E5_vals_at_two v hv).2
      h.toHasMultiplicativeReduction)
    (by rw [card_residueField_adicCompletionIntegers_rat]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

theorem E5_LFunction_two_pow (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    E5Q.LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := E5_localEulerFactor_two v hv k hk
    rwa [hcard v, hp2] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E5Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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

theorem E5_LFunction_ppow_two (k : ℕ) (hk : 1 ≤ k) : E5Q.LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact E5_LFunction_two_pow v hv hp2 k hk
end E5two

/-! /solve#2 step 8b: NOT MULTIPLICATIVE WHEN v(c₄) = exp(-2), for ANY Weierstrass curve over a ℚ-completion:
a unit c₄' = u⁻⁴c₄ would need v(u⁻¹)⁴ = exp 2, impossible (4 ∤ 2). Closes E_5 additive at 5. -/
section E5five
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem no_unit_c4_of_val_two {K : Type*} [Field K] (val : Valuation K ℤᵐ⁰) (W : WeierstrassCurve K)
    (hc : val W.c₄ = exp (-2 : ℤ)) (C : WeierstrassCurve.VariableChange K)
    (hc' : val (C • W).c₄ = 1) : False := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  set x := val (C.u⁻¹ : Kˣ)
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hc'; simp at hc'
  have hx : exp (log x) = x := WithZero.exp_log hx0
  rw [← hx, ← WithZero.exp_nsmul, ← WithZero.exp_add] at hc'
  have := WithZero.exp_injective (hc'.trans WithZero.exp_zero.symm)
  simp only [nsmul_eq_mul, smul_eq_mul] at this
  push_cast at this
  omega

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem not_mult_minimal_of_c4_two (W : WeierstrassCurve (v.adicCompletion ℚ))
    [WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) W]
    (hc : HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ)) W.c₄
      = exp (-2 : ℤ)) :
    ¬ (W.minimal (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) := by
  intro h
  exact no_unit_c4_of_val_two _ W hc _ h.multiplicativeReduction

theorem E5_vals_at_five (hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = exp (-1 : ℤ)) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (5 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h64 := hu 64 (by decide)
  have h48 := hu 48 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E5Q_Δ, E5Q_c₄, map_ofNat]
  constructor
  · rw [show (1000000 : v.adicCompletion ℚ) = 5 ^ 6 * ((64 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h5, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (1200 : v.adicCompletion ℚ) = 5 ^ 2 * ((48 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h5, h48, mul_one, ← WithZero.exp_nsmul]; norm_num
end E5five

/-! /solve#2 step 7: THE FROZEN W2(b) TARGET for E_5. Mathlib's LFunction of y² = x³ - 25x is the χ₅-twist of
the LFunction of y² = x³ - x (32a). Recursions + multiplicativity + twist machinery are wired; the two
remaining inputs (point-count twist at good p, bad primes 2 and 5) are the named sorries. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

noncomputable def χ5 : ℕ →* ℤ :=
  (quadraticChar (ZMod 5)).toMonoidHom.comp (Nat.castRingHom (ZMod 5)).toMonoidHom

theorem χ5_sq (p : ℕ) (h5 : p ≠ 5) (hp : p.Prime) : χ5 p * χ5 p = 1 := by
  have hne : ((p : ℕ) : ZMod 5) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h).symm
  change quadraticChar (ZMod 5) (p : ZMod 5) * quadraticChar (ZMod 5) (p : ZMod 5) = 1
  rw [← sq]; exact quadraticChar_sq_one hne

/-- GAP (W2(b) inputs): the point-count twist at good primes. -/
theorem E5_ap_twist (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    E5Q.LFunction p = χ5 p * E32Q.LFunction p := by
  sorry

/-- GAP (W2(b) inputs): the bad primes 2 and 5. -/
theorem E5_bad_twist (p k : ℕ) (hp : p.Prime) (hbad : ¬ (p ≠ 2 ∧ p ≠ 5)) :
    E5Q.LFunction (p ^ k) = χ5 p ^ k * E32Q.LFunction (p ^ k) := by
  sorry

/-- THE COEFFICIENT MATCH for E_5, wired end to end (OPEN only at the two named inputs above). -/
theorem E5_coeff_match (n : ℕ) (hn : n ≠ 0) : E5Q.LFunction n = χ5 n * E32Q.LFunction n :=
  LFunction_twist E5Q E32Q χ5 (fun p => p ≠ 2 ∧ p ≠ 5) (fun p => (p : ℤ))
    (fun p hp hg => χ5_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E5_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E5_ap_twist p hp hg.1 hg.2)
    (fun p k hp hb => E5_bad_twist p k hp hb) n hn

/-! /solve#2 step 9: E_5 ADDITIVE AT 5 and the bad-prime twist, sorry-free. -/
section E5fiveB
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_five (hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 5) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((5 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((5 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((5 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((5 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

theorem E5_LFunction_five_pow (hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp5 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 5) (k : ℕ) (hk : 1 ≤ k) :
    E5Q.LFunction (5 ^ k) = 0 := by
  have hvals := E5_vals_at_five v hv (dvr_val_five v hv)
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : (E5Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  have h5p : Nat.Prime 5 := by norm_num
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 h5p v ?ht k]
  · rwa [hcard v, hp5] at hloc
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E5Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) (by norm_num : 1 < 5)
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 5 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp h5p).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp5.symm)))

theorem E5_LFunction_ppow_five (k : ℕ) (hk : 1 ≤ k) : E5Q.LFunction (5 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
    (⟨5, by norm_num⟩ : Nat.Primes)
  have hp5 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 5 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp5]; rfl
  exact E5_LFunction_five_pow v hv hp5 k hk
end E5fiveB

/-- W2(b) BAD PRIMES, sorry-free: the twist at 2 and 5 for every power. -/
theorem E5_bad_twist_full (p k : ℕ) (hp : p.Prime) (hbad : ¬ (p ≠ 2 ∧ p ≠ 5)) :
    E5Q.LFunction (p ^ k) = χ5 p ^ k * E32Q.LFunction (p ^ k) := by
  have hp25 : p = 2 ∨ p = 5 := by tauto
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(WeierstrassCurve.LFunction_isMultiplicative E5Q).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one]
  · rcases hp25 with rfl | rfl
    · rw [E5_LFunction_ppow_two k hk, E32_LFunction_ppow_zero k hk, mul_zero]
    · have h5 : χ5 5 = 0 := by
        change quadraticChar (ZMod 5) ((5 : ℕ) : ZMod 5) = 0
        rw [show ((5 : ℕ) : ZMod 5) = 0 by decide]
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [E5_LFunction_ppow_five k hk, h5, zero_pow (by omega), zero_mul]

/- /solve#2 step 10: E_5's a_p as Mathlib's point count, every p ∤ 10. With E32_ap_formula, E5_ap_twist reduces
to the count identity #Ẽ₅(F_p) - p - 1 = χ₅(p)·(#Ẽ₁(F_p) - p - 1) on the minimal reductions. -/
theorem E5_ap_formula (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E5Q.LFunction p = (p : ℤ) + 1 -
      Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E5Q v
    (E5_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 5 (by norm_num) (Ne.symm h5)))
  rw [hpv] at h
  exact h

/-- GAP (final W2(b) input, now a pure point count on Mathlib's minimal reductions). -/
theorem E5_count_twist (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ5 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  sorry

/-- E5_ap_twist from the count identity (proved reduction). -/
theorem E5_ap_twist' (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    E5Q.LFunction p = χ5 p * E32Q.LFunction p := by
  rw [E5_ap_formula p hp h2 h5, E32_ap_formula p hp h2]
  exact E5_count_twist p hp h2 h5

/- /solve#2 step 11: THE FROZEN W2(b) CLOSE for E_5, wired to the sorry-free bad primes and the a_p formula.
Its ONLY open input is E5_count_twist (the minimal-model point count = χ₅ twist of 32a's), whose finite-field
core affine_count_twist is CLEAN (t3_r39). -/
theorem E5_coeff_match_v2 (n : ℕ) (hn : n ≠ 0) : E5Q.LFunction n = χ5 n * E32Q.LFunction n :=
  LFunction_twist E5Q E32Q χ5 (fun p => p ≠ 2 ∧ p ≠ 5) (fun p => (p : ℤ))
    (fun p hp hg => χ5_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E5_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E5_ap_twist' p hp hg.1 hg.2)
    (fun p k hp hb => E5_bad_twist_full p k hp hb) n hn
#print axioms E5_coeff_match_v2
section JacPart

/-! /solve#2 step 11: THE AFFINE COUNT TWIST, for every a and every odd prime p.
#{y² = x³ + a x} = p + Σ χ(x³ + a x)  (general Jacobsthal), and with twist_charsum:
#{y² = x³ - n²x} - p = χ(n)·(#{y² = x³ - x} - p). This is the ZMod-p core of E5_count_twist. -/

theorem card_affine_jacobsthal (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 + a * x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 + a * x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

theorem twist_charsum2 {p : ℕ} [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-n ^ 2) * x) =
      quadraticChar (ZMod p) n * ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 + (-1) * t) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ n hn).symm _ _ (fun x => ?_)
  simp only [Equiv.mulLeft₀_symm_apply]
  set t := n⁻¹ * x with ht
  have hx : x = n * t := by rw [ht, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [hx, show (n * t) ^ 3 + (-n ^ 2) * (n * t) = n ^ 3 * (t ^ 3 + (-1) * t) by ring, map_mul]
  have h3 : quadraticChar (ZMod p) (n ^ 3) = quadraticChar (ZMod p) n := by
    rw [map_pow, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, quadraticChar_sq_one hn, one_mul]
  rw [h3]

/-- THE AFFINE COUNT TWIST: #E_n(F_p)_aff - p = χ(n)·(#E_1(F_p)_aff - p), every odd p ∤ n. -/
theorem affine_count_twist (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ZMod p) (hn : n ≠ 0) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-n ^ 2) * xy.1)).card : ℤ) - p =
      quadraticChar (ZMod p) n *
        (((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1)).card : ℤ) - p) := by
  rw [card_affine_jacobsthal p hp2, card_affine_jacobsthal p hp2, twist_charsum2 n hn]
  ring
end JacPart

/- /solve#2 step 12: E5_count_twist COMPOSED. Three inputs: (1) the minimal-model count bridge for E_5
(clone of E32_red_count_odd, OPEN), (2) affine_count_twist (CLEAN, t3_r39), (3) reciprocity (5/p) = (p/5)
(OPEN, Mathlib legendreSym.quadratic_reciprocity_one_mod_four). -/
section E5count
open Finset

/-- GAP 1: Mathlib's minimal-model count for E_5 = ZMod p affine count + 1, p ∤ 10. -/
theorem E5_red_count (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E5Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(5 : ZMod p) ^ 2) * xy.1).card + 1 := by
  sorry

/-- GAP 2: quadratic reciprocity at 5 (5 ≡ 1 mod 4): χ_p(5) = χ₅(p). -/
theorem chi5_reciprocity (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    quadraticChar (ZMod p) (5 : ZMod p) = χ5 p := by
  have h := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  unfold legendreSym at h
  change quadraticChar (ZMod p) (5 : ZMod p) = quadraticChar (ZMod 5) ((p : ℕ) : ZMod 5)
  have e1 : (((5 : ℕ) : ℤ) : ZMod p) = (5 : ZMod p) := by push_cast; rfl
  have e2 : (((p : ℕ) : ℤ) : ZMod 5) = ((p : ℕ) : ZMod 5) := by push_cast; rfl
  rw [e1, e2] at h
  exact h

theorem E5_count_twist_composed (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    (p : ℤ) + 1 - Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ5 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  intro v
  have h5 := E5_red_count p hp2 hp5
  have h1 := E32_red_count_odd p hp2
  simp only at h5 h1
  rw [h5, h1]
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 this)
  have ht := affine_count_twist p hp2 (5 : ZMod p) h5ne
  rw [← chi5_reciprocity p hp2 hp5]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht
end E5count

/- /solve#2 step 13 kbk r1: E5_red_count for every prime p ∉ {2,3,5}, cloned from E32_red_count_odd onto the
general card_point_minimal_reduction (needs v(3) = 1). -/
section E5red
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem E5_red_count_ge7 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E5Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(5 : ZMod p) ^ 2) * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2n := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h5n := hnot 5 (by norm_num) (Ne.symm hp5)
  have hgood := E5_good_at w h2n h5n
  have hD : ((1000000 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem this with h' | h'
    · exact h2n (w.isPrime.mem_of_pow_mem 6 h')
    · exact h5n (w.isPrime.mem_of_pow_mem 6 h')
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-25 : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = E5Q.baseChange K := by
    ext <;> simp only [W', E5Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-25 : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  have hDp : (1000000 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 * 5 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.Prime.dvd_mul hpF.out).1 this with h' | h'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow h'))
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 (hpF.out.dvd_of_dvd_pow h'))
  have hEΔ : E.Δ = 1000000 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit hDp)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact hDp this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E5Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E5Q_Δ, map_ofNat]
    simpa using dvr_val_unit w hD
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E5Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
end E5red

/- /solve#2 step 14: the r-valuation lemma for EVERY y² = x³ + a₄x with integral a₄ (E32's a₄ = -1 lifted).
With val_le_one_of_cube_add this opens the minimal-model count bridge at p = 3 for E_5 (a₄ = -25) and every E_n. -/
theorem val_le_one_of_cube_add' {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {a r : K} (ha : v a ≤ 1) (h : v (r ^ 3 + a * r) ≤ 1) : v r ≤ 1 := by
  by_contra hr
  push_neg at hr
  have hlt : v (a * r) < v (r ^ 3) := by
    rw [map_mul, map_pow]
    calc v a * v r ≤ v r := mul_le_of_le_one_left' ha
      _ = v r ^ 1 := (pow_one _).symm
      _ < v r ^ 3 := pow_lt_pow_right₀ hr (by norm_num)
  rw [add_comm, Valuation.map_add_eq_of_lt_right v hlt, map_pow] at h
  have : (1 : Γ₀) < v r ^ 3 := one_lt_pow₀ hr (by norm_num)
  exact absurd h (not_le.mpr this)

namespace WeierstrassCurve
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
local notation "v" => valuation K (maximalIdeal R)

theorem valuation_r_le_one_a4 (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha4 : v W.a₄ ≤ 1) (ha6 : W.a₆ = 0)
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.r ≤ 1 := by
  have ht := valuation_t_le_one_E32 R W C ha1 ha3 hu h2
  have key : C.r ^ 3 + W.a₄ * C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by
    rw [variableChange_a₆, ha1, ha2, ha3, ha6]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    have h6 : ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 6 = 1 := by rw [this, one_pow]
    linear_combination (-(C.r ^ 3 + W.a₄ * C.r - C.t ^ 2)) * h6
  apply val_le_one_of_cube_add' v ha4
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, hu, one_pow, one_mul]
    rw [← integralModel_a₆_eq R (C • W)]; exact valuation_le_one _ _
  · rw [map_pow]; exact pow_le_one₀ zero_le' ht
end WeierstrassCurve

/- /solve#2 step 15: THE GAP (minimal-model count bridge at p = 3 for E_5) - chain cloned for EVERY
y² = x³ + a₄x (a₄ integral automatically from IsIntegral), then E5_red_count at every p ∤ 10. -/
section JoinA4
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_integral_variableChange_A4 (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (ha6 : W.a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  have ha4 : HeightOneSpectrum.valuation K (maximalIdeal R) W.a₄ ≤ 1 := by
    rw [← integralModel_a₄_eq R W]; exact HeightOneSpectrum.valuation_le_one _ _
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r
    (valuation_r_le_one_a4 R W C ha1 ha2 ha3 ha4 ha6 hu h2)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one_E32 R W C ha1 ha3 hu h2)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

theorem card_reduction_minimal_eq_A4 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        ((C • (W'⁄K)).reduction R).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W'.map (IsLocalRing.residue R)).toAffine.Equation xy.1 xy.2} := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange_A4 R (W'⁄K) C ha1 ha2 ha3 ha6 hW hCW h2
  rw [reduction_variableChange_eq R W' C']
  exact card_solutions_variableChange _ _

theorem card_point_reduction_minimal_eq_A4 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    card_reduction_minimal_eq_A4 R W' C ha1 ha2 ha3 ha6 hW hCW h2]

theorem card_point_minimal_reduction_A4 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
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
  exact card_point_reduction_minimal_eq_A4 R W' (exists_isMinimal R (W'⁄K)).choose ha1 ha2 ha3 ha6
    hW (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2
end JoinA4

#print axioms card_point_minimal_reduction_A4

/- /solve#2 step 15: E5_red_count at EVERY prime p ∤ 10 (p = 3 included, via card_point_minimal_reduction_A4). -/
section E5redAll
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem E5_red_count_all (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E5Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(5 : ZMod p) ^ 2) * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2n := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h5n := hnot 5 (by norm_num) (Ne.symm hp5)
  have hgood := E5_good_at w h2n h5n
  have hD : ((1000000 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem this with h' | h'
    · exact h2n (w.isPrime.mem_of_pow_mem 6 h')
    · exact h5n (w.isPrime.mem_of_pow_mem 6 h')
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-25 : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = E5Q.baseChange K := by
    ext <;> simp only [W', E5Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-25 : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  have hDp : (1000000 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 * 5 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.Prime.dvd_mul hpF.out).1 this with h' | h'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow h'))
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 (hpF.out.dvd_of_dvd_pow h'))
  have hEΔ : E.Δ = 1000000 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit hDp)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact hDp this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E5Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E5Q_Δ, map_ofNat]
    simpa using dvr_val_unit w hD
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E5Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
end E5redAll

#print axioms E5_red_count_all

/- /solve#2 step 15: W2(b) CLOSE - E_5 = 32a ⊗ χ₅ on every L-coefficient, no sorry in the chain. -/
section W2bFinal
open Finset

theorem E5_count_twist_final (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ5 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  haveI hpF : Fact p.Prime := ⟨hp⟩
  intro v
  have h5 := E5_red_count_all p hp2 hp5
  have h1 := E32_red_count_odd p hp2
  simp only at h5 h1
  rw [h5, h1]
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
  have ht := affine_count_twist p hp2 (5 : ZMod p) h5ne
  rw [← chi5_reciprocity p hp2 hp5]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht

theorem E5_ap_twist_final (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    E5Q.LFunction p = χ5 p * E32Q.LFunction p := by
  rw [E5_ap_formula p hp h2 h5, E32_ap_formula p hp h2]
  exact E5_count_twist_final p hp h2 h5

/-- **W2(b) CLOSED**: every Dirichlet coefficient of L(E₅) is χ₅ times that of L(32a). -/
theorem E5_coeff_match_final (n : ℕ) (hn : n ≠ 0) : E5Q.LFunction n = χ5 n * E32Q.LFunction n :=
  LFunction_twist E5Q E32Q χ5 (fun p => p ≠ 2 ∧ p ≠ 5) (fun p => (p : ℤ))
    (fun p hp hg => χ5_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E5_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E5_ap_twist_final p hp hg.1 hg.2)
    (fun p k hp hb => E5_bad_twist_full p k hp hb) n hn
end W2bFinal

#print axioms E5_coeff_match_final

/- /solve#2 step 16 (/thinkbigger): THE FAMILY. The minimal-model count bridge for EVERY congruent curve
E_n : y² = x³ - n²x at every place where 64n⁶ is a unit (p = 3 included), one theorem for all n. -/
def EnQ (n : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, ((-(n ^ 2) : ℤ) : ℚ), 0⟩

theorem EnQ_Δ (n : ℤ) : (EnQ n).Δ = ((64 * n ^ 6 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

section EnRed
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem En_red_count (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2)
    (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hw : w = (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩)
    [IsIntegral (w.adicCompletionIntegers ℚ) ((EnQ n).baseChange (w.adicCompletion ℚ))]
    (hgood : (((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ))
    (hD : ((64 * n ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    Nat.card ((((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + ((-(n ^ 2) : ℤ) : ZMod p) * xy.1).card + 1 := by
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p := by
    subst hw; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h2n : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro hd
    rw [int_mem_place_iff, hpv] at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (by exact_mod_cast hd))
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-(n ^ 2) : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = (EnQ n).baseChange K := by
    ext <;> simp only [W', EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-(n ^ 2) : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  haveI : (((EnQ n).baseChange K).minimal R).reduction R |>.IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit w hD
  -- residue curve elliptic: its Δ maps to the image of 64n⁶, a unit
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    have hΔR : W'.Δ = ((64 * n ^ 6 : ℤ) : R) := by
      simp [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    have hu : IsUnit W'.Δ := by
      have h1 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (algebraMap R K W'.Δ) = 1 := by
        rw [← WeierstrassCurve.map_Δ]; exact hW
      obtain ⟨u, hu⟩ := exists_unit_lift_of_valuation_eq_one R _ h1
      rw [← IsFractionRing.injective R K hu]; exact u.isUnit
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 ?_
    rw [WeierstrassCurve.map_Δ]; exact hu.map _
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic :=
    inferInstance
  haveI hEell : E.IsElliptic := by rw [← hmapE]; exact hmapell
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card ((((EnQ n).baseChange K).minimal R).reduction R).toAffine.Point =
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
  all_goals (constructor <;> intro h <;> linear_combination h)
end EnRed

#print axioms En_red_count

/- /solve#2 step 17 (/jspace): THE FAMILY, good reduction + integrality + Hecke recursion + the
UNCONDITIONAL count bridge for every E_n : y² = x³ - n²x at every p ∤ 2n. -/
section EnGood
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

instance En_isIntegral (n : ℤ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) ((EnQ n).baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, ((-(n ^ 2) : ℤ) : v.adicCompletionIntegers ℚ), 0⟩, by
    ext <;> simp only [EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;>
      first | rfl | norm_cast | (push_cast; rfl) | simp⟩⟩

theorem En_good_at (n : ℤ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hD : ((64 * n ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    (((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit v hD
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

/-- 64n⁶ is a unit at p exactly when p ∤ 2n. -/
theorem En_disc_not_mem (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    ((64 * n ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉
      ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩).asIdeal := by
  set w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  intro hd
  rw [int_mem_place_iff, hpv] at hd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpF.out
  rcases hpz.dvd_or_dvd hd with h | h
  · have : (p : ℤ) ∣ 2 ^ 6 := by norm_num; exact h
    have h2 := hpz.dvd_of_dvd_pow this
    have : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 this)
  · exact hpn (hpz.dvd_of_dvd_pow h)

/-- **THE FAMILY COUNT BRIDGE, UNCONDITIONAL**: every E_n, every prime p ∤ 2n. -/
theorem En_red_count_all (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card ((((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + ((-(n ^ 2) : ℤ) : ZMod p) * xy.1).card + 1 := by
  intro w
  have hD := En_disc_not_mem n p hp2 hpn
  exact En_red_count n p hp2 w rfl (En_good_at n w hD) hD
end EnGood

#print axioms En_red_count_all

/- /solve#2 step 17: THE FAMILY TWIST at every good prime, for EVERY n (general theorem, real proof):
a_p(E_n) = (n/p)·a_p(32a) on Mathlib's minimal reductions, p ∤ 2n. -/
section EnTwist
open Finset

theorem En_count_twist (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point =
      quadraticChar (ZMod p) (n : ZMod p) *
        ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  intro v
  have h5 := En_red_count_all n p hp2 hpn
  have h1 := E32_red_count_odd p hp2
  simp only at h5 h1
  rw [h5, h1]
  have hne : (n : ZMod p) ≠ 0 := by
    intro h
    exact hpn ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h)
  have ht := affine_count_twist p hp2 (n : ZMod p) hne
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  have hfil2 : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + ((-(n ^ 2) : ℤ) : ZMod p) * xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(n : ZMod p) ^ 2) * xy.1) := by
    apply Finset.filter_congr; intro xy _; push_cast; constructor <;> intro h <;> linear_combination h
  rw [hfil, hfil2]
  push_cast
  linear_combination -ht

/-- **THE FAMILY COEFFICIENT MATCH**: any χ agreeing with (n/p) at good primes and with the
bad-prime factors gives L(E_n) = χ·L(32a). Remaining per-n inputs: reciprocity (hχ) and bad primes (hbad). -/
theorem En_coeff_match (n : ℤ) (χ : ℕ →* ℤ)
    (hχ : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ (p : ℤ) ∣ n →
      χ p = quadraticChar (ZMod p) (n : ZMod p))
    (hrecn : ∀ (p k : ℕ), p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ n →
      (EnQ n).LFunction (p ^ (k + 2)) =
        (EnQ n).LFunction p * (EnQ n).LFunction (p ^ (k + 1)) - (p : ℤ) * (EnQ n).LFunction (p ^ k))
    (hapn : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → ¬ (p : ℤ) ∣ n →
      let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
      (EnQ n).LFunction p = (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point)
    (hbad : ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ n) →
      (EnQ n).LFunction (p ^ k) = χ p ^ k * E32Q.LFunction (p ^ k))
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χ m * E32Q.LFunction m :=
  LFunction_twist (EnQ n) E32Q χ (fun p => p ≠ 2 ∧ ¬ (p : ℤ) ∣ n) (fun p => (p : ℤ))
    (fun p hp hg => by
      haveI : Fact p.Prime := ⟨hp⟩
      rw [hχ p hg.1 hg.2, ← sq]
      have hne : (n : ZMod p) ≠ 0 := fun h => hg.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h)
      exact quadraticChar_sq_one hne)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => hrecn p k hp hg.1 hg.2)
    (fun p hp hg => by
      haveI : Fact p.Prime := ⟨hp⟩
      rw [hapn p hp hg.1 hg.2, E32_ap_formula p hp hg.1, hχ p hg.1 hg.2]
      exact En_count_twist n p hg.1 hg.2)
    hbad m hm
end EnTwist

#print axioms En_count_twist
#print axioms En_coeff_match

/- /solve#2 step 18 (/thinkbigger): discharge the Hecke recursion and a_p formula for EVERY E_n,
so the family coefficient match carries only reciprocity + bad primes. -/
section EnLF
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem En_place_facts (n : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p ∧
    (((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro v
  exact ⟨congrArg Subtype.val (Equiv.apply_symm_apply _ _), En_good_at n v (En_disc_not_mem n p h2 hpn)⟩

theorem En_LFunction_rec (n : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) (k : ℕ) :
    (EnQ n).LFunction (p ^ (k + 2)) =
      (EnQ n).LFunction p * (EnQ n).LFunction (p ^ (k + 1)) - (p : ℤ) * (EnQ n).LFunction (p ^ k) := by
  obtain ⟨hpv, hg⟩ := En_place_facts n p hp h2 hpn
  have := WeierstrassCurve.LFunction_rec_of_good (EnQ n) _ hg k
  rw [hpv] at this
  exact this

theorem En_ap_formula (n : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (EnQ n).LFunction p = (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  obtain ⟨hpv, hg⟩ := En_place_facts n p hp h2 hpn
  have h := WeierstrassCurve.LFunction_apply_prime_of_good (EnQ n) v hg
  rw [hpv] at h
  exact h

/-- **FAMILY COEFFICIENT MATCH v2**: only reciprocity (hχ) and bad primes (hbad) remain per n. -/
theorem En_coeff_match_v2 (n : ℤ) (χ : ℕ →* ℤ)
    (hχ : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ (p : ℤ) ∣ n →
      χ p = quadraticChar (ZMod p) (n : ZMod p))
    (hbad : ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ n) →
      (EnQ n).LFunction (p ^ k) = χ p ^ k * E32Q.LFunction (p ^ k))
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χ m * E32Q.LFunction m :=
  En_coeff_match n χ hχ (fun p k hp h2 hpn => En_LFunction_rec n p hp h2 hpn k)
    (fun p hp h2 hpn => En_ap_formula n p hp h2 hpn) hbad m hm
end EnLF

#print axioms En_coeff_match_v2

/- /solve#2 step 19 kbk r1: hχ for the WHOLE n ≡ 1 mod 4 family. χ_n(m) = J(m | n) as a monoid hom,
and (n/p) = χ_n(p) at every odd prime p by Jacobi reciprocity. -/
def χJ (n : ℕ) : ℕ →* ℤ where
  toFun m := jacobiSym m n
  map_one' := by simp [jacobiSym.one_left]
  map_mul' a b := by push_cast; exact jacobiSym.mul_left a b n

theorem chiJ_reciprocity (n : ℕ) (hn4 : n % 4 = 1) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    χJ n p = quadraticChar (ZMod p) (((n : ℤ) : ZMod p)) := by
  have hodd : Odd p := hpF.out.odd_of_ne_two hp2
  have h := jacobiSym.quadratic_reciprocity_one_mod_four hn4 hodd
  change jacobiSym (p : ℤ) n = _
  rw [← h, ← jacobiSym.legendreSym.to_jacobiSym]
  rfl

/-- The family coefficient match with reciprocity DISCHARGED: only the bad primes remain. -/
theorem En_coeff_match_J (n : ℕ) (hn4 : n % 4 = 1)
    (hbad : ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) →
      (EnQ n).LFunction (p ^ k) = χJ n p ^ k * E32Q.LFunction (p ^ k))
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χJ n m * E32Q.LFunction m :=
  En_coeff_match_v2 (n : ℤ) (χJ n) (fun p _ hp2 _ => chiJ_reciprocity n hn4 p hp2) hbad m hm

#print axioms En_coeff_match_J

/- /solve#2 step 20: En_bad_primes REDUCED to the additive-reduction vanishing of E_n's own coefficients.
The χ side (χ_n(p) = 0 for p | n) and the 32a side at 2 are proved. -/

/-- GAP A: E_n's Dirichlet coefficients vanish at every prime power above p | n (additive reduction). -/
theorem En_LFunction_bad_odd (n : ℕ) (p k : ℕ) (hp : p.Prime) (hpn : (p : ℤ) ∣ (n : ℤ)) (hk : 1 ≤ k) :
    (EnQ n).LFunction (p ^ k) = 0 := by
  sorry

/-- GAP B: E_n's Dirichlet coefficients vanish at 2^k (additive reduction at 2, Δ = 64n⁶). -/
theorem En_LFunction_bad_two (n : ℕ) (k : ℕ) (hk : 1 ≤ k) : (EnQ n).LFunction (2 ^ k) = 0 := by
  sorry

theorem chiJ_bad (n p : ℕ) (hn0 : n ≠ 0) (hp : p.Prime) (hpn : (p : ℤ) ∣ (n : ℤ)) : χJ n p = 0 := by
  haveI : NeZero n := ⟨hn0⟩
  change jacobiSym (p : ℤ) n = 0
  rw [jacobiSym.eq_zero_iff_not_coprime]
  intro hc
  have h := Int.dvd_coe_gcd (dvd_refl (p : ℤ)) hpn
  rw [hc] at h
  have : p ∣ 1 := by exact_mod_cast h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem En_bad_primes (n : ℕ) (hn4 : n % 4 = 1) :
    ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) →
      (EnQ n).LFunction (p ^ k) = χJ n p ^ k * E32Q.LFunction (p ^ k) := by
  intro p k hp hbad
  rcases k with _ | k
  · simp only [pow_zero]
    rw [(WeierstrassCurve.LFunction_isMultiplicative _).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative _).map_one, one_mul]
  · by_cases h2 : p = 2
    · subst h2
      rw [En_LFunction_bad_two n (k + 1) (by omega), E32_LFunction_ppow_zero (k + 1) (by omega), mul_zero]
    · have hpn : (p : ℤ) ∣ (n : ℤ) := by tauto
      rw [En_LFunction_bad_odd n p (k + 1) hp hpn (by omega), chiJ_bad n p (by omega) hp hpn, zero_pow (by omega), zero_mul]

/-- THE FAMILY CLOSE (coefficient side): L(E_n) = χ_n · L(32a) for every n ≡ 1 mod 4. OPEN only at GAP A/B. -/
theorem En_family_coeff (n : ℕ) (hn4 : n % 4 = 1) (m : ℕ) (hm : m ≠ 0) :
    (EnQ n).LFunction m = χJ n m * E32Q.LFunction m :=
  En_coeff_match_J n hn4 (En_bad_primes n hn4) m hm

#print axioms chiJ_bad
#print axioms En_family_coeff

/- /solve#2 step 21 (/winner): GAP B CLOSED for every odd n. E_n is additive at 2:
v₂(Δ) = v₂(64n⁶) = 6, v₂(c₄) = v₂(48n²) = 4, so L(E_n) vanishes at 2^k, k ≥ 1. -/
section EnTwo
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem EnQ_c₄ (n : ℤ) : (EnQ n).c₄ = ((48 * n ^ 2 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem En_vals_at_two (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n)
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (2 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have hp2 : Prime (2 : ℤ) := Int.prime_two
  have h2 := dvr_val_two v hv
  have h6 := hu (n ^ 6) (fun h => hn (hp2.dvd_of_dvd_pow h))
  have h3 := hu (3 * n ^ 2) (fun h => by
    rcases hp2.dvd_or_dvd h with h' | h'
    · exact absurd h' (by decide)
    · exact hn (hp2.dvd_of_dvd_pow h'))
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  constructor
  · rw [show ((64 * n ^ 6 : ℤ) : v.adicCompletion ℚ) = 2 ^ 6 * ((n ^ 6 : ℤ) : v.adicCompletion ℚ) by
      push_cast; ring, map_mul, map_pow, h2, h6, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * n ^ 2 : ℤ) : v.adicCompletion ℚ) = 2 ^ 4 * ((3 * n ^ 2 : ℤ) : v.adicCompletion ℚ) by
      push_cast; ring, map_mul, map_pow, h2, h3, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_two_pow (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n)
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hval := En_vals_at_two v n hn hv
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hval.1)
      (not_hasMultiplicativeReduction_minimal _ _ hval.1 hval.2)
      (fun h => not_hasMultiplicativeReduction_minimal _ _ hval.1 hval.2 h.toHasMultiplicativeReduction)
      (hq v) k hk
    rwa [hcard v, hp2] at this
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ m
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))
end EnTwo

theorem En_LFunction_ppow_two (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact En_LFunction_two_pow v n hn hv hp2 k hk

#print axioms En_LFunction_ppow_two

/- /solve#2 glue for W1 (rank_one_of_E5_pattern): χ₅ on residues, so E5 coefficients = χ₅·(32a) give the sign pattern. -/
theorem chi5_of_mod (n : ℕ) : χ5 n = quadraticChar (ZMod 5) ((n % 5 : ℕ) : ZMod 5) := by
  change quadraticChar (ZMod 5) (n : ZMod 5) = _
  rw [ZMod.natCast_mod]

theorem chi5_res_sq (n : ℕ) (h : n % 5 = 1 ∨ n % 5 = 4) : χ5 n = 1 := by
  rw [chi5_of_mod]
  rcases h with h | h <;> rw [h]
  · simp
  · have : ((4 : ℕ) : ZMod 5) = 2 ^ 2 := by decide
    rw [this]; exact quadraticChar_sq_one (show (2 : ZMod 5) ≠ 0 by decide)

theorem chi5_res_nonsq (n : ℕ) (h : n % 5 = 2 ∨ n % 5 = 3) : χ5 n = -1 := by
  rw [chi5_of_mod, quadraticChar_neg_one_iff_not_isSquare]
  rcases h with h | h <;> rw [h] <;> decide

/-- χ₅ at the sign-pattern indices of rank_one_of_E5_pattern (n = 1, 9, 13, 17, 29). -/
theorem chi5_pattern : χ5 1 = 1 ∧ χ5 9 = 1 ∧ χ5 13 = -1 ∧ χ5 17 = -1 ∧ χ5 29 = 1 :=
  ⟨chi5_res_sq 1 (by norm_num), chi5_res_sq 9 (by norm_num), chi5_res_nonsq 13 (by norm_num),
    chi5_res_nonsq 17 (by norm_num), chi5_res_sq 29 (by norm_num)⟩

#print axioms chi5_pattern

/- /solve#2 glue for W1: E5 coefficients from 32a coefficients via E5_coeff_match_final. Any 32a value
table (main session's) becomes E5's, with the χ₅ factor computed. -/
theorem E5_coeff_of_E32 (n : ℕ) (hn : n ≠ 0) (c : ℤ) (h : E32Q.LFunction n = c) :
    E5Q.LFunction n = χ5 n * c := by
  rw [E5_coeff_match_final n hn, h]

theorem E5_coeff_sq_res (n : ℕ) (hn : n ≠ 0) (hr : n % 5 = 1 ∨ n % 5 = 4) :
    E5Q.LFunction n = E32Q.LFunction n := by
  rw [E5_coeff_match_final n hn, chi5_res_sq n hr, one_mul]

theorem E5_coeff_nonsq_res (n : ℕ) (hn : n ≠ 0) (hr : n % 5 = 2 ∨ n % 5 = 3) :
    E5Q.LFunction n = -E32Q.LFunction n := by
  rw [E5_coeff_match_final n hn, chi5_res_nonsq n hr]; ring

theorem E5_coeff_five_mul (n : ℕ) (hn : n ≠ 0) (h5 : 5 ∣ n) : E5Q.LFunction n = 0 := by
  rw [E5_coeff_match_final n hn]
  have : χ5 n = 0 := by
    rw [chi5_of_mod, Nat.mod_eq_zero_of_dvd h5]
    simp
  rw [this, zero_mul]

/-- The five named sign facts of rank_one_of_E5_pattern, from the 32a values a_9=-3, a_13=6, a_17=2, a_29=-10. -/
theorem E5_pattern_named (h9 : E32Q.LFunction 9 = -3) (h13 : E32Q.LFunction 13 = 6)
    (h17 : E32Q.LFunction 17 = 2) (h29 : E32Q.LFunction 29 = -10) :
    E5Q.LFunction 9 = -3 ∧ E5Q.LFunction 13 = -6 ∧ E5Q.LFunction 17 = -2 ∧ E5Q.LFunction 29 = -10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [E5_coeff_sq_res 9 (by norm_num) (by norm_num), h9]
  · rw [E5_coeff_nonsq_res 13 (by norm_num) (by norm_num), h13]
  · rw [E5_coeff_nonsq_res 17 (by norm_num) (by norm_num), h17]
  · rw [E5_coeff_sq_res 29 (by norm_num) (by norm_num), h29]

#print axioms E5_pattern_named
#print axioms E5_coeff_five_mul

/- /solve#3 step 2 (/thinkbigger): GAP A for the family. At a prime p ∥ n with p ∤ 6, E_n is additive:
v_p(Δ) = v_p(64n⁶) = 6 and v_p(c₄) = v_p(48n²) = 2, so L(E_n) vanishes at p^k, k ≥ 1. -/
section EnOdd
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_prime (p : ℕ) (hp : p.Prime)
    (hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) (p : v.adicCompletion ℚ)
        = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := p) (by exact_mod_cast hp.ne_zero) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((p : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((p : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((p : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((p : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by exact_mod_cast hp.ne_zero) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp

theorem En_vals_at_odd (p : ℕ) (hp : p.Prime) (n m : ℤ) (hnm : n = p * m) (hm : ¬ (p : ℤ) ∣ m)
    (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hu : ∀ s : ℤ, ¬ (p : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have hnd : ∀ q : ℕ, q.Prime → q ≠ p → ¬ (p : ℤ) ∣ (q : ℤ) := by
    intro q hq hqp hd
    have : p ∣ q := by exact_mod_cast hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 this).symm
  have h64 := hu (64 * m ^ 6) (fun h => by
    rcases hpz.dvd_or_dvd h with h' | h'
    · have : (p : ℤ) ∣ (2 : ℤ) ^ 6 := by norm_num; exact h'
      exact hnd 2 Nat.prime_two (Ne.symm h2) (by exact_mod_cast hpz.dvd_of_dvd_pow this)
    · exact hm (hpz.dvd_of_dvd_pow h'))
  have h48 := hu (48 * m ^ 2) (fun h => by
    rcases hpz.dvd_or_dvd h with h' | h'
    · have h48 : (48 : ℤ) = (2 : ℕ) ^ 4 * (3 : ℕ) := by norm_num
      rw [h48] at h'
      rcases hpz.dvd_or_dvd h' with h'' | h''
      · exact hnd 2 Nat.prime_two (Ne.symm h2) (hpz.dvd_of_dvd_pow h'')
      · exact hnd 3 Nat.prime_three (Ne.symm h3) h''
    · exact hm (hpz.dvd_of_dvd_pow h'))
  have hpv := dvr_val_prime v p hp hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  subst hnm
  constructor
  · rw [show ((64 * ((p : ℤ) * m) ^ 6 : ℤ) : v.adicCompletion ℚ) =
        (p : v.adicCompletion ℚ) ^ 6 * ((64 * m ^ 6 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hpv, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * ((p : ℤ) * m) ^ 2 : ℤ) : v.adicCompletion ℚ) =
        (p : v.adicCompletion ℚ) ^ 2 * ((48 * m ^ 2 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hpv, h48, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_odd_pow (p : ℕ) (hp : p.Prime) (n m : ℤ) (hnm : n = p * m) (hm : ¬ (p : ℤ) ∣ m)
    (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (p ^ k) = 0 := by
  have hvals := En_vals_at_odd v p hp n m hnm hm h2 h3 hv
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : ((EnQ n).baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · rwa [hcard v, hpv] at hloc
  · intro j
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ j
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
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2' := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2'.trans hpv.symm)))
end EnOdd

#print axioms En_LFunction_odd_pow

/- /solve#3 step 2: THE FAMILY COEFFICIENT CLOSE, no sorry: for every squarefree n ≡ 1 mod 4 with 3 ∤ n,
L(E_n) = χ_n · L(32a) on every Dirichlet coefficient. -/
theorem En_LFunction_ppow_odd (p : ℕ) (hp : p.Prime) (n m : ℤ) (hnm : n = p * m) (hm : ¬ (p : ℤ) ∣ m)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (k : ℕ) (hk : 1 ≤ k) : (EnQ n).LFunction (p ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hpv]
  exact En_LFunction_odd_pow v p hp n m hnm hm h2 h3 hv hpv k hk

theorem En_bad_primes_sqfree (n : ℕ) (hn4 : n % 4 = 1) (hsq : Squarefree n) (h3n : ¬ 3 ∣ n) :
    ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) →
      (EnQ n).LFunction (p ^ k) = χJ n p ^ k * E32Q.LFunction (p ^ k) := by
  intro p k hp hbad
  rcases k with _ | k
  · simp only [pow_zero]
    rw [(WeierstrassCurve.LFunction_isMultiplicative _).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative _).map_one, one_mul]
  · by_cases h2 : p = 2
    · subst h2
      have hodd : ¬ (2 : ℤ) ∣ ((n : ℕ) : ℤ) := by
        intro h
        have h' : (2 : ℕ) ∣ n := by exact_mod_cast h
        omega
      rw [En_LFunction_ppow_two n hodd (k + 1) (by omega), E32_LFunction_ppow_zero (k + 1) (by omega), mul_zero]
    · have hpn : (p : ℤ) ∣ (n : ℤ) := by tauto
      have hpn' : p ∣ n := by exact_mod_cast hpn
      obtain ⟨m, hm⟩ := hpn'
      have h3 : p ≠ 3 := by rintro rfl; exact h3n ⟨m, hm⟩
      have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := by
        intro hd
        have hd' : p ∣ m := by exact_mod_cast hd
        obtain ⟨j, hj⟩ := hd'
        have := hsq p ⟨j, by rw [hm, hj]; ring⟩
        exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
      rw [En_LFunction_ppow_odd p hp n m (by rw [hm]; push_cast; ring) hpm h2 h3 (k + 1) (by omega),
        chiJ_bad n p (by omega) hp hpn, zero_pow (by omega), zero_mul]

/-- **THE FAMILY COEFFICIENT CLOSE**: CLEAN for every squarefree n ≡ 1 mod 4, 3 ∤ n. -/
theorem En_family_coeff_sqfree (n : ℕ) (hn4 : n % 4 = 1) (hsq : Squarefree n) (h3n : ¬ 3 ∣ n)
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χJ n m * E32Q.LFunction m :=
  En_coeff_match_J n hn4 (En_bad_primes_sqfree n hn4 hsq h3n) m hm

#print axioms En_family_coeff_sqfree

/- /solve#3: THE FROZEN FAMILY TARGET. Infinitely many congruent curves E_n (n prime ≡ 5 mod 8) satisfy
weak BSD. Infinitude: PROVED (Dirichlet). Per-n weak BSD: the honest remaining gap = PAIR_n (ε = -1 FE,
order 1 via cert) + rank_n (2-descent); coefficients for these n are CLEAN (En_family_coeff_sqfree). -/
def famS : Set ℕ := {n | n.Prime ∧ n % 8 = 5}

theorem famS_infinite : famS.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr (fun N => ?_)
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 8) (a := 5) (by decide) N
  refine ⟨p, ⟨hp, ?_⟩, hgt⟩
  have := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast] at this

theorem famS_coeff (n : ℕ) (hn : n ∈ famS) (m : ℕ) (hm : m ≠ 0) :
    (EnQ n).LFunction m = χJ n m * E32Q.LFunction m := by
  obtain ⟨hp, h8⟩ := hn
  refine En_family_coeff_sqfree n (by omega) hp.squarefree ?_ m hm
  intro h3
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
  omega

/-- GAP (per n): weak BSD for E_n, n prime ≡ 5 mod 8. -/
theorem En_weakBSD_gap (n : ℕ) (hn : n ∈ famS) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine := by
  sorry

/-- **THE FAMILY CLOSE** (frozen): infinitely many E_n with weak BSD. OPEN only at En_weakBSD_gap. -/
theorem family_weakBSD : famS.Infinite ∧
    ∀ n ∈ famS, WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine :=
  ⟨famS_infinite, En_weakBSD_gap⟩

#print axioms famS_infinite
#print axioms famS_coeff
#print axioms family_weakBSD
