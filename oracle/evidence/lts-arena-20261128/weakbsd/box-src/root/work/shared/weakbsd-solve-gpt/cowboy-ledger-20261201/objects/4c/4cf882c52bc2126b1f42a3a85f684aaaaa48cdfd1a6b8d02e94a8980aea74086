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
