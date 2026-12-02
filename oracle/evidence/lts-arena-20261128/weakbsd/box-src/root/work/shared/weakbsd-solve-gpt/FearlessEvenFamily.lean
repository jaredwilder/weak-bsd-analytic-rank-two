import FearlessEvenFE
namespace FearlessEvenFE
open HurwitzZeta Filter Asymptotics
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem fam_qseries_L (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (L : ℕ → ℤ)
    (hcoef : ∀ k : ℕ, k ≠ 0 → (L k : ℂ) = (jacobiSym (k : ℤ) n : ℂ) * hcQ k) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, (L (k + 1) : ℂ) * Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  have hN : 0 < 4 * n := by have := hn.1.pos; omega
  rw [blockF_qseries _ _ _ hN hx]
  have hodd : ∀ m : ℕ, m % 2 = 1 → cFof (famS n) (famW n) (4 * n) m = 0 := by
    intro m hm
    rw [famF_closed_clean n hn m]
    unfold famH
    rw [if_neg (by omega)]
  have hzero : cFof (famS n) (famW n) (4 * n) 0 = 0 := by
    rw [famF_closed_clean n hn 0]
    unfold famH
    rw [if_pos (by norm_num)]
    simp [jacobiSym.zero_left hn.1.one_lt]
  set f : ℕ → ℂ := fun m => cFof (famS n) (famW n) (4 * n) m * Real.exp (-(Real.pi * m * x)) with hf
  have h2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have hsupp2 : Function.support f ⊆ Set.range (fun k : ℕ => 2 * k) := by
    intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact ⟨k, rfl⟩
    · exfalso
      apply hm
      simp only [hf]
      rw [hodd (2 * k + 1) (by omega), zero_mul]
  rw [← h2.tsum_eq hsupp2]
  have hsupps : Function.support (fun k : ℕ => f (2 * k)) ⊆ Set.range Nat.succ := by
    intro k hk
    rcases k with _ | k
    · exfalso
      apply hk
      simp only [hf, mul_zero, Nat.cast_zero]
      rw [hzero, zero_mul]
    · exact ⟨k, rfl⟩
  rw [← Nat.succ_injective.tsum_eq hsupps, ← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  simp only [hf]
  rw [famF_closed_clean n hn, show 2 * Nat.succ k = 2 * (k + 1) from rfl]
  unfold famH
  rw [if_pos (by omega), show 2 * (k + 1) / 2 = k + 1 by omega, ← hcoef (k + 1) (by omega)]
  have hn0 : ((4 * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

#print axioms fam_qseries_L

/- /solve#3 step 17: the q-series conjunct instantiated on the curve. hcE is the peer's hc VERBATIM
(e13close.lean:5857); its two hypotheses are VERBATIM the CLEAN peer theorems En_family_coeff_sqfree
(t3_r59.lean, χJ n m = jacobiSym m n) and E32_LFunction_eq_hc (e13close.lean:12076). -/
def hcE (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem hcQ_eq_hcE (k : ℕ) : hcQ k = (hcE k : ℂ) := by
  rw [hcQ_eq_sum, hcE, Int.cast_sum]
  unfold Gset
  refine Finset.sum_congr (Finset.filter_congr (fun p _ => ?_)) (fun _ _ => rfl)
  unfold normdN
  tauto

/-- **THE KERNEL q-SERIES IS THE CURVE'S L-SERIES**, every prime n ≡ 5 mod 8: for any curve W whose
coefficients are χ_n·(E32 coefficients) and E32 coefficients = hc (both CLEAN peer theorems),
blockF(2(4n)²x) = (1/4n)·Σ_{k≥1} a_W(k)·e^{-2πkx}. -/
theorem En_qseries_L (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℂ) *
        Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  refine fam_qseries_L n hn (fun k => W.LFunction k) (fun k hk => ?_) hx
  rw [hW k hk, hE k, hcQ_eq_hcE]
  push_cast
  ring

#print axioms hcQ_eq_hcE
#print axioms En_qseries_L

/- /solve#3 step 18 /thinkbigger: the family's REAL kernel in the peer's EXACT interface (En_kernel_cert_gap /
En_kernel_head_gap conjuncts hFE + hser, verbatim syntax), every prime n ≡ 5 mod 8, one theorem. Real-valuedness
is free: all coefficients are real, so the complex series is ofReal of a real series (Complex.ofReal_tsum). -/
theorem En_real_kernel (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) :
    ∃ (Fr : ℝ → ℝ) (M κ c : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) x = (Fr x : ℂ)) := by
  have hN : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by have := hn.1.pos; exact_mod_cast (show 0 < 4 * n by omega)
  set M : ℝ := 2 * ((4 * n : ℕ) : ℝ) ^ 2 with hMdef
  have hM : 0 < M := by positivity
  set Fr : ℝ → ℝ := fun x => (1 / ((4 * n : ℕ) : ℝ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
    Real.exp (-(2 * Real.pi * (k + 1) * (x / M))) with hFr
  have key : ∀ y : ℝ, 0 < y → blockF (famS n) (famW n) (4 * n) y = (Fr y : ℂ) := by
    intro y hy
    have h := En_qseries_L n hn W E hW hE (x := y / M) (by positivity)
    rw [show 2 * ((4 * n : ℕ) : ℝ) ^ 2 * (y / M) = y by rw [hMdef]; field_simp] at h
    rw [h, hFr]
    push_cast
    try rfl
  refine ⟨Fr, M, 1 / ((4 * n : ℕ) : ℝ), 2 * Real.pi / Real.sqrt M, hM, by positivity,
    by positivity, ?_, ?_, key⟩
  · intro x hx
    have hFE := fam_kernel_FE_v8 n hn hx
    rw [key _ (by positivity), key _ (by positivity), ← hMdef] at hFE
    have : ((Fr (1 / x) : ℝ) : ℂ) = (((M * x ^ 2) * Fr (M * x) : ℝ) : ℂ) := by
      rw [hFE]; push_cast; ring
    exact_mod_cast this
  · intro x hx
    simp only [hFr]
    congr 1
    refine tsum_congr (fun k => ?_)
    congr 2
    have hs : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    have hs0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    field_simp
    rw [Real.sq_sqrt hM.le]

#print axioms En_real_kernel

/- /solve#3 step 19 kbk r1: the DECAY conjunct (hdec) of En_kernel_head_gap for the family kernel, every n.
Any series with |b_k| ≤ (k+1)² decays like e^{-ax}: for x ≥ 1 each term is ≤ (k+1)² e^{-ak} e^{-ax}. -/
open Filter Asymptotics in
theorem series_decay (b : ℕ → ℝ) (hb : ∀ k : ℕ, |b k| ≤ ((k : ℝ) + 1) ^ 2) (a : ℝ) (ha : 0 < a) :
    (fun x : ℝ => ∑' k : ℕ, b k * Real.exp (-(a * (k + 1) * x))) =O[atTop] (fun x => Real.exp (-a * x)) := by
  set r := Real.exp (-a) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -a < 0 by linarith)
    rw [Real.exp_zero] at h
    exact h
  have hrn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have S : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
    have h0 := summable_geometric_of_lt_one hr0 hr1
    refine ((h2.add (h1.mul_left 2)).add h0).congr (fun k => ?_)
    simp only [pow_one]
    ring
  set C := ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * r ^ k
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hg : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k * Real.exp (-a * x)) (C * Real.exp (-a * x)) :=
    S.hasSum.mul_right _
  rw [Real.norm_eq_abs (Real.exp (-a * x)), abs_of_pos (Real.exp_pos _)]
  refine tsum_of_norm_bounded hg (fun k => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hrk : r ^ k = Real.exp ((k : ℝ) * (-a)) := by rw [hr, ← Real.exp_nat_mul]
  have he : Real.exp (-(a * (k + 1) * x)) ≤ r ^ k * Real.exp (-a * x) := by
    rw [hrk, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg (mul_nonneg ha.le hk) (sub_nonneg.mpr hx)]
  calc |b k| * Real.exp (-(a * (k + 1) * x))
      ≤ ((k : ℝ) + 1) ^ 2 * (r ^ k * Real.exp (-a * x)) :=
        mul_le_mul (hb k) he (Real.exp_pos _).le (by positivity)
    _ = ((k : ℝ) + 1) ^ 2 * r ^ k * Real.exp (-a * x) := by ring

open Filter Asymptotics in
/-- **hdec for the family kernel**, every prime n ≡ 5 mod 8 (given the CLEAN peer bound |a_W(m)| ≤ m²). -/
theorem En_real_kernel_dec (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) := by
  obtain ⟨Fr, M, κ, c, hM, hκ, hc, hFE, hser, -⟩ := En_real_kernel n hn W E hW hE
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  refine ⟨Fr, M, κ, c, c / Real.sqrt M, hM, hκ, hc, ha, hFE, ?_, hser⟩
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hdec := (series_decay _ hb _ ha).const_mul_left κ
  refine hdec.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (hser x hx).symm

#print axioms series_decay
#print axioms En_real_kernel_dec

/- /solve#3 step 20 /thinkbigger: ContinuousOn closed in the same step as decay, and the family real kernel
packed with EVERY analytic conjunct of En_kernel_head_gap except Gr/Mellin + head certificate:
ContinuousOn, hFE, hdec, hser - every prime n ≡ 5 mod 8, one theorem. -/
theorem sum_sq_geom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) := by
  have hrn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  have h0 := summable_geometric_of_lt_one hr0 hr1
  refine ((h2.add (h1.mul_left 2)).add h0).congr (fun k => ?_)
  simp only [pow_one]
  ring

theorem series_contOn (b : ℕ → ℝ) (hb : ∀ k : ℕ, |b k| ≤ ((k : ℝ) + 1) ^ 2) (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => ∑' k : ℕ, b k * Real.exp (-(a * (k + 1) * x))) (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  set r := Real.exp (-(a * (x / 2))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -(a * (x / 2)) < 0 by nlinarith)
    rw [Real.exp_zero] at h
    exact h
  have hc : ContinuousOn (fun y : ℝ => ∑' k : ℕ, b k * Real.exp (-(a * (k + 1) * y))) (Set.Ioi (x / 2)) := by
    refine continuousOn_tsum (fun k => (by fun_prop : Continuous fun y : ℝ =>
      b k * Real.exp (-(a * (k + 1) * y))).continuousOn) (sum_sq_geom r hr0 hr1) (fun k y hy => ?_)
    have hy' : x / 2 < y := hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hrk : r ^ k = Real.exp ((k : ℝ) * (-(a * (x / 2)))) := by rw [hr, ← Real.exp_nat_mul]
    have he : Real.exp (-(a * (k + 1) * y)) ≤ r ^ k := by
      rw [hrk]
      apply Real.exp_le_exp.mpr
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg (mul_nonneg ha.le hk) (sub_nonneg.mpr hy'.le), mul_pos ha (show (0 : ℝ) < y by linarith)]
    exact mul_le_mul (hb k) he (Real.exp_pos _).le (by positivity)
  exact (hc.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

open Filter Asymptotics in
/-- **THE FAMILY REAL KERNEL, all analytic conjuncts but Gr/Mellin**: every prime n ≡ 5 mod 8. -/
theorem En_real_kernel_full (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) := by
  obtain ⟨Fr, M, κ, c, d, hM, hκ, hc, hd, hFE, hdec, hser⟩ := En_real_kernel_dec n hn W E hW hE hL
  refine ⟨Fr, M, κ, c, d, hM, hκ, hc, hd, ?_, hFE, hdec, hser⟩
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  exact (continuousOn_const.mul (series_contOn _ hb _ ha)).congr (fun x hx => hser x hx)

#print axioms series_contOn
#print axioms En_real_kernel_full

end FearlessEvenFE
