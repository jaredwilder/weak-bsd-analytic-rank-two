import E13C

/-! E13 KERNEL + CERTIFICATE. The kernel half (Fr13: 338 scaled CM theta blocks, its functional equation
Fr13(1/x) = −5408x²·Fr13(5408x), continuity, exponential decay, the q-series with Mathlib's own coefficients,
the Mellin match with the L-series) is E13B + E13C; this file adds the T-certificate at K = 100
(lo = 5, T = 2) and assembles the frozen statement E13_kernel_cert. -/

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 400000

open MeasureTheory Set E13T

namespace E13Cert

/-! ### fast coefficient evaluation: hc on the box [-√n, √n]² -/

def hcF (n m : ℕ) : ℤ :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem sq_box (a : ℤ) (m n : ℕ) (hn : n < (m + 1) ^ 2) (h : a ^ 2 ≤ (n : ℤ)) : -(m : ℤ) ≤ a ∧ a ≤ m := by
  have hn' : (n : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast hn
  constructor
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ -a - (m + 1) := by linarith
    have h2 : 0 ≤ -a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ a - (m + 1) := by linarith
    have h2 : 0 ≤ a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]

theorem hc_eq_hcF (n m : ℕ) (hmn : m ≤ n) (hn : n < (m + 1) ^ 2) : hc n = hcF n m := by
  unfold hc hcF
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, hsq, rest⟩
    have ha := sq_box a m n hn (by nlinarith [sq_nonneg b])
    have hb := sq_box b m n hn (by nlinarith [sq_nonneg a])
    exact ⟨⟨ha, hb⟩, hsq, rest⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hsq, rest⟩
    have hm : (m : ℤ) ≤ n := by exact_mod_cast hmn
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hsq, rest⟩

def c13F (n : ℕ) : ℤ := E13L.chi13 n * hcF n (Nat.sqrt n)

theorem c13_eq_F (n : ℕ) : E13L.c13 n = c13F n := by
  unfold E13L.c13 c13F
  rw [hc_eq_hcF n (Nat.sqrt n) (Nat.sqrt_le_self n) (Nat.lt_succ_sqrt' n)]

theorem cF_values : c13F 1 = 1 ∧ c13F 9 = -3 ∧ c13F 25 = -1 ∧ c13F 29 = -10 ∧ c13F 41 = -10 ∧
    c13F 45 = -6 ∧ c13F 49 = -7 ∧ c13F 61 = -10 ∧ c13F 89 = -10 ∧ c13F 97 = -18 := by
  decide +kernel

theorem cF_nonneg0 : ∀ n < 101, (n = 9 ∨ n = 25 ∨ n = 29 ∨ n = 41 ∨ n = 45 ∨ n = 49 ∨ n = 61 ∨ n = 89 ∨
    n = 97) ∨ 0 ≤ c13F n := by
  decide +kernel

theorem cF_nonneg : ∀ n < 101, n ≠ 9 → n ≠ 25 → n ≠ 29 → n ≠ 41 → n ≠ 45 → n ≠ 49 → n ≠ 61 → n ≠ 89 →
    n ≠ 97 → 0 ≤ c13F n := by
  intro n hn h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases cF_nonneg0 n hn with h | h
  · omega
  · exact h

theorem aval (n : ℕ) (hn : n ≠ 0) : E13Q.LFunction n = c13F n := by
  rw [← c13_eq_E13_LFunction n hn, c13_eq_F]

/-! ### weights -/

/-- sharper W1 envelope: ∫_(1,∞) log t · e^{-bt} ≤ 4 e^{-1} e^{-b} / b² (log t ≤ t − 1 ≤ (2/b) e^{(b/2)(t−1) − 1}). -/
theorem logexp_weight_le3 (b : ℝ) (hb : 0 < b) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ 4 * Real.exp (-1) * Real.exp (-b) / b ^ 2 := by
  set g : ℝ → ℝ := fun t => ((2 / b) * Real.exp (-1) * Real.exp (-(b / 2))) * Real.exp ((-(b / 2)) * t) with hg
  have hdom : ∀ t ∈ Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ g t := by
    intro t ht
    have ht1 : 1 < t := ht
    have hl : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hy : (b / 2) * (t - 1) ≤ Real.exp ((b / 2) * (t - 1) - 1) := by
      have := Real.add_one_le_exp ((b / 2) * (t - 1) - 1); linarith
    have hl2 : Real.log t ≤ (2 / b) * Real.exp ((b / 2) * (t - 1) - 1) := by
      have h2b : 0 < 2 / b := by positivity
      calc Real.log t ≤ t - 1 := hl
        _ = (2 / b) * ((b / 2) * (t - 1)) := by field_simp
        _ ≤ (2 / b) * Real.exp ((b / 2) * (t - 1) - 1) := mul_le_mul_of_nonneg_left hy h2b.le
    calc Real.log t * Real.exp (-(b * t))
        ≤ (2 / b) * Real.exp ((b / 2) * (t - 1) - 1) * Real.exp (-(b * t)) :=
          mul_le_mul_of_nonneg_right hl2 (Real.exp_pos _).le
      _ = g t := by
          simp only [hg]
          rw [mul_assoc, ← Real.exp_add, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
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
  have e2 : Real.exp (-b) = Real.exp (-(b / 2)) * Real.exp (-(b / 2) * 1) := by
    rw [← Real.exp_add]; ring_nf
  rw [e2]
  field_simp
  ring

theorem exp_neg_one_le : Real.exp (-1) ≤ 3 / 8 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

theorem wbound (b b0 : ℝ) (hb0 : 0 < b0) (h : b0 ≤ b) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ (3 / 2) / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2)) := by
  have hb : 0 < b := lt_of_lt_of_le hb0 h
  have h1 := logexp_weight_le3 b hb
  have h2 := env_num b b0 hb0 h
  have h3 := exp_neg_one_le
  have he : 0 ≤ 4 * Real.exp (-b) / b ^ 2 := by positivity
  have e : 4 * Real.exp (-1) * Real.exp (-b) / b ^ 2 = Real.exp (-1) * (4 * Real.exp (-b) / b ^ 2) := by ring
  rw [e] at h1
  have hq : 0 < b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2) := by positivity
  calc _ ≤ Real.exp (-1) * (4 * Real.exp (-b) / b ^ 2) := h1
    _ ≤ (3 / 8) * (4 / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2))) :=
        mul_le_mul h3 h2 he (by norm_num)
    _ = (3 / 2) / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2)) := by ring

theorem cE13_bounds :
    (854 / 10000 : ℝ) ≤ 2 * Real.pi / Real.sqrt 5408 ∧ 2 * Real.pi / Real.sqrt 5408 ≤ 855 / 10000 := by
  have hs1 : (7353 / 100 : ℝ) ≤ Real.sqrt 5408 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 5408 ≤ 7354 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 5408 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-! ### the certificate: head ≥ 5 at K = 100, tail ≤ 2 -/

theorem head_cert (c : ℝ) (hc1 : 854 / 10000 ≤ c) (hc2 : c ≤ 855 / 10000) :
    (5 : ℝ) ≤ ∑ k ∈ Finset.range 100, ((E13Q.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => ((E13Q.LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have ha : ∀ k, a k = (c13F (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v9, v25, v29, v41, v45, v49, v61, v89, v97⟩ := cF_values
  -- weight bounds
  have Wb : ∀ k : ℕ, ∀ u : ℝ, ((k : ℝ) + 1) * (854 / 10000) = u → w k ≤ (3 / 2) / (u ^ 2 * (1 + u + u ^ 2 / 2)) := by
    intro k u hu
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := wbound (c * (k + 1)) u (by rw [← hu]; positivity) (by rw [← hu]; nlinarith)
    simpa [hwdef] using this
  have W0 : 10 ≤ w 0 := by
    have h := logexp_weight_ge (c * ((0 : ℕ) + 1)) 4 (by positivity) (by norm_num)
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    have hl2 := Real.log_two_gt_d9
    have hl : (1386 / 1000 : ℝ) < Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have hE : 1 - 4 * c ≤ Real.exp (-(c * 4)) := by
      have := Real.add_one_le_exp (-(c * 4)); linarith
    have hpos : (0 : ℝ) < 1 - 4 * c := by linarith
    have key : 10 ≤ Real.log 4 * Real.exp (-(c * 4)) / c := by
      rw [le_div_iff₀ hc]
      nlinarith [mul_le_mul hl.le hE hpos.le (by linarith : (0 : ℝ) ≤ Real.log 4)]
    simpa [hwdef] using le_trans key h
  have W8 : w 8 ≤ 1231 / 1000 := le_trans (Wb 8 _ rfl) (by norm_num)
  have W24 : w 24 ≤ 61 / 1000 := le_trans (Wb 24 _ rfl) (by norm_num)
  have W28 : w 28 ≤ 374 / 10000 := le_trans (Wb 28 _ rfl) (by norm_num)
  have W40 : w 40 ≤ 116 / 10000 := le_trans (Wb 40 _ rfl) (by norm_num)
  have W44 : w 44 ≤ 84 / 10000 := le_trans (Wb 44 _ rfl) (by norm_num)
  have W48 : w 48 ≤ 62 / 10000 := le_trans (Wb 48 _ rfl) (by norm_num)
  have W60 : w 60 ≤ 28 / 10000 := le_trans (Wb 60 _ rfl) (by norm_num)
  have W88 : w 88 ≤ 7 / 10000 := le_trans (Wb 88 _ rfl) (by norm_num)
  have W96 : w 96 ≤ 6 / 10000 := le_trans (Wb 96 _ rfl) (by norm_num)
  set L : ℕ → ℝ := fun k => if k = 0 then w 0 else if k = 8 then -3 * w 8 else if k = 24 then -1 * w 24
    else if k = 28 then -10 * w 28 else if k = 40 then -10 * w 40 else if k = 44 then -6 * w 44
    else if k = 48 then -7 * w 48 else if k = 60 then -10 * w 60 else if k = 88 then -10 * w 88
    else if k = 96 then -18 * w 96 else 0 with hL
  have hterm : ∀ k ∈ Finset.range 100, L k ≤ a k * w k := by
    intro k hk
    have hk100 : k < 100 := Finset.mem_range.mp hk
    simp only [hL]
    by_cases e0 : k = 0
    · subst e0; rw [ha]; simp [v1]
    by_cases e8 : k = 8
    · subst e8; rw [ha]; simp [v9]
    by_cases e24 : k = 24
    · subst e24; rw [ha]; simp [v25]
    by_cases e28 : k = 28
    · subst e28; rw [ha]; simp [v29]
    by_cases e40 : k = 40
    · subst e40; rw [ha]; simp [v41]
    by_cases e44 : k = 44
    · subst e44; rw [ha]; simp [v45]
    by_cases e48 : k = 48
    · subst e48; rw [ha]; simp [v49]
    by_cases e60 : k = 60
    · subst e60; rw [ha]; simp [v61]
    by_cases e88 : k = 88
    · subst e88; rw [ha]; simp [v89]
    by_cases e96 : k = 96
    · subst e96; rw [ha]; simp [v97]
    simp only [e0, e8, e24, e28, e40, e44, e48, e60, e88, e96, if_false]
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cF_nonneg (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hLsum : ∑ k ∈ Finset.range 100, L k = w 0 - 3 * w 8 - w 24 - 10 * w 28 - 10 * w 40 - 6 * w 44
      - 7 * w 48 - 10 * w 60 - 10 * w 88 - 18 * w 96 := by
    simp [hL, Finset.sum_range_succ]; ring
  have := Finset.sum_le_sum hterm
  rw [hLsum] at this
  show (5 : ℝ) ≤ ∑ k ∈ Finset.range 100, a k * w k
  linarith

theorem tail_cert (c : ℝ) (hc1 : 854 / 10000 ≤ c) (hc2 : c ≤ 855 / 10000) :
    ∀ M, ∑ n ∈ Finset.range M, |((E13Q.LFunction (n + 100 + 1) : ℤ) : ℝ)| *
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 100 : ℕ) + 1) * t)) ≤ 2 := by
  have hc : 0 < c := by linarith
  set a : ℕ → ℝ := fun k => ((E13Q.LFunction (k + 1) : ℤ) : ℝ) with hadef
  have ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have := E13_abs_le_sq (k + 1)
    have h' : |((E13Q.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast this
    simpa using h'
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrq : r ≤ 1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2) := by
    refine le_trans (expneg_le_quad c hc.le) ?_
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hr1 : r < 1 := lt_of_le_of_lt hrq (by norm_num)
  have hC : 4 / c ^ 2 ≤ 4 / (854 / 10000) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  intro M
  have hgeo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  calc ∑ n ∈ Finset.range M, |((E13Q.LFunction (n + 100 + 1) : ℤ) : ℝ)| *
        ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 100 : ℕ) + 1) * t))
      ≤ ∑ n ∈ Finset.range M, (4 / c ^ 2) * r ^ 101 * r ^ n := by
        refine Finset.sum_le_sum fun n _ => ?_
        have := w1_env a c hc ha (n + 100)
        refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_))
        · simp only [hadef]
        · rw [hr, mul_assoc, ← pow_add]; ring_nf
    _ = (4 / c ^ 2) * r ^ 101 * ∑ n ∈ Finset.range M, r ^ n := by rw [Finset.mul_sum]
    _ ≤ (4 / c ^ 2) * r ^ 101 * (1 - r)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact hgeo.sum_le_tsum _ (fun n _ => pow_nonneg hr0 n)
    _ ≤ (4 / (854 / 10000) ^ 2) * (1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2)) ^ 101 *
          (1 - 1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2))⁻¹ := by
        have h1 : (1 - 1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2) : ℝ) ≤ 1 - r := by linarith
        have hpos : (0 : ℝ) < 1 - 1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2) := by norm_num
        gcongr
    _ ≤ 2 := by norm_num

end E13Cert

open E13Cert in
/-- THE E13 KERNEL + CERTIFICATE HALF, frozen statement, y² = x³ − 169x (conductor 5408). -/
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
  subst hW
  obtain ⟨d, hd, hdec⟩ := Fr13_decay
  obtain ⟨hc1, hc2⟩ := cE13_bounds
  refine ⟨Fr13, 5408, 1 / 52, 2 * Real.pi / Real.sqrt 5408, d, fun s => (2704 : ℂ) ^ (-s) * E13L.G13 s,
    100, 5, 2, by norm_num, by norm_num, by positivity, hd, Fr13_cont, Fr13_FE, hdec, ?_, Gr13_diff, Gr13_one,
    ?_, ?_, ?_, by norm_num⟩
  · intro x hx
    exact Fr13_ser x hx
  · intro s hs
    exact Fr13_match s hs
  · exact head_cert _ hc1 hc2
  · exact tail_cert _ hc1 hc2

#print axioms E13_kernel_cert
