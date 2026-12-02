import EnT

/-! HEADN: head certificates for E29 (y² = x³ − 841x) and E37 (y² = x³ − 1369x), closed-form tail form.
Coefficients exact via EnT.En_coeff_match (a_m = (m/n)·a_m(E32)) + decide +kernel on a fast box sum;
weights: tangent-at-2^j upper bound w(b) ≤ e^{-b}[(log s − 1 + 1/s)/b + 4e^{-1}/(s b²)], s = 2^j,
lower bound logexp_weight_ge at X = 2^j with e^{-x} ≥ (1 − x/8)^8. -/

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 400000

open MeasureTheory Set

namespace HeadN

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

theorem hc_fast (m : ℕ) : hc m = hcF m (Nat.sqrt m) :=
  hc_eq_hcF m (Nat.sqrt m) (Nat.sqrt_le_self m) (Nat.lt_succ_sqrt' m)

theorem exp_neg_one_le' : Real.exp (-1) ≤ 3 / 8 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

/-- tangent-at-s upper envelope for W1(b) = ∫_(1,∞) log t · e^{-bt}. -/
theorem wub2 (b s : ℝ) (hb : 0 < b) (hs : 1 ≤ s) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤
      (Real.log s - 1 + 1 / s) * (Real.exp (-b) / b) + (4 * Real.exp (-1) / s) * (Real.exp (-b) / b ^ 2) := by
  have hs0 : 0 < s := by linarith
  set A := Real.log s - 1 + 1 / s with hA
  set B := (2 / (b * s)) * Real.exp (-1) * Real.exp (-(b / 2)) with hB
  set g : ℝ → ℝ := fun t => A * Real.exp ((-b) * t) + B * Real.exp ((-(b / 2)) * t) with hg
  have hdom : ∀ t ∈ Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ g t := by
    intro t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have hl : Real.log t ≤ A + (t - 1) / s := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
      rw [Real.log_div ht0.ne' hs0.ne'] at h1
      have e : t / s - 1 = (t - 1) / s - 1 + 1 / s := by field_simp; ring
      rw [hA]; linarith
    have hy : (b / 2) * (t - 1) ≤ Real.exp ((b / 2) * (t - 1) - 1) := by
      have := Real.add_one_le_exp ((b / 2) * (t - 1) - 1); linarith
    have ht2 : (t - 1) / s ≤ (2 / (b * s)) * Real.exp ((b / 2) * (t - 1) - 1) := by
      have e : (t - 1) / s = (2 / (b * s)) * ((b / 2) * (t - 1)) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left hy (by positivity)
    have hE : 0 < Real.exp (-(b * t)) := Real.exp_pos _
    have hx : Real.exp ((b / 2) * (t - 1) - 1) * Real.exp (-(b * t)) =
        Real.exp (-1) * Real.exp (-(b / 2)) * Real.exp ((-(b / 2)) * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hx2 : Real.exp ((-b) * t) = Real.exp (-(b * t)) := by congr 1; ring
    calc Real.log t * Real.exp (-(b * t))
        ≤ (A + (2 / (b * s)) * Real.exp ((b / 2) * (t - 1) - 1)) * Real.exp (-(b * t)) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ = g t := by
          simp only [hg, hB, hx2]
          linear_combination (2 / (b * s)) * hx
  have hI1 : IntegrableOn (fun t : ℝ => A * Real.exp ((-b) * t)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (a := -b) (by linarith) 1).const_mul A
  have hI2 : IntegrableOn (fun t : ℝ => B * Real.exp ((-(b / 2)) * t)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 1).const_mul B
  have hgI : IntegrableOn g (Ioi 1) := hI1.add hI2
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
  rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -b < 0) 1, integral_exp_mul_Ioi (by linarith : -(b / 2) < 0) 1]
  have e2 : Real.exp (-b) = Real.exp (-(b / 2)) * Real.exp (-(b / 2)) := by
    rw [← Real.exp_add]; ring_nf
  simp only [mul_one]
  rw [hB, e2]
  field_simp
  ring

/-- numeric upper bound for the weight at b ≥ u > 0, s = 2^j. -/
theorem wU (b u : ℝ) (j : ℕ) (hu : 0 < u) (h : u ≤ b) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤
      (1 / (1 + u + u ^ 2 / 2)) * (((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / u +
        (3 / 2) / (2 ^ j * u ^ 2)) := by
  have hb : 0 < b := lt_of_lt_of_le hu h
  have hs : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hs0 : (0 : ℝ) < 2 ^ j := by positivity
  have hW := wub2 b (2 ^ j) hb hs
  have hq : Real.exp (-b) ≤ 1 / (1 + u + u ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad u hu.le)
  have h1 : Real.exp (-b) / b ≤ (1 / (1 + u + u ^ 2 / 2)) / u :=
    div_le_div₀ (by positivity) hq hu h
  have h2 : Real.exp (-b) / b ^ 2 ≤ (1 / (1 + u + u ^ 2 / 2)) / u ^ 2 :=
    div_le_div₀ (by positivity) hq (by positivity) (by gcongr)
  have hL : Real.log (2 ^ j) ≤ (j : ℝ) * (6931471808 / 10 ^ 10) := by
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    norm_num at this
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
  have hA0 : 0 ≤ Real.log (2 ^ j) - 1 + 1 / 2 ^ j := by
    have := Real.one_sub_inv_le_log_of_pos hs0
    rw [one_div]; linarith
  have he := exp_neg_one_le'
  have hE1 : 0 ≤ Real.exp (-b) / b := by positivity
  have hE2 : 0 ≤ Real.exp (-b) / b ^ 2 := by positivity
  have hc4 : 4 * Real.exp (-1) / 2 ^ j ≤ 4 * (3 / 8) / 2 ^ j := by gcongr
  calc _ ≤ _ := hW
    _ ≤ ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) * ((1 / (1 + u + u ^ 2 / 2)) / u) +
          (4 * (3 / 8) / 2 ^ j) * ((1 / (1 + u + u ^ 2 / 2)) / u ^ 2) := by
        exact add_le_add (mul_le_mul (by linarith) h1 hE1 (by linarith)) (mul_le_mul hc4 h2 hE2 (by positivity))
    _ = _ := by field_simp; ring

/-- numeric lower bound for the weight at 0 < b ≤ v, X = 2^j. -/
theorem wL (b v : ℝ) (j : ℕ) (hb : 0 < b) (h : b ≤ v) (hv8 : v * 2 ^ j ≤ 8) :
    (j : ℝ) * (6931471803 / 10 ^ 10) * (1 - v * 2 ^ j / 8) ^ 8 / v ≤
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) := by
  have hX : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hW := logexp_weight_ge b (2 ^ j) hb hX
  have hv : 0 < v := lt_of_lt_of_le hb h
  have hL : (j : ℝ) * (6931471803 / 10 ^ 10) ≤ Real.log (2 ^ j) := by
    rw [Real.log_pow]
    have := Real.log_two_gt_d9
    norm_num at this
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
  have hX0 : (0 : ℝ) < 2 ^ j := by positivity
  have hP0 : 0 ≤ 1 - v * 2 ^ j / 8 := by linarith
  have hP : (1 - v * 2 ^ j / 8) ^ 8 ≤ Real.exp (-(b * 2 ^ j)) := by
    have e : Real.exp (-(b * 2 ^ j)) = Real.exp (-(b * 2 ^ j) / 8) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    have h1 : 1 - v * 2 ^ j / 8 ≤ Real.exp (-(b * 2 ^ j) / 8) := by
      have := Real.add_one_le_exp (-(b * 2 ^ j) / 8)
      have : b * 2 ^ j ≤ v * 2 ^ j := mul_le_mul_of_nonneg_right h hX0.le
      linarith
    exact pow_le_pow_left₀ hP0 h1 8
  have hLp : 0 ≤ (j : ℝ) * (6931471803 / 10 ^ 10) := by positivity
  calc (j : ℝ) * (6931471803 / 10 ^ 10) * (1 - v * 2 ^ j / 8) ^ 8 / v
      ≤ Real.log (2 ^ j) * Real.exp (-(b * 2 ^ j)) / v := by
        gcongr
        exact le_trans hLp hL
    _ ≤ Real.log (2 ^ j) * Real.exp (-(b * 2 ^ j)) / b := by
        apply div_le_div_of_nonneg_left _ hb h
        exact mul_nonneg (le_trans hLp hL) (Real.exp_pos _).le
    _ ≤ _ := hW

/-- closed-form tail, numeric: for c ≥ c0 > 0. -/
theorem tail_num (c c0 : ℝ) (K : ℕ) (hc0 : 0 < c0) (h : c0 ≤ c) :
    (4 / c ^ 2) * Real.exp (-c) ^ (K + 1) * (1 - Real.exp (-c))⁻¹ ≤
      (4 / c0 ^ 2) * (1 / (1 + c0 + c0 ^ 2 / 2)) ^ (K + 1) * (1 - 1 / (1 + c0 + c0 ^ 2 / 2))⁻¹ := by
  have hc : 0 < c := lt_of_lt_of_le hc0 h
  have hr : Real.exp (-c) ≤ 1 / (1 + c0 + c0 ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad c0 hc0.le)
  have hq1 : 1 / (1 + c0 + c0 ^ 2 / 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hpos : 0 < 1 - 1 / (1 + c0 + c0 ^ 2 / 2) := by linarith
  have h1 : 1 - 1 / (1 + c0 + c0 ^ 2 / 2) ≤ 1 - Real.exp (-c) := by linarith
  have hC : 4 / c ^ 2 ≤ 4 / c0 ^ 2 := by gcongr
  have hE : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hP : Real.exp (-c) ^ (K + 1) ≤ (1 / (1 + c0 + c0 ^ 2 / 2)) ^ (K + 1) := pow_le_pow_left₀ hE hr _
  have hI : (1 - Real.exp (-c))⁻¹ ≤ (1 - 1 / (1 + c0 + c0 ^ 2 / 2))⁻¹ := inv_anti₀ hpos h1
  have hI0 : 0 ≤ (1 - Real.exp (-c))⁻¹ := by
    have : 0 < 1 - Real.exp (-c) := by linarith
    exact inv_nonneg.2 this.le
  exact mul_le_mul (mul_le_mul hC hP (by positivity) (by positivity)) hI hI0 (by positivity)

end HeadN
