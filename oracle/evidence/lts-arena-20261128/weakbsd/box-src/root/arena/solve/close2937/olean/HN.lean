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

namespace HeadN

/-! ### E29: y² = x³ − 841x, M = 26912, K = 260, lo = 6 -/
def chiT29 : List ℤ := [0, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1]
def chi29 (m : ℕ) : ℤ := chiT29.getD (m % 29) 0
def cF29 (m : ℕ) : ℤ := chi29 m * hcF m (Nat.sqrt m)
theorem jac29 (m : ℕ) : jacobiSym (m : ℤ) 29 = chi29 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((29 : ℕ) : ℤ)) = ((m % 29 : ℕ) : ℤ) := by omega
  have e2 : chi29 m = chi29 (m % 29) := by simp only [chi29, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 29 > 0)
  generalize m % 29 = r at hr ⊢
  interval_cases r <;> norm_num [chi29, chiT29]
theorem aval29 (m : ℕ) (hm : m ≠ 0) : (⟨0, 0, 0, -(29 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m = cF29 m := by
  have hW : (⟨0, 0, 0, -(29 ^ 2), 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -(((29 : ℕ) : ℚ) ^ 2), 0⟩ := by norm_num
  rw [hW, EnT.En_coeff_match 29 (by norm_num) (by norm_num) m hm, E32_LFunction_eq_hc, jac29, hc_fast]
  rfl
theorem cv29 : cF29 1 = 1 ∧ cF29 5 = -2 ∧ cF29 9 = -3 ∧ cF29 13 = 6 ∧ cF29 17 = -2 ∧ cF29 25 = -1 ∧ cF29 41 = -10 ∧ cF29 49 = -7 ∧ cF29 65 = -12 ∧ cF29 89 = -10 ∧ cF29 97 = -18 ∧ cF29 117 = -18 ∧ cF29 121 = -11 ∧ cF29 157 = -22 ∧ cF29 173 = -26 ∧ cF29 181 = -18 ∧ cF29 185 = -4 ∧ cF29 197 = -2 ∧ cF29 221 = -12 ∧ cF29 229 = -30 ∧ cF29 241 = -30 := by
  decide +kernel
theorem cn290 : ∀ m < 261, (m = 5 ∨ m = 9 ∨ m = 17 ∨ m = 25 ∨ m = 41 ∨ m = 49 ∨ m = 65 ∨ m = 89 ∨ m = 97 ∨ m = 117 ∨ m = 121 ∨ m = 157 ∨ m = 173 ∨ m = 181 ∨ m = 185 ∨ m = 197 ∨ m = 221 ∨ m = 229 ∨ m = 241) ∨ 0 ≤ cF29 m := by
  decide +kernel
theorem cn29 : ∀ m < 261, m ≠ 5 → m ≠ 9 → m ≠ 17 → m ≠ 25 → m ≠ 41 → m ≠ 49 → m ≠ 65 → m ≠ 89 → m ≠ 97 → m ≠ 117 → m ≠ 121 → m ≠ 157 → m ≠ 173 → m ≠ 181 → m ≠ 185 → m ≠ 197 → m ≠ 221 → m ≠ 229 → m ≠ 241 → 0 ≤ cF29 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  rcases cn290 m hm with h | h
  · omega
  · exact h
def Lq29 (k : ℕ) : ℚ := if k = 0 then (7942283 / 200000 : ℚ) else if k = 4 then (-9424723 / 500000 : ℚ) else if k = 8 then (-10687251 / 1000000 : ℚ) else if k = 12 then (45036 / 15625 : ℚ) else if k = 16 then (-499671 / 250000 : ℚ) else if k = 24 then (-422111 / 1000000 : ℚ) else if k = 40 then (-22463 / 20000 : ℚ) else if k = 48 then (-476763 / 1000000 : ℚ) else if k = 64 then (-18087 / 50000 : ℚ) else if k = 88 then (-11863 / 100000 : ℚ) else if k = 96 then (-41193 / 250000 : ℚ) else if k = 116 then (-43317 / 500000 : ℚ) else if k = 120 then (-23463 / 500000 : ℚ) else if k = 156 then (-9097 / 250000 : ℚ) else if k = 172 then (-3757 / 125000 : ℚ) else if k = 180 then (-8793 / 500000 : ℚ) else if k = 184 then (-901 / 250000 : ℚ) else if k = 196 then (-89 / 62500 : ℚ) else if k = 220 then (-1389 / 250000 : ℚ) else if k = 228 then (-243 / 20000 : ℚ) else if k = 240 then (-501 / 50000 : ℚ) else 0
theorem Lsum29 : ∑ k ∈ Finset.range 260, Lq29 k = (2035207 / 250000 : ℚ) := by
  decide +kernel
theorem head29 (c : ℝ) (hc1 : (383 / 10000 : ℝ) ≤ c) (hc2 : c ≤ (3831 / 100000 : ℝ)) :
    (6 : ℝ) ≤ ∑ k ∈ Finset.range 260, (((⟨0, 0, 0, -(29 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((⟨0, 0, 0, -(29 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF29 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval29 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v5, v9, v13, v17, v25, v41, v49, v65, v89, v97, v117, v121, v157, v173, v181, v185, v197, v221, v229, v241⟩ := cv29
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (383 / 10000 : ℝ) + (((k : ℝ) + 1) * (383 / 10000 : ℝ)) ^ 2 / 2)) *
      (((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (((k : ℝ) + 1) * (383 / 10000 : ℝ)) +
        (3 / 2) / (2 ^ j * (((k : ℝ) + 1) * (383 / 10000 : ℝ)) ^ 2)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wU (c * (k + 1)) (((k : ℝ) + 1) * (383 / 10000 : ℝ)) j (by positivity) (by nlinarith)
  have Lb : ∀ k j : ℕ, ((k : ℝ) + 1) * (3831 / 100000 : ℝ) * 2 ^ j ≤ 8 →
      (j : ℝ) * (6931471803 / 10 ^ 10) * (1 - ((k : ℝ) + 1) * (3831 / 100000 : ℝ) * 2 ^ j / 8) ^ 8 / (((k : ℝ) + 1) * (3831 / 100000 : ℝ)) ≤ w k := by
    intro k j h8
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wL (c * (k + 1)) (((k : ℝ) + 1) * (3831 / 100000 : ℝ)) j (by positivity) (by nlinarith) h8
  have W0 : (7942283 / 200000 : ℝ) ≤ w 0 := le_trans (by norm_num) (Lb 0 3 (by norm_num))
  have W4 : w 4 ≤ (9424723 / 1000000 : ℝ) := le_trans (Wb 4 3) (by norm_num)
  have W8 : w 8 ≤ (3562417 / 1000000 : ℝ) := le_trans (Wb 8 2) (by norm_num)
  have W12 : (7506 / 15625 : ℝ) ≤ w 12 := le_trans (by norm_num) (Lb 12 1 (by norm_num))
  have W16 : w 16 ≤ (499671 / 500000 : ℝ) := le_trans (Wb 16 2) (by norm_num)
  have W24 : w 24 ≤ (422111 / 1000000 : ℝ) := le_trans (Wb 24 1) (by norm_num)
  have W40 : w 40 ≤ (22463 / 200000 : ℝ) := le_trans (Wb 40 1) (by norm_num)
  have W48 : w 48 ≤ (68109 / 1000000 : ℝ) := le_trans (Wb 48 1) (by norm_num)
  have W64 : w 64 ≤ (6029 / 200000 : ℝ) := le_trans (Wb 64 1) (by norm_num)
  have W88 : w 88 ≤ (11863 / 1000000 : ℝ) := le_trans (Wb 88 1) (by norm_num)
  have W96 : w 96 ≤ (4577 / 500000 : ℝ) := le_trans (Wb 96 1) (by norm_num)
  have W116 : w 116 ≤ (4813 / 1000000 : ℝ) := le_trans (Wb 116 0) (by norm_num)
  have W120 : w 120 ≤ (2133 / 500000 : ℝ) := le_trans (Wb 120 0) (by norm_num)
  have W156 : w 156 ≤ (827 / 500000 : ℝ) := le_trans (Wb 156 0) (by norm_num)
  have W172 : w 172 ≤ (289 / 250000 : ℝ) := le_trans (Wb 172 0) (by norm_num)
  have W180 : w 180 ≤ (977 / 1000000 : ℝ) := le_trans (Wb 180 0) (by norm_num)
  have W184 : w 184 ≤ (901 / 1000000 : ℝ) := le_trans (Wb 184 0) (by norm_num)
  have W196 : w 196 ≤ (89 / 125000 : ℝ) := le_trans (Wb 196 0) (by norm_num)
  have W220 : w 220 ≤ (463 / 1000000 : ℝ) := le_trans (Wb 220 0) (by norm_num)
  have W228 : w 228 ≤ (81 / 200000 : ℝ) := le_trans (Wb 228 0) (by norm_num)
  have W240 : w 240 ≤ (167 / 500000 : ℝ) := le_trans (Wb 240 0) (by norm_num)
  have hterm : ∀ k ∈ Finset.range 260, ((Lq29 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 260 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq29] <;> linarith [W0]
    by_cases e4 : k = 4
    · subst e4; rw [ha, v5]; norm_num [Lq29] <;> linarith [W4]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq29] <;> linarith [W8]
    by_cases e12 : k = 12
    · subst e12; rw [ha, v13]; norm_num [Lq29] <;> linarith [W12]
    by_cases e16 : k = 16
    · subst e16; rw [ha, v17]; norm_num [Lq29] <;> linarith [W16]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq29] <;> linarith [W24]
    by_cases e40 : k = 40
    · subst e40; rw [ha, v41]; norm_num [Lq29] <;> linarith [W40]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq29] <;> linarith [W48]
    by_cases e64 : k = 64
    · subst e64; rw [ha, v65]; norm_num [Lq29] <;> linarith [W64]
    by_cases e88 : k = 88
    · subst e88; rw [ha, v89]; norm_num [Lq29] <;> linarith [W88]
    by_cases e96 : k = 96
    · subst e96; rw [ha, v97]; norm_num [Lq29] <;> linarith [W96]
    by_cases e116 : k = 116
    · subst e116; rw [ha, v117]; norm_num [Lq29] <;> linarith [W116]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq29] <;> linarith [W120]
    by_cases e156 : k = 156
    · subst e156; rw [ha, v157]; norm_num [Lq29] <;> linarith [W156]
    by_cases e172 : k = 172
    · subst e172; rw [ha, v173]; norm_num [Lq29] <;> linarith [W172]
    by_cases e180 : k = 180
    · subst e180; rw [ha, v181]; norm_num [Lq29] <;> linarith [W180]
    by_cases e184 : k = 184
    · subst e184; rw [ha, v185]; norm_num [Lq29] <;> linarith [W184]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq29] <;> linarith [W196]
    by_cases e220 : k = 220
    · subst e220; rw [ha, v221]; norm_num [Lq29] <;> linarith [W220]
    by_cases e228 : k = 228
    · subst e228; rw [ha, v229]; norm_num [Lq29] <;> linarith [W228]
    by_cases e240 : k = 240
    · subst e240; rw [ha, v241]; norm_num [Lq29] <;> linarith [W240]
    have eL : Lq29 k = 0 := by simp [Lq29, e0, e4, e8, e12, e16, e24, e40, e48, e64, e88, e96, e116, e120, e156, e172, e180, e184, e196, e220, e228, e240]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn29 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 260, ((Lq29 k : ℚ) : ℝ) = (((2035207 / 250000 : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum29]
  have hS : ((((2035207 / 250000 : ℚ) : ℚ) : ℝ)) = (2035207 / 250000 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (6 : ℝ) ≤ ∑ k ∈ Finset.range 260, a k * w k
  linarith
theorem tail29 (c : ℝ) (h : (19 / 500 : ℝ) ≤ c) :
    (4 / c ^ 2) * Real.exp (-c) ^ (260 + 1) * (1 - Real.exp (-c))⁻¹ < 6 :=
  lt_of_le_of_lt (tail_num c (19 / 500 : ℝ) 260 (by norm_num) h)
    (by rw [show (260 + 1 : ℕ) = 3 * 87 from rfl, pow_mul]; norm_num)

theorem cb29 : (383 / 10000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 26912) ∧ (2 * Real.pi / Real.sqrt 26912) ≤ (3831 / 100000 : ℝ) := by
  have hs1 : (20506 / 125 : ℝ) ≤ Real.sqrt 26912 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 26912 ≤ (164049 / 1000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 26912 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

end HeadN

open HeadN in
/-- E29 HEAD CERTIFICATE (closed-form tail form): K = 260, lo = 6; c = 2π/√26912. -/
theorem E29_head :
    ∃ (K : ℕ) (lo : ℝ),
      lo ≤ ∑ k ∈ Finset.range K, (((⟨0, 0, 0, -(29 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-((2 * Real.pi / Real.sqrt 26912) * (k + 1) * t)) ∧
      (4 / (2 * Real.pi / Real.sqrt 26912) ^ 2) * Real.exp (-(2 * Real.pi / Real.sqrt 26912)) ^ (K + 1) * (1 - Real.exp (-(2 * Real.pi / Real.sqrt 26912)))⁻¹ < lo := by
  obtain ⟨h1, h2⟩ := cb29
  exact ⟨260, 6, head29 _ h1 h2, tail29 _ (by linarith)⟩

#print axioms E29_head

namespace HeadN

/-! ### E37: y² = x³ − 1369x, M = 43808, K = 300, lo = 22 -/
def chiT37 : List ℤ := [0, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1]
def chi37 (m : ℕ) : ℤ := chiT37.getD (m % 37) 0
def cF37 (m : ℕ) : ℤ := chi37 m * hcF m (Nat.sqrt m)
theorem jac37 (m : ℕ) : jacobiSym (m : ℤ) 37 = chi37 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((37 : ℕ) : ℤ)) = ((m % 37 : ℕ) : ℤ) := by omega
  have e2 : chi37 m = chi37 (m % 37) := by simp only [chi37, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 37 > 0)
  generalize m % 37 = r at hr ⊢
  interval_cases r <;> norm_num [chi37, chiT37]
theorem aval37 (m : ℕ) (hm : m ≠ 0) : (⟨0, 0, 0, -(37 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m = cF37 m := by
  have hW : (⟨0, 0, 0, -(37 ^ 2), 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -(((37 : ℕ) : ℚ) ^ 2), 0⟩ := by norm_num
  rw [hW, EnT.En_coeff_match 37 (by norm_num) (by norm_num) m hm, E32_LFunction_eq_hc, jac37, hc_fast]
  rfl
theorem cv37 : cF37 1 = 1 ∧ cF37 5 = 2 ∧ cF37 9 = -3 ∧ cF37 13 = -6 ∧ cF37 17 = -2 ∧ cF37 25 = -1 ∧ cF37 29 = 10 ∧ cF37 45 = -6 ∧ cF37 49 = -7 ∧ cF37 65 = -12 ∧ cF37 73 = -6 ∧ cF37 85 = -4 ∧ cF37 89 = -10 ∧ cF37 97 = -18 ∧ cF37 101 = -2 ∧ cF37 109 = -6 ∧ cF37 121 = -11 ∧ cF37 125 = -12 ∧ cF37 137 = -22 ∧ cF37 173 = -26 ∧ cF37 181 = -18 ∧ cF37 197 = -2 ∧ cF37 245 = -14 ∧ cF37 257 = -2 ∧ cF37 261 = -30 ∧ cF37 269 = -26 ∧ cF37 281 = -10 ∧ cF37 289 = -13 ∧ cF37 293 = -34 := by
  decide +kernel
theorem cn370 : ∀ m < 301, (m = 9 ∨ m = 13 ∨ m = 17 ∨ m = 25 ∨ m = 45 ∨ m = 49 ∨ m = 65 ∨ m = 73 ∨ m = 85 ∨ m = 89 ∨ m = 97 ∨ m = 101 ∨ m = 109 ∨ m = 121 ∨ m = 125 ∨ m = 137 ∨ m = 173 ∨ m = 181 ∨ m = 197 ∨ m = 245 ∨ m = 257 ∨ m = 261 ∨ m = 269 ∨ m = 281 ∨ m = 289 ∨ m = 293) ∨ 0 ≤ cF37 m := by
  decide +kernel
theorem cn37 : ∀ m < 301, m ≠ 9 → m ≠ 13 → m ≠ 17 → m ≠ 25 → m ≠ 45 → m ≠ 49 → m ≠ 65 → m ≠ 73 → m ≠ 85 → m ≠ 89 → m ≠ 97 → m ≠ 101 → m ≠ 109 → m ≠ 121 → m ≠ 125 → m ≠ 137 → m ≠ 173 → m ≠ 181 → m ≠ 197 → m ≠ 245 → m ≠ 257 → m ≠ 261 → m ≠ 269 → m ≠ 281 → m ≠ 289 → m ≠ 293 → 0 ≤ cF37 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  rcases cn370 m hm with h | h
  · omega
  · exact h
def Lq37 (k : ℕ) : ℚ := if k = 0 then (56279437 / 1000000 : ℚ) else if k = 4 then (2473949 / 250000 : ℚ) else if k = 8 then (-16140909 / 1000000 : ℚ) else if k = 12 then (-4189131 / 250000 : ℚ) else if k = 16 then (-819363 / 250000 : ℚ) else if k = 24 then (-745357 / 1000000 : ℚ) else if k = 28 then (447 / 400 : ℚ) else if k = 44 then (-509709 / 500000 : ℚ) else if k = 48 then (-11781 / 12500 : ℚ) else if k = 64 then (-183051 / 250000 : ℚ) else if k = 72 then (-5247 / 20000 : ℚ) else if k = 84 then (-7017 / 62500 : ℚ) else if k = 88 then (-12259 / 50000 : ℚ) else if k = 96 then (-171063 / 500000 : ℚ) else if k = 100 then (-3371 / 100000 : ℚ) else if k = 108 then (-40269 / 500000 : ℚ) else if k = 120 then (-107877 / 1000000 : ℚ) else if k = 124 then (-2667 / 25000 : ℚ) else if k = 136 then (-71973 / 500000 : ℚ) else if k = 172 then (-3679 / 50000 : ℚ) else if k = 180 then (-27 / 625 : ℚ) else if k = 196 then (-11 / 3125 : ℚ) else if k = 244 then (-1099 / 100000 : ℚ) else if k = 256 then (-41 / 31250 : ℚ) else if k = 260 then (-1857 / 100000 : ℚ) else if k = 268 then (-7189 / 500000 : ℚ) else if k = 280 then (-469 / 100000 : ℚ) else if k = 288 then (-2743 / 500000 : ℚ) else if k = 292 then (-6817 / 500000 : ℚ) else 0
theorem Lsum37 : ∑ k ∈ Finset.range 300, Lq37 k = (521087 / 20000 : ℚ) := by
  decide +kernel
theorem head37 (c : ℝ) (hc1 : (3001 / 100000 : ℝ) ≤ c) (hc2 : c ≤ (1501 / 50000 : ℝ)) :
    (22 : ℝ) ≤ ∑ k ∈ Finset.range 300, (((⟨0, 0, 0, -(37 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((⟨0, 0, 0, -(37 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF37 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval37 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v5, v9, v13, v17, v25, v29, v45, v49, v65, v73, v85, v89, v97, v101, v109, v121, v125, v137, v173, v181, v197, v245, v257, v261, v269, v281, v289, v293⟩ := cv37
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (3001 / 100000 : ℝ) + (((k : ℝ) + 1) * (3001 / 100000 : ℝ)) ^ 2 / 2)) *
      (((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (((k : ℝ) + 1) * (3001 / 100000 : ℝ)) +
        (3 / 2) / (2 ^ j * (((k : ℝ) + 1) * (3001 / 100000 : ℝ)) ^ 2)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wU (c * (k + 1)) (((k : ℝ) + 1) * (3001 / 100000 : ℝ)) j (by positivity) (by nlinarith)
  have Lb : ∀ k j : ℕ, ((k : ℝ) + 1) * (1501 / 50000 : ℝ) * 2 ^ j ≤ 8 →
      (j : ℝ) * (6931471803 / 10 ^ 10) * (1 - ((k : ℝ) + 1) * (1501 / 50000 : ℝ) * 2 ^ j / 8) ^ 8 / (((k : ℝ) + 1) * (1501 / 50000 : ℝ)) ≤ w k := by
    intro k j h8
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wL (c * (k + 1)) (((k : ℝ) + 1) * (1501 / 50000 : ℝ)) j (by positivity) (by nlinarith) h8
  have W0 : (56279437 / 1000000 : ℝ) ≤ w 0 := le_trans (by norm_num) (Lb 0 4 (by norm_num))
  have W4 : (2473949 / 500000 : ℝ) ≤ w 4 := le_trans (by norm_num) (Lb 4 2 (by norm_num))
  have W8 : w 8 ≤ (5380303 / 1000000 : ℝ) := le_trans (Wb 8 3) (by norm_num)
  have W12 : w 12 ≤ (1396377 / 500000 : ℝ) := le_trans (Wb 12 2) (by norm_num)
  have W16 : w 16 ≤ (819363 / 500000 : ℝ) := le_trans (Wb 16 2) (by norm_num)
  have W24 : w 24 ≤ (745357 / 1000000 : ℝ) := le_trans (Wb 24 2) (by norm_num)
  have W28 : (447 / 4000 : ℝ) ≤ w 28 := le_trans (by norm_num) (Lb 28 1 (by norm_num))
  have W44 : w 44 ≤ (169903 / 1000000 : ℝ) := le_trans (Wb 44 1) (by norm_num)
  have W48 : w 48 ≤ (1683 / 12500 : ℝ) := le_trans (Wb 48 1) (by norm_num)
  have W64 : w 64 ≤ (61017 / 1000000 : ℝ) := le_trans (Wb 64 1) (by norm_num)
  have W72 : w 72 ≤ (1749 / 40000 : ℝ) := le_trans (Wb 72 1) (by norm_num)
  have W84 : w 84 ≤ (7017 / 250000 : ℝ) := le_trans (Wb 84 1) (by norm_num)
  have W88 : w 88 ≤ (12259 / 500000 : ℝ) := le_trans (Wb 88 1) (by norm_num)
  have W96 : w 96 ≤ (19007 / 1000000 : ℝ) := le_trans (Wb 96 1) (by norm_num)
  have W100 : w 100 ≤ (3371 / 200000 : ℝ) := le_trans (Wb 100 1) (by norm_num)
  have W108 : w 108 ≤ (13423 / 1000000 : ℝ) := le_trans (Wb 108 1) (by norm_num)
  have W120 : w 120 ≤ (9807 / 1000000 : ℝ) := le_trans (Wb 120 1) (by norm_num)
  have W124 : w 124 ≤ (889 / 100000 : ℝ) := le_trans (Wb 124 1) (by norm_num)
  have W136 : w 136 ≤ (6543 / 1000000 : ℝ) := le_trans (Wb 136 0) (by norm_num)
  have W172 : w 172 ≤ (283 / 100000 : ℝ) := le_trans (Wb 172 0) (by norm_num)
  have W180 : w 180 ≤ (3 / 1250 : ℝ) := le_trans (Wb 180 0) (by norm_num)
  have W196 : w 196 ≤ (11 / 6250 : ℝ) := le_trans (Wb 196 0) (by norm_num)
  have W244 : w 244 ≤ (157 / 200000 : ℝ) := le_trans (Wb 244 0) (by norm_num)
  have W256 : w 256 ≤ (41 / 62500 : ℝ) := le_trans (Wb 256 0) (by norm_num)
  have W260 : w 260 ≤ (619 / 1000000 : ℝ) := le_trans (Wb 260 0) (by norm_num)
  have W268 : w 268 ≤ (553 / 1000000 : ℝ) := le_trans (Wb 268 0) (by norm_num)
  have W280 : w 280 ≤ (469 / 1000000 : ℝ) := le_trans (Wb 280 0) (by norm_num)
  have W288 : w 288 ≤ (211 / 500000 : ℝ) := le_trans (Wb 288 0) (by norm_num)
  have W292 : w 292 ≤ (401 / 1000000 : ℝ) := le_trans (Wb 292 0) (by norm_num)
  have hterm : ∀ k ∈ Finset.range 300, ((Lq37 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 300 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq37] <;> linarith [W0]
    by_cases e4 : k = 4
    · subst e4; rw [ha, v5]; norm_num [Lq37] <;> linarith [W4]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq37] <;> linarith [W8]
    by_cases e12 : k = 12
    · subst e12; rw [ha, v13]; norm_num [Lq37] <;> linarith [W12]
    by_cases e16 : k = 16
    · subst e16; rw [ha, v17]; norm_num [Lq37] <;> linarith [W16]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq37] <;> linarith [W24]
    by_cases e28 : k = 28
    · subst e28; rw [ha, v29]; norm_num [Lq37] <;> linarith [W28]
    by_cases e44 : k = 44
    · subst e44; rw [ha, v45]; norm_num [Lq37] <;> linarith [W44]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq37] <;> linarith [W48]
    by_cases e64 : k = 64
    · subst e64; rw [ha, v65]; norm_num [Lq37] <;> linarith [W64]
    by_cases e72 : k = 72
    · subst e72; rw [ha, v73]; norm_num [Lq37] <;> linarith [W72]
    by_cases e84 : k = 84
    · subst e84; rw [ha, v85]; norm_num [Lq37] <;> linarith [W84]
    by_cases e88 : k = 88
    · subst e88; rw [ha, v89]; norm_num [Lq37] <;> linarith [W88]
    by_cases e96 : k = 96
    · subst e96; rw [ha, v97]; norm_num [Lq37] <;> linarith [W96]
    by_cases e100 : k = 100
    · subst e100; rw [ha, v101]; norm_num [Lq37] <;> linarith [W100]
    by_cases e108 : k = 108
    · subst e108; rw [ha, v109]; norm_num [Lq37] <;> linarith [W108]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq37] <;> linarith [W120]
    by_cases e124 : k = 124
    · subst e124; rw [ha, v125]; norm_num [Lq37] <;> linarith [W124]
    by_cases e136 : k = 136
    · subst e136; rw [ha, v137]; norm_num [Lq37] <;> linarith [W136]
    by_cases e172 : k = 172
    · subst e172; rw [ha, v173]; norm_num [Lq37] <;> linarith [W172]
    by_cases e180 : k = 180
    · subst e180; rw [ha, v181]; norm_num [Lq37] <;> linarith [W180]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq37] <;> linarith [W196]
    by_cases e244 : k = 244
    · subst e244; rw [ha, v245]; norm_num [Lq37] <;> linarith [W244]
    by_cases e256 : k = 256
    · subst e256; rw [ha, v257]; norm_num [Lq37] <;> linarith [W256]
    by_cases e260 : k = 260
    · subst e260; rw [ha, v261]; norm_num [Lq37] <;> linarith [W260]
    by_cases e268 : k = 268
    · subst e268; rw [ha, v269]; norm_num [Lq37] <;> linarith [W268]
    by_cases e280 : k = 280
    · subst e280; rw [ha, v281]; norm_num [Lq37] <;> linarith [W280]
    by_cases e288 : k = 288
    · subst e288; rw [ha, v289]; norm_num [Lq37] <;> linarith [W288]
    by_cases e292 : k = 292
    · subst e292; rw [ha, v293]; norm_num [Lq37] <;> linarith [W292]
    have eL : Lq37 k = 0 := by simp [Lq37, e0, e4, e8, e12, e16, e24, e28, e44, e48, e64, e72, e84, e88, e96, e100, e108, e120, e124, e136, e172, e180, e196, e244, e256, e260, e268, e280, e288, e292]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn37 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 300, ((Lq37 k : ℚ) : ℝ) = (((521087 / 20000 : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum37]
  have hS : ((((521087 / 20000 : ℚ) : ℚ) : ℝ)) = (521087 / 20000 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (22 : ℝ) ≤ ∑ k ∈ Finset.range 300, a k * w k
  linarith
theorem tail37 (c : ℝ) (h : (3 / 100 : ℝ) ≤ c) :
    (4 / c ^ 2) * Real.exp (-c) ^ (300 + 1) * (1 - Real.exp (-c))⁻¹ < 22 :=
  lt_of_le_of_lt (tail_num c (3 / 100 : ℝ) 300 (by norm_num) h)
    (by rw [show (300 + 1 : ℕ) = 7 * 43 from rfl, pow_mul]; norm_num)

theorem cb37 : (3001 / 100000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 43808) ∧ (2 * Real.pi / Real.sqrt 43808) ≤ (1501 / 50000 : ℝ) := by
  have hs1 : (209303 / 1000 : ℝ) ≤ Real.sqrt 43808 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 43808 ≤ (26163 / 125 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 43808 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

end HeadN

open HeadN in
/-- E37 HEAD CERTIFICATE (closed-form tail form): K = 300, lo = 22; c = 2π/√43808. -/
theorem E37_head :
    ∃ (K : ℕ) (lo : ℝ),
      lo ≤ ∑ k ∈ Finset.range K, (((⟨0, 0, 0, -(37 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-((2 * Real.pi / Real.sqrt 43808) * (k + 1) * t)) ∧
      (4 / (2 * Real.pi / Real.sqrt 43808) ^ 2) * Real.exp (-(2 * Real.pi / Real.sqrt 43808)) ^ (K + 1) * (1 - Real.exp (-(2 * Real.pi / Real.sqrt 43808)))⁻¹ < lo := by
  obtain ⟨h1, h2⟩ := cb37
  exact ⟨300, 22, head37 _ h1 h2, tail37 _ (by linarith)⟩

#print axioms E37_head
