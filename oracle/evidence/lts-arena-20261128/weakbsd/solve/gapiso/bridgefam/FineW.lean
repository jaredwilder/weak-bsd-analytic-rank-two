import E137Bridge
/-! bridgefam / FineW: base-r staircase bounds (both sides) for w(b) = ∫_(1,∞) log² t · e^{-bt},
sharp enough for the p = 761 head certificate (the base-2 envelopes w2_U / w2_L lose ~1.6x). -/
set_option maxHeartbeats 4000000
open MeasureTheory Set Filter

namespace FW

/-! ### upper staircase -/

noncomputable def stairU (ℓ r : ℝ) (I : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range I, (Ioi (r ^ j)).indicator (fun _ => ℓ ^ 2 * (2 * (j : ℝ) + 1)) t

theorem stairU_nonneg (ℓ r : ℝ) (I : ℕ) (t : ℝ) : 0 ≤ stairU ℓ r I t := by
  unfold stairU
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases h : t ∈ Ioi (r ^ j)
  · rw [indicator_of_mem h]; positivity
  · rw [indicator_of_notMem h]

theorem stairU_ge (ℓ r : ℝ) (hr : 1 < r) (hℓ : Real.log r ≤ ℓ) (t : ℝ) (ht : 1 < t) :
    ∀ I : ℕ, (t ≤ r ^ I → Real.log t ^ 2 ≤ stairU ℓ r I t) ∧
      (r ^ I < t → stairU ℓ r I t = ((I : ℝ) * ℓ) ^ 2) := by
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht.le
  intro I
  induction I with
  | zero =>
    refine ⟨fun h => absurd h (by simp; linarith), fun _ => by simp [stairU]⟩
  | succ I ih =>
    have hs : stairU ℓ r (I + 1) t = stairU ℓ r I t +
        (Ioi (r ^ I)).indicator (fun _ => ℓ ^ 2 * (2 * (I : ℝ) + 1)) t := by
      simp only [stairU, Finset.sum_range_succ]
    have hmono : r ^ I ≤ r ^ (I + 1) := pow_le_pow_right₀ hr.le (Nat.le_succ I)
    by_cases h : r ^ I < t
    · have heq : stairU ℓ r (I + 1) t = (((I + 1 : ℕ) : ℝ) * ℓ) ^ 2 := by
        rw [hs, ih.2 h, indicator_of_mem (show t ∈ Ioi (r ^ I) from h)]
        push_cast; ring
      refine ⟨fun h' => ?_, fun _ => heq⟩
      rw [heq]
      have h1 : Real.log t ≤ ((I + 1 : ℕ) : ℝ) * ℓ := by
        have h2 := Real.log_le_log (by linarith) h'
        rw [Real.log_pow] at h2
        have h3 : ((I + 1 : ℕ) : ℝ) * Real.log r ≤ ((I + 1 : ℕ) : ℝ) * ℓ :=
          mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _)
        linarith
      exact pow_le_pow_left₀ hlt h1 2
    · have hz : (Ioi (r ^ I)).indicator (fun _ => ℓ ^ 2 * (2 * (I : ℝ) + 1)) t = 0 :=
        indicator_of_notMem (show t ∉ Ioi (r ^ I) from h) _
      push_neg at h
      refine ⟨fun _ => ?_, fun h' => absurd h' (not_lt.mpr (le_trans h hmono))⟩
      rw [hs, hz, add_zero]
      exact ih.1 h

theorem w2_FU (b ℓ r : ℝ) (I : ℕ) (hb : 0 < b) (hr : 1 < r) (hℓ : Real.log r ≤ ℓ) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤
      (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j)) / b +
        Real.exp (-(b * r ^ I / 2)) * (4 * Real.exp (-(b / 2)) / (b / 2) ^ 3) := by
  have hb2 : 0 < b / 2 := by positivity
  have hR1 : (1 : ℝ) ≤ r ^ I := one_le_pow₀ hr.le
  set R := r ^ I with hR
  set c := Real.exp (-(b * R / 2)) with hc
  have hI : ∀ j ∈ Finset.range I, IntegrableOn
      ((Ioi (r ^ j)).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t))) (Ioi 1) :=
    fun j _ => ((integrableOn_exp_mul_Ioi (a := -b) (by linarith) 1).const_mul _).indicator measurableSet_Ioi
  have hfun : ∀ t, stairU ℓ r I t * Real.exp (-(b * t)) = ∑ j ∈ Finset.range I,
      (Ioi (r ^ j)).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t := by
    intro t
    rw [stairU, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hm : t ∈ Ioi (r ^ j)
    · rw [indicator_of_mem hm, indicator_of_mem hm, neg_mul]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
  have hsum : IntegrableOn (fun t => ∑ j ∈ Finset.range I,
      (Ioi (r ^ j)).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t) (Ioi 1) :=
    integrable_finset_sum _ hI
  have hsI : IntegrableOn (fun t => stairU ℓ r I t * Real.exp (-(b * t))) (Ioi 1) :=
    hsum.congr_fun (fun t _ => (hfun t).symm) measurableSet_Ioi
  have hval : ∫ t in Ioi (1 : ℝ), stairU ℓ r I t * Real.exp (-(b * t)) =
      (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j)) / b := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hfun t), integral_finset_sum _ hI, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (one_le_pow₀ hr.le : (1 : ℝ) ≤ r ^ j), integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -b < 0)]
    field_simp
  set T : ℝ → ℝ := fun t => c * (Real.log t ^ 2 * Real.exp (-((b / 2) * t))) with hT
  have hTi : IntegrableOn T (Ioi 1) := (B137.logsq_integrable (b / 2) hb2).const_mul c
  have hTI : IntegrableOn ((Ioi R).indicator T) (Ioi 1) := hTi.indicator measurableSet_Ioi
  have hT0 : ∀ t, 0 ≤ T t := fun t => by simp only [hT]; positivity
  have hTval : ∫ t in Ioi (1 : ℝ), (Ioi R).indicator T t ≤ c * (4 * Real.exp (-(b / 2)) / (b / 2) ^ 3) := by
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR1]
    have h1 : ∫ t in Ioi R, T t ≤ ∫ t in Ioi (1 : ℝ), T t :=
      setIntegral_mono_set hTi (Filter.Eventually.of_forall fun t => hT0 t)
        (Filter.Eventually.of_forall (Ioi_subset_Ioi hR1))
    refine le_trans h1 ?_
    simp only [hT]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (B137.w2_env (b / 2) hb2) (Real.exp_pos _).le
  have hmono : ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤
      ∫ t in Ioi (1 : ℝ), (stairU ℓ r I t * Real.exp (-(b * t)) + (Ioi R).indicator T t) := by
    refine setIntegral_mono_on (B137.logsq_integrable b hb) (hsI.add hTI) measurableSet_Ioi fun t ht => ?_
    have ht1 : (1 : ℝ) < t := ht
    have hE : 0 ≤ Real.exp (-(b * t)) := (Real.exp_pos _).le
    by_cases htR : t ≤ R
    · have hz : (Ioi R).indicator T t = 0 := indicator_of_notMem (show t ∉ Ioi R from not_lt.mpr htR) _
      rw [hz, add_zero]
      exact mul_le_mul_of_nonneg_right ((stairU_ge ℓ r hr hℓ t ht1 I).1 htR) hE
    · push_neg at htR
      rw [indicator_of_mem (show t ∈ Ioi R from htR)]
      have hS := mul_nonneg (stairU_nonneg ℓ r I t) hE
      have hsplit : Real.exp (-(b * t)) = Real.exp (-((b / 2) * t)) * Real.exp (-((b / 2) * t)) := by
        rw [← Real.exp_add]; ring_nf
      have hle : Real.exp (-((b / 2) * t)) ≤ c := by
        rw [hc]; apply Real.exp_le_exp.2; nlinarith
      have hL := sq_nonneg (Real.log t)
      have hp := (Real.exp_pos (-((b / 2) * t))).le
      have : Real.log t ^ 2 * Real.exp (-(b * t)) ≤ T t := by
        simp only [hT]; rw [hsplit]
        calc Real.log t ^ 2 * (Real.exp (-((b / 2) * t)) * Real.exp (-((b / 2) * t)))
            = Real.exp (-((b / 2) * t)) * (Real.log t ^ 2 * Real.exp (-((b / 2) * t))) := by ring
          _ ≤ c * (Real.log t ^ 2 * Real.exp (-((b / 2) * t))) :=
            mul_le_mul_of_nonneg_right hle (mul_nonneg hL hp)
      linarith
  rw [integral_add hsI hTI, hval] at hmono
  linarith

/-- e^{-x} ≤ 1 / (1 + y/N)^N for 0 ≤ y ≤ x. -/
theorem expneg_le_pow (x y : ℝ) (N : ℕ) (hN : 0 < N) (hy : 0 ≤ y) (h : y ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + y / N) ^ N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 1 + y / N ≤ Real.exp (y / N) := by
    have := Real.add_one_le_exp (y / N); linarith
  have h2 : (1 + y / N) ^ N ≤ Real.exp y := by
    calc (1 + y / N) ^ N ≤ Real.exp (y / N) ^ N := pow_le_pow_left₀ (by positivity) h1 N
      _ = Real.exp y := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h3 : Real.exp y ≤ Real.exp x := Real.exp_le_exp.2 h
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (le_trans h2 h3)

/-- numeric upper bound: b ≥ u > 0. -/
theorem w2_FUn (b u ℓ r : ℝ) (I N : ℕ) (hu : 0 < u) (h : u ≤ b) (hr : 1 < r) (hℓ : Real.log r ≤ ℓ)
    (hN : 0 < N) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤
      (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 / (1 + u * r ^ j / N) ^ N)) / u +
        (1 / (1 + u * r ^ I / 2 / N) ^ N) * (32 / u ^ 3) := by
  have hb : 0 < b := lt_of_lt_of_le hu h
  have hW := w2_FU b ℓ r I hb hr hℓ
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hS : ∀ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j) ≤
      ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 / (1 + u * r ^ j / N) ^ N) := by
    intro j _
    have hrj : (0 : ℝ) ≤ r ^ j := pow_nonneg hr0 j
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [neg_mul]
    exact expneg_le_pow _ _ N hN (by positivity) (mul_le_mul_of_nonneg_right h hrj)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j) :=
    Finset.sum_nonneg fun j _ => by positivity
  have hsum := Finset.sum_le_sum hS
  have t1 : (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j)) / b ≤
      (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 / (1 + u * r ^ j / N) ^ N)) / u :=
    div_le_div₀ (le_trans hS0 hsum) hsum hu h
  have hRI : (0 : ℝ) ≤ r ^ I := pow_nonneg hr0 I
  have t2 : Real.exp (-(b * r ^ I / 2)) ≤ 1 / (1 + u * r ^ I / 2 / N) ^ N :=
    expneg_le_pow _ _ N hN (by positivity) (by
      have := mul_le_mul_of_nonneg_right h hRI; linarith)
  have t3 : 4 * Real.exp (-(b / 2)) / (b / 2) ^ 3 ≤ 32 / u ^ 3 := by
    have he : Real.exp (-(b / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have e1 : 4 * Real.exp (-(b / 2)) / (b / 2) ^ 3 = 32 * Real.exp (-(b / 2)) / b ^ 3 := by
      field_simp; ring
    rw [e1]
    apply div_le_div₀ (by norm_num) (by nlinarith [Real.exp_pos (-(b / 2))]) (by positivity)
    exact pow_le_pow_left₀ hu.le h 3
  have t20 : 0 ≤ Real.exp (-(b * r ^ I / 2)) := (Real.exp_pos _).le
  have t30 : 0 ≤ 4 * Real.exp (-(b / 2)) / (b / 2) ^ 3 := by positivity
  have := mul_le_mul t2 t3 t30 (by positivity)
  linarith

/-! ### lower staircase, base r -/

noncomputable def stairL (ℓ r : ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, (Ioi (r ^ (j + 1))).indicator (fun _ => ℓ ^ 2 * (2 * (j : ℝ) + 1)) t

theorem stairL_le (ℓ r : ℝ) (hr : 1 < r) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ Real.log r) (t : ℝ) (ht : 0 < t) :
    ∀ J : ℕ, stairL ℓ r J t ≤ Real.log t ^ 2 ∧ (r ^ J < t → stairL ℓ r J t = ((J : ℝ) * ℓ) ^ 2) := by
  intro J
  induction J with
  | zero => exact ⟨by simp [stairL]; positivity, fun _ => by simp [stairL]⟩
  | succ J ih =>
    have hs : stairL ℓ r (J + 1) t = stairL ℓ r J t +
        (Ioi (r ^ (J + 1))).indicator (fun _ => ℓ ^ 2 * (2 * (J : ℝ) + 1)) t := by
      simp only [stairL, Finset.sum_range_succ]
    by_cases h : r ^ (J + 1) < t
    · have hJ : r ^ J < t := lt_of_le_of_lt (pow_le_pow_right₀ hr.le (Nat.le_succ J)) h
      have heq : stairL ℓ r (J + 1) t = (((J + 1 : ℕ) : ℝ) * ℓ) ^ 2 := by
        rw [hs, ih.2 hJ, indicator_of_mem (show t ∈ Ioi (r ^ (J + 1)) from h)]
        push_cast; ring
      refine ⟨?_, fun _ => heq⟩
      rw [heq]
      have h1 : ((J + 1 : ℕ) : ℝ) * ℓ ≤ Real.log (r ^ (J + 1)) := by
        rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _)
      have h2 : Real.log (r ^ (J + 1)) < Real.log t := Real.log_lt_log (by positivity) h
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · rw [hs, indicator_of_notMem (show t ∉ Ioi (r ^ (J + 1)) from h), add_zero]
      exact ⟨ih.1, fun h' => absurd h' h⟩

theorem w2_FL (b v ℓ r : ℝ) (J : ℕ) (hb : 0 < b) (h : b ≤ v) (hr : 1 < r) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ Real.log r) (hv8 : v * r ^ J ≤ 8) :
    (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 - v * r ^ (j + 1) / 8) ^ 8) / v ≤
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) := by
  have hv : 0 < v := lt_of_lt_of_le hb h
  have hI : ∀ j ∈ Finset.range J, IntegrableOn
      ((Ioi (r ^ (j + 1))).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t))) (Ioi 1) :=
    fun j _ => ((integrableOn_exp_mul_Ioi (a := -b) (by linarith) 1).const_mul _).indicator measurableSet_Ioi
  have hfun : ∀ t, stairL ℓ r J t * Real.exp (-(b * t)) = ∑ j ∈ Finset.range J,
      (Ioi (r ^ (j + 1))).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t := by
    intro t
    rw [stairL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hm : t ∈ Ioi (r ^ (j + 1))
    · rw [indicator_of_mem hm, indicator_of_mem hm, neg_mul]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
  have hsI : IntegrableOn (fun t => ∑ j ∈ Finset.range J,
      (Ioi (r ^ (j + 1))).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t) (Ioi 1) :=
    integrable_finset_sum _ hI
  have hval : ∫ t in Ioi (1 : ℝ), stairL ℓ r J t * Real.exp (-(b * t)) =
      (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1))) / b := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hfun t), integral_finset_sum _ hI, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (one_le_pow₀ hr.le : (1 : ℝ) ≤ r ^ (j + 1)), integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -b < 0)]
    field_simp
  have hst : (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1))) / b ≤
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) := by
    rw [← hval]
    refine setIntegral_mono_on ?_ (B137.logsq_integrable b hb) measurableSet_Ioi fun t ht => ?_
    · exact hsI.congr_fun (fun t _ => (hfun t).symm) measurableSet_Ioi
    · have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      exact mul_le_mul_of_nonneg_right (stairL_le ℓ r hr hℓ0 hℓ t ht0 J).1 (Real.exp_pos _).le
  refine le_trans ?_ hst
  have hr0 : (0 : ℝ) < r := by linarith
  have hterm : ∀ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 - v * r ^ (j + 1) / 8) ^ 8
      ≤ ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1)) := by
    intro j hj
    have hjJ : j + 1 ≤ J := Finset.mem_range.mp hj
    have hX0 : (0 : ℝ) < r ^ (j + 1) := by positivity
    have hXJ : v * r ^ (j + 1) ≤ 8 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hjJ) hv.le) hv8
    have hP0 : 0 ≤ 1 - v * r ^ (j + 1) / 8 := by linarith
    have e : Real.exp (-b * r ^ (j + 1)) = Real.exp (-(b * r ^ (j + 1)) / 8) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : 1 - v * r ^ (j + 1) / 8 ≤ Real.exp (-(b * r ^ (j + 1)) / 8) := by
      have := Real.add_one_le_exp (-(b * r ^ (j + 1)) / 8)
      have : b * r ^ (j + 1) ≤ v * r ^ (j + 1) := mul_le_mul_of_nonneg_right h hX0.le
      linarith
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 h1 8) (by positivity)
  have hS := Finset.sum_le_sum hterm
  have hS0 : 0 ≤ ∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1)) :=
    Finset.sum_nonneg fun j _ => by positivity
  calc (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 - v * r ^ (j + 1) / 8) ^ 8) / v
      ≤ (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1))) / v :=
        div_le_div_of_nonneg_right hS hv.le
    _ ≤ _ := div_le_div_of_nonneg_left hS0 hb h

/-! ### log (6/5) bounds -/

theorem log65_lo : (1822 / 10000 : ℝ) ≤ Real.log (6 / 5) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have e : Real.exp (1822 / 10000) = Real.exp (1822 / 10000 / 256) ^ 256 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp (1822 / 10000 / 256) ≤ 1 / (1 - 1822 / 10000 / 256) := by
    have := Real.add_one_le_exp (-(1822 / 10000 / 256))
    rw [Real.exp_neg] at this
    have hp := Real.exp_pos (1822 / 10000 / 256)
    rw [le_div_iff₀ (by norm_num)]
    have : (1 - 1822 / 10000 / 256) ≤ (Real.exp (1822 / 10000 / 256))⁻¹ := by linarith
    calc Real.exp (1822 / 10000 / 256) * (1 - 1822 / 10000 / 256)
        ≤ Real.exp (1822 / 10000 / 256) * (Real.exp (1822 / 10000 / 256))⁻¹ :=
          mul_le_mul_of_nonneg_left this hp.le
      _ = 1 := by field_simp
  rw [e]
  calc Real.exp (1822 / 10000 / 256) ^ 256 ≤ (1 / (1 - 1822 / 10000 / 256)) ^ 256 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h1 256
    _ ≤ 6 / 5 := by norm_num

theorem log65_hi : Real.log (6 / 5) ≤ (1825 / 10000 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : 1 + 1825 / 10000 / 256 ≤ Real.exp (1825 / 10000 / 256) := by
    have := Real.add_one_le_exp (1825 / 10000 / 256); linarith
  have e : Real.exp (1825 / 10000) = Real.exp (1825 / 10000 / 256) ^ 256 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (6 / 5 : ℝ) ≤ (1 + 1825 / 10000 / 256) ^ 256 := by norm_num
    _ ≤ Real.exp (1825 / 10000 / 256) ^ 256 := pow_le_pow_left₀ (by norm_num) h1 256

end FW

#print axioms FW.w2_FUn
#print axioms FW.w2_FL
#print axioms FW.log65_lo
#print axioms FW.log65_hi
