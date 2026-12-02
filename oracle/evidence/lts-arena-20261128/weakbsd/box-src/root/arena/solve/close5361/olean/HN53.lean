import HNCore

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

/-! ### E53: y² = x³ − 2809x, M = 89888, K = 450, lo = 60 -/
def chiT53 : List ℤ := [0, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1]
def chi53 (m : ℕ) : ℤ := chiT53.getD (m % 53) 0
def cF53 (m : ℕ) : ℤ := chi53 m * hcF m (Nat.sqrt m)
theorem jac53 (m : ℕ) : jacobiSym (m : ℤ) 53 = chi53 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((53 : ℕ) : ℤ)) = ((m % 53 : ℕ) : ℤ) := by omega
  have e2 : chi53 m = chi53 (m % 53) := by simp only [chi53, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 53 > 0)
  generalize m % 53 = r at hr ⊢
  interval_cases r <;> norm_num [chi53, chiT53]
theorem aval53 (m : ℕ) (hm : m ≠ 0) : (⟨0, 0, 0, -(53 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m = cF53 m := by
  have hW : (⟨0, 0, 0, -(53 ^ 2), 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -(((53 : ℕ) : ℚ) ^ 2), 0⟩ := by norm_num
  rw [hW, EnT.En_coeff_match 53 (by norm_num) (by norm_num) m hm, E32_LFunction_eq_hc, jac53, hc_fast]
  rfl
theorem cv53 : cF53 1 = 1 ∧ cF53 5 = 2 ∧ cF53 9 = -3 ∧ cF53 13 = 6 ∧ cF53 17 = 2 ∧ cF53 25 = -1 ∧ cF53 29 = -10 ∧ cF53 37 = -2 ∧ cF53 41 = -10 ∧ cF53 45 = -6 ∧ cF53 49 = -7 ∧ cF53 109 = -6 ∧ cF53 113 = -14 ∧ cF53 117 = -18 ∧ cF53 121 = -11 ∧ cF53 125 = -12 ∧ cF53 145 = -20 ∧ cF53 153 = -6 ∧ cF53 157 = -22 ∧ cF53 185 = -4 ∧ cF53 197 = -2 ∧ cF53 205 = -20 ∧ cF53 233 = -26 ∧ cF53 241 = -30 ∧ cF53 245 = -14 ∧ cF53 257 = -2 ∧ cF53 269 = -26 ∧ cF53 289 = -13 ∧ cF53 293 = -34 ∧ cF53 313 = -26 ∧ cF53 325 = -6 ∧ cF53 337 = -18 ∧ cF53 353 = -34 ∧ cF53 361 = -19 ∧ cF53 373 = -14 ∧ cF53 377 = -60 ∧ cF53 397 = -38 ∧ cF53 401 = -2 ∧ cF53 409 = -6 ∧ cF53 421 = -30 ∧ cF53 425 = -2 ∧ cF53 449 = -14 := by
  decide +kernel
def ul53 : List ℕ := [9, 25, 29, 37, 41, 45, 49, 109, 113, 117, 121, 125, 145, 153, 157, 185, 197, 205, 233, 241, 245, 257, 269, 289, 293, 313, 325, 337, 353, 361, 373, 377, 397, 401, 409, 421, 425, 449]
theorem cn530 : ∀ m < 451, m ∈ ul53 ∨ 0 ≤ cF53 m := by
  decide +kernel
theorem cn53 : ∀ m < 451, m ≠ 9 → m ≠ 25 → m ≠ 29 → m ≠ 37 → m ≠ 41 → m ≠ 45 → m ≠ 49 → m ≠ 109 → m ≠ 113 → m ≠ 117 → m ≠ 121 → m ≠ 125 → m ≠ 145 → m ≠ 153 → m ≠ 157 → m ≠ 185 → m ≠ 197 → m ≠ 205 → m ≠ 233 → m ≠ 241 → m ≠ 245 → m ≠ 257 → m ≠ 269 → m ≠ 289 → m ≠ 293 → m ≠ 313 → m ≠ 325 → m ≠ 337 → m ≠ 353 → m ≠ 361 → m ≠ 373 → m ≠ 377 → m ≠ 397 → m ≠ 401 → m ≠ 409 → m ≠ 421 → m ≠ 425 → m ≠ 449 → 0 ≤ cF53 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
  rcases cn530 m hm with h | h
  · simp only [ul53, List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · exact h
def Lq53 (k : ℕ) : ℚ := if k = 0 then (93909249 / 1000000 : ℚ) else if k = 4 then (8599923 / 500000 : ℚ) else if k = 8 then (-14501079 / 500000 : ℚ) else if k = 12 then (1182297 / 125000 : ℚ) else if k = 16 then (230551 / 125000 : ℚ) else if k = 24 then (-1554529 / 1000000 : ℚ) else if k = 28 then (-575649 / 50000 : ℚ) else if k = 36 then (-696179 / 500000 : ℚ) else if k = 40 then (-557223 / 100000 : ℚ) else if k = 44 then (-658989 / 250000 : ℚ) else if k = 48 then (-2466863 / 1000000 : ℚ) else if k = 108 then (-58161 / 250000 : ℚ) else if k = 112 then (-61103 / 125000 : ℚ) else if k = 116 then (-56781 / 100000 : ℚ) else if k = 120 then (-78617 / 250000 : ℚ) else if k = 124 then (-77949 / 250000 : ℚ) else if k = 144 then (-2093 / 6250 : ℚ) else if k = 152 then (-5349 / 62500 : ℚ) else if k = 156 then (-36311 / 125000 : ℚ) else if k = 184 then (-1611 / 50000 : ℚ) else if k = 196 then (-1291 / 100000 : ℚ) else if k = 204 then (-2801 / 25000 : ℚ) else if k = 232 then (-22997 / 250000 : ℚ) else if k = 240 then (-9393 / 100000 : ℚ) else if k = 244 then (-413 / 10000 : ℚ) else if k = 256 then (-2479 / 500000 : ℚ) else if k = 268 then (-13637 / 250000 : ℚ) else if k = 288 then (-20969 / 1000000 : ℚ) else if k = 292 then (-26061 / 500000 : ℚ) else if k = 312 then (-15613 / 500000 : ℚ) else if k = 324 then (-627 / 100000 : ℚ) else if k = 336 then (-8217 / 500000 : ℚ) else if k = 352 then (-408 / 15625 : ℚ) else if k = 360 then (-6707 / 500000 : ℚ) else if k = 372 then (-7 / 800 : ℚ) else if k = 376 then (-9 / 250 : ℚ) else if k = 396 then (-4693 / 250000 : ℚ) else if k = 400 then (-119 / 125000 : ℚ) else if k = 408 then (-663 / 250000 : ℚ) else if k = 420 then (-297 / 25000 : ℚ) else if k = 424 then (-191 / 250000 : ℚ) else if k = 448 then (-2177 / 500000 : ℚ) else 0
theorem Lsum53 : ∑ k ∈ Finset.range 450, Lq53 k = (32476873 / 500000 : ℚ) := by
  decide +kernel
theorem head53 (c : ℝ) (hc1 : (419 / 20000 : ℝ) ≤ c) (hc2 : c ≤ (131 / 6250 : ℝ)) :
    (60 : ℝ) ≤ ∑ k ∈ Finset.range 450, (((⟨0, 0, 0, -(53 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((⟨0, 0, 0, -(53 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF53 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval53 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v5, v9, v13, v17, v25, v29, v37, v41, v45, v49, v109, v113, v117, v121, v125, v145, v153, v157, v185, v197, v205, v233, v241, v245, v257, v269, v289, v293, v313, v325, v337, v353, v361, v373, v377, v397, v401, v409, v421, v425, v449⟩ := cv53
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (419 / 20000 : ℝ) + (((k : ℝ) + 1) * (419 / 20000 : ℝ)) ^ 2 / 2)) *
      (((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (((k : ℝ) + 1) * (419 / 20000 : ℝ)) +
        (3 / 2) / (2 ^ j * (((k : ℝ) + 1) * (419 / 20000 : ℝ)) ^ 2)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wU (c * (k + 1)) (((k : ℝ) + 1) * (419 / 20000 : ℝ)) j (by positivity) (by nlinarith)
  have Lb : ∀ k j : ℕ, ((k : ℝ) + 1) * (131 / 6250 : ℝ) * 2 ^ j ≤ 8 →
      (j : ℝ) * (6931471803 / 10 ^ 10) * (1 - ((k : ℝ) + 1) * (131 / 6250 : ℝ) * 2 ^ j / 8) ^ 8 / (((k : ℝ) + 1) * (131 / 6250 : ℝ)) ≤ w k := by
    intro k j h8
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wL (c * (k + 1)) (((k : ℝ) + 1) * (131 / 6250 : ℝ)) j (by positivity) (by nlinarith) h8
  have W0 : (93909249 / 1000000 : ℝ) ≤ w 0 := le_trans (by norm_num) (Lb 0 4 (by norm_num))
  have W4 : (8599923 / 1000000 : ℝ) ≤ w 4 := le_trans (by norm_num) (Lb 4 2 (by norm_num))
  have W8 : w 8 ≤ (4833693 / 500000 : ℝ) := le_trans (Wb 8 3) (by norm_num)
  have W12 : (394099 / 250000 : ℝ) ≤ w 12 := le_trans (by norm_num) (Lb 12 2 (by norm_num))
  have W16 : (230551 / 250000 : ℝ) ≤ w 16 := le_trans (by norm_num) (Lb 16 1 (by norm_num))
  have W24 : w 24 ≤ (1554529 / 1000000 : ℝ) := le_trans (Wb 24 2) (by norm_num)
  have W28 : w 28 ≤ (575649 / 500000 : ℝ) := le_trans (Wb 28 2) (by norm_num)
  have W36 : w 36 ≤ (696179 / 1000000 : ℝ) := le_trans (Wb 36 2) (by norm_num)
  have W40 : w 40 ≤ (557223 / 1000000 : ℝ) := le_trans (Wb 40 1) (by norm_num)
  have W44 : w 44 ≤ (219663 / 500000 : ℝ) := le_trans (Wb 44 1) (by norm_num)
  have W48 : w 48 ≤ (352409 / 1000000 : ℝ) := le_trans (Wb 48 1) (by norm_num)
  have W108 : w 108 ≤ (19387 / 500000 : ℝ) := le_trans (Wb 108 1) (by norm_num)
  have W112 : w 112 ≤ (8729 / 250000 : ℝ) := le_trans (Wb 112 1) (by norm_num)
  have W116 : w 116 ≤ (6309 / 200000 : ℝ) := le_trans (Wb 116 1) (by norm_num)
  have W120 : w 120 ≤ (7147 / 250000 : ℝ) := le_trans (Wb 120 1) (by norm_num)
  have W124 : w 124 ≤ (25983 / 1000000 : ℝ) := le_trans (Wb 124 1) (by norm_num)
  have W144 : w 144 ≤ (2093 / 125000 : ℝ) := le_trans (Wb 144 1) (by norm_num)
  have W152 : w 152 ≤ (1783 / 125000 : ℝ) := le_trans (Wb 152 1) (by norm_num)
  have W156 : w 156 ≤ (3301 / 250000 : ℝ) := le_trans (Wb 156 1) (by norm_num)
  have W184 : w 184 ≤ (1611 / 200000 : ℝ) := le_trans (Wb 184 1) (by norm_num)
  have W196 : w 196 ≤ (1291 / 200000 : ℝ) := le_trans (Wb 196 0) (by norm_num)
  have W204 : w 204 ≤ (2801 / 500000 : ℝ) := le_trans (Wb 204 0) (by norm_num)
  have W232 : w 232 ≤ (1769 / 500000 : ℝ) := le_trans (Wb 232 0) (by norm_num)
  have W240 : w 240 ≤ (3131 / 1000000 : ℝ) := le_trans (Wb 240 0) (by norm_num)
  have W244 : w 244 ≤ (59 / 20000 : ℝ) := le_trans (Wb 244 0) (by norm_num)
  have W256 : w 256 ≤ (2479 / 1000000 : ℝ) := le_trans (Wb 256 0) (by norm_num)
  have W268 : w 268 ≤ (1049 / 500000 : ℝ) := le_trans (Wb 268 0) (by norm_num)
  have W288 : w 288 ≤ (1613 / 1000000 : ℝ) := le_trans (Wb 288 0) (by norm_num)
  have W292 : w 292 ≤ (1533 / 1000000 : ℝ) := le_trans (Wb 292 0) (by norm_num)
  have W312 : w 312 ≤ (1201 / 1000000 : ℝ) := le_trans (Wb 312 0) (by norm_num)
  have W324 : w 324 ≤ (209 / 200000 : ℝ) := le_trans (Wb 324 0) (by norm_num)
  have W336 : w 336 ≤ (913 / 1000000 : ℝ) := le_trans (Wb 336 0) (by norm_num)
  have W352 : w 352 ≤ (12 / 15625 : ℝ) := le_trans (Wb 352 0) (by norm_num)
  have W360 : w 360 ≤ (353 / 500000 : ℝ) := le_trans (Wb 360 0) (by norm_num)
  have W372 : w 372 ≤ (1 / 1600 : ℝ) := le_trans (Wb 372 0) (by norm_num)
  have W376 : w 376 ≤ (3 / 5000 : ℝ) := le_trans (Wb 376 0) (by norm_num)
  have W396 : w 396 ≤ (247 / 500000 : ℝ) := le_trans (Wb 396 0) (by norm_num)
  have W400 : w 400 ≤ (119 / 250000 : ℝ) := le_trans (Wb 400 0) (by norm_num)
  have W408 : w 408 ≤ (221 / 500000 : ℝ) := le_trans (Wb 408 0) (by norm_num)
  have W420 : w 420 ≤ (99 / 250000 : ℝ) := le_trans (Wb 420 0) (by norm_num)
  have W424 : w 424 ≤ (191 / 500000 : ℝ) := le_trans (Wb 424 0) (by norm_num)
  have W448 : w 448 ≤ (311 / 1000000 : ℝ) := le_trans (Wb 448 0) (by norm_num)
  have hterm : ∀ k ∈ Finset.range 450, ((Lq53 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 450 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq53] <;> linarith [W0]
    by_cases e4 : k = 4
    · subst e4; rw [ha, v5]; norm_num [Lq53] <;> linarith [W4]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq53] <;> linarith [W8]
    by_cases e12 : k = 12
    · subst e12; rw [ha, v13]; norm_num [Lq53] <;> linarith [W12]
    by_cases e16 : k = 16
    · subst e16; rw [ha, v17]; norm_num [Lq53] <;> linarith [W16]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq53] <;> linarith [W24]
    by_cases e28 : k = 28
    · subst e28; rw [ha, v29]; norm_num [Lq53] <;> linarith [W28]
    by_cases e36 : k = 36
    · subst e36; rw [ha, v37]; norm_num [Lq53] <;> linarith [W36]
    by_cases e40 : k = 40
    · subst e40; rw [ha, v41]; norm_num [Lq53] <;> linarith [W40]
    by_cases e44 : k = 44
    · subst e44; rw [ha, v45]; norm_num [Lq53] <;> linarith [W44]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq53] <;> linarith [W48]
    by_cases e108 : k = 108
    · subst e108; rw [ha, v109]; norm_num [Lq53] <;> linarith [W108]
    by_cases e112 : k = 112
    · subst e112; rw [ha, v113]; norm_num [Lq53] <;> linarith [W112]
    by_cases e116 : k = 116
    · subst e116; rw [ha, v117]; norm_num [Lq53] <;> linarith [W116]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq53] <;> linarith [W120]
    by_cases e124 : k = 124
    · subst e124; rw [ha, v125]; norm_num [Lq53] <;> linarith [W124]
    by_cases e144 : k = 144
    · subst e144; rw [ha, v145]; norm_num [Lq53] <;> linarith [W144]
    by_cases e152 : k = 152
    · subst e152; rw [ha, v153]; norm_num [Lq53] <;> linarith [W152]
    by_cases e156 : k = 156
    · subst e156; rw [ha, v157]; norm_num [Lq53] <;> linarith [W156]
    by_cases e184 : k = 184
    · subst e184; rw [ha, v185]; norm_num [Lq53] <;> linarith [W184]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq53] <;> linarith [W196]
    by_cases e204 : k = 204
    · subst e204; rw [ha, v205]; norm_num [Lq53] <;> linarith [W204]
    by_cases e232 : k = 232
    · subst e232; rw [ha, v233]; norm_num [Lq53] <;> linarith [W232]
    by_cases e240 : k = 240
    · subst e240; rw [ha, v241]; norm_num [Lq53] <;> linarith [W240]
    by_cases e244 : k = 244
    · subst e244; rw [ha, v245]; norm_num [Lq53] <;> linarith [W244]
    by_cases e256 : k = 256
    · subst e256; rw [ha, v257]; norm_num [Lq53] <;> linarith [W256]
    by_cases e268 : k = 268
    · subst e268; rw [ha, v269]; norm_num [Lq53] <;> linarith [W268]
    by_cases e288 : k = 288
    · subst e288; rw [ha, v289]; norm_num [Lq53] <;> linarith [W288]
    by_cases e292 : k = 292
    · subst e292; rw [ha, v293]; norm_num [Lq53] <;> linarith [W292]
    by_cases e312 : k = 312
    · subst e312; rw [ha, v313]; norm_num [Lq53] <;> linarith [W312]
    by_cases e324 : k = 324
    · subst e324; rw [ha, v325]; norm_num [Lq53] <;> linarith [W324]
    by_cases e336 : k = 336
    · subst e336; rw [ha, v337]; norm_num [Lq53] <;> linarith [W336]
    by_cases e352 : k = 352
    · subst e352; rw [ha, v353]; norm_num [Lq53] <;> linarith [W352]
    by_cases e360 : k = 360
    · subst e360; rw [ha, v361]; norm_num [Lq53] <;> linarith [W360]
    by_cases e372 : k = 372
    · subst e372; rw [ha, v373]; norm_num [Lq53] <;> linarith [W372]
    by_cases e376 : k = 376
    · subst e376; rw [ha, v377]; norm_num [Lq53] <;> linarith [W376]
    by_cases e396 : k = 396
    · subst e396; rw [ha, v397]; norm_num [Lq53] <;> linarith [W396]
    by_cases e400 : k = 400
    · subst e400; rw [ha, v401]; norm_num [Lq53] <;> linarith [W400]
    by_cases e408 : k = 408
    · subst e408; rw [ha, v409]; norm_num [Lq53] <;> linarith [W408]
    by_cases e420 : k = 420
    · subst e420; rw [ha, v421]; norm_num [Lq53] <;> linarith [W420]
    by_cases e424 : k = 424
    · subst e424; rw [ha, v425]; norm_num [Lq53] <;> linarith [W424]
    by_cases e448 : k = 448
    · subst e448; rw [ha, v449]; norm_num [Lq53] <;> linarith [W448]
    have eL : Lq53 k = 0 := by simp [Lq53, e0, e4, e8, e12, e16, e24, e28, e36, e40, e44, e48, e108, e112, e116, e120, e124, e144, e152, e156, e184, e196, e204, e232, e240, e244, e256, e268, e288, e292, e312, e324, e336, e352, e360, e372, e376, e396, e400, e408, e420, e424, e448]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn53 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 450, ((Lq53 k : ℚ) : ℝ) = (((32476873 / 500000 : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum53]
  have hS : ((((32476873 / 500000 : ℚ) : ℚ) : ℝ)) = (32476873 / 500000 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (60 : ℝ) ≤ ∑ k ∈ Finset.range 450, a k * w k
  linarith
theorem tail53 (c : ℝ) (h : (209 / 10000 : ℝ) ≤ c) :
    (4 / c ^ 2) * Real.exp (-c) ^ (450 + 1) * (1 - Real.exp (-c))⁻¹ < 60 :=
  lt_of_le_of_lt (tail_num c (209 / 10000 : ℝ) 450 (by norm_num) h)
    (by rw [show (450 + 1 : ℕ) = 11 * 41 from rfl, pow_mul]; norm_num)

theorem cb53 : (419 / 20000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 89888) ∧ (2 * Real.pi / Real.sqrt 89888) ≤ (131 / 6250 : ℝ) := by
  have hs1 : (299813 / 1000 : ℝ) ≤ Real.sqrt 89888 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 89888 ≤ (149907 / 500 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 89888 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

end HeadN

open HeadN in
/-- E53 HEAD CERTIFICATE (closed-form tail form): K = 450, lo = 60; c = 2π/√89888. -/
theorem E53_head :
    ∃ (K : ℕ) (lo : ℝ),
      lo ≤ ∑ k ∈ Finset.range K, (((⟨0, 0, 0, -(53 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-((2 * Real.pi / Real.sqrt 89888) * (k + 1) * t)) ∧
      (4 / (2 * Real.pi / Real.sqrt 89888) ^ 2) * Real.exp (-(2 * Real.pi / Real.sqrt 89888)) ^ (K + 1) * (1 - Real.exp (-(2 * Real.pi / Real.sqrt 89888)))⁻¹ < lo := by
  obtain ⟨h1, h2⟩ := cb53
  exact ⟨450, 60, head53 _ h1 h2, tail53 _ (by linarith)⟩

#print axioms E53_head
