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

/-! ### E61: y² = x³ − 3721x, M = 119072, K = 650, lo = 8 -/
def chiT61 : List ℤ := [0, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1]
def chi61 (m : ℕ) : ℤ := chiT61.getD (m % 61) 0
def cF61 (m : ℕ) : ℤ := chi61 m * hcF m (Nat.sqrt m)
theorem jac61 (m : ℕ) : jacobiSym (m : ℤ) 61 = chi61 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((61 : ℕ) : ℤ)) = ((m % 61 : ℕ) : ℤ) := by omega
  have e2 : chi61 m = chi61 (m % 61) := by simp only [chi61, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 61 > 0)
  generalize m % 61 = r at hr ⊢
  interval_cases r <;> norm_num [chi61, chiT61]
theorem aval61 (m : ℕ) (hm : m ≠ 0) : (⟨0, 0, 0, -(61 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m = cF61 m := by
  have hW : (⟨0, 0, 0, -(61 ^ 2), 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -(((61 : ℕ) : ℚ) ^ 2), 0⟩ := by norm_num
  rw [hW, EnT.En_coeff_match 61 (by norm_num) (by norm_num) m hm, E32_LFunction_eq_hc, jac61, hc_fast]
  rfl
theorem cv61 : cF61 1 = 1 ∧ cF61 5 = -2 ∧ cF61 9 = -3 ∧ cF61 13 = 6 ∧ cF61 17 = -2 ∧ cF61 25 = -1 ∧ cF61 29 = 10 ∧ cF61 37 = 2 ∧ cF61 41 = 10 ∧ cF61 45 = 6 ∧ cF61 49 = -7 ∧ cF61 53 = -14 ∧ cF61 65 = -12 ∧ cF61 73 = -6 ∧ cF61 89 = -10 ∧ cF61 113 = -14 ∧ cF61 117 = -18 ∧ cF61 121 = -11 ∧ cF61 137 = -22 ∧ cF61 145 = -20 ∧ cF61 157 = -22 ∧ cF61 185 = -4 ∧ cF61 197 = -2 ∧ cF61 205 = -20 ∧ cF61 221 = -12 ∧ cF61 233 = -26 ∧ cF61 241 = -30 ∧ cF61 261 = -30 ∧ cF61 269 = -26 ∧ cF61 281 = -10 ∧ cF61 289 = -13 ∧ cF61 293 = -34 ∧ cF61 313 = -26 ∧ cF61 325 = -6 ∧ cF61 333 = -6 ∧ cF61 337 = -18 ∧ cF61 361 = -19 ∧ cF61 369 = -30 ∧ cF61 373 = -14 ∧ cF61 397 = -38 ∧ cF61 401 = -2 ∧ cF61 405 = -18 ∧ cF61 421 = -30 ∧ cF61 433 = -34 ∧ cF61 449 = -14 ∧ cF61 457 = -42 ∧ cF61 485 = -36 ∧ cF61 493 = -20 ∧ cF61 505 = -4 ∧ cF61 529 = -23 ∧ cF61 545 = -12 ∧ cF61 557 = -38 ∧ cF61 577 = -2 ∧ cF61 613 = -34 ∧ cF61 625 = -19 ∧ cF61 629 = -4 ∧ cF61 637 = -42 ∧ cF61 641 = -50 := by
  decide +kernel
def ul61 : List ℕ := [5, 9, 17, 25, 49, 53, 65, 73, 89, 113, 117, 121, 137, 145, 157, 185, 197, 205, 221, 233, 241, 261, 269, 281, 289, 293, 313, 325, 333, 337, 361, 369, 373, 397, 401, 405, 421, 433, 449, 457, 485, 493, 505, 529, 545, 557, 577, 613, 625, 629, 637, 641]
theorem cn610 : ∀ m < 651, m ∈ ul61 ∨ 0 ≤ cF61 m := by
  decide +kernel
theorem cn61 : ∀ m < 651, m ≠ 5 → m ≠ 9 → m ≠ 17 → m ≠ 25 → m ≠ 49 → m ≠ 53 → m ≠ 65 → m ≠ 73 → m ≠ 89 → m ≠ 113 → m ≠ 117 → m ≠ 121 → m ≠ 137 → m ≠ 145 → m ≠ 157 → m ≠ 185 → m ≠ 197 → m ≠ 205 → m ≠ 221 → m ≠ 233 → m ≠ 241 → m ≠ 261 → m ≠ 269 → m ≠ 281 → m ≠ 289 → m ≠ 293 → m ≠ 313 → m ≠ 325 → m ≠ 333 → m ≠ 337 → m ≠ 361 → m ≠ 369 → m ≠ 373 → m ≠ 397 → m ≠ 401 → m ≠ 405 → m ≠ 421 → m ≠ 433 → m ≠ 449 → m ≠ 457 → m ≠ 485 → m ≠ 493 → m ≠ 505 → m ≠ 529 → m ≠ 545 → m ≠ 557 → m ≠ 577 → m ≠ 613 → m ≠ 625 → m ≠ 629 → m ≠ 637 → m ≠ 641 → 0 ≤ cF61 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51
  rcases cn610 m hm with h | h
  · simp only [ul61, List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · exact h
def Lq61 (k : ℕ) : ℚ := if k = 0 then (22631207 / 200000 : ℚ) else if k = 4 then (-28751477 / 500000 : ℚ) else if k = 8 then (-18273789 / 500000 : ℚ) else if k = 12 then (1603149 / 125000 : ℚ) else if k = 16 then (-1077811 / 125000 : ℚ) else if k = 24 then (-257443 / 125000 : ℚ) else if k = 28 then (13214 / 3125 : ℚ) else if k = 36 then (235207 / 500000 : ℚ) else if k = 40 then (177803 / 100000 : ℚ) else if k = 44 then (405471 / 500000 : ℚ) else if k = 48 then (-3545521 / 1000000 : ℚ) else if k = 52 then (-2899001 / 500000 : ℚ) else if k = 64 then (-36381 / 12500 : ℚ) else if k = 72 then (-532761 / 500000 : ℚ) else if k = 88 then (-103033 / 100000 : ℚ) else if k = 112 then (-7343 / 10000 : ℚ) else if k = 116 then (-213561 / 250000 : ℚ) else if k = 120 then (-47377 / 100000 : ℚ) else if k = 136 then (-330077 / 500000 : ℚ) else if k = 144 then (-25401 / 50000 : ℚ) else if k = 156 then (-220913 / 500000 : ℚ) else if k = 184 then (-12309 / 250000 : ℚ) else if k = 196 then (-1019 / 50000 : ℚ) else if k = 204 then (-9037 / 50000 : ℚ) else if k = 220 then (-1326 / 15625 : ℚ) else if k = 232 then (-38103 / 250000 : ℚ) else if k = 240 then (-3897 / 25000 : ℚ) else if k = 260 then (-11709 / 100000 : ℚ) else if k = 268 then (-45513 / 500000 : ℚ) else if k = 280 then (-2989 / 100000 : ℚ) else if k = 288 then (-35087 / 1000000 : ℚ) else if k = 292 then (-43639 / 500000 : ℚ) else if k = 312 then (-26221 / 500000 : ℚ) else if k = 324 then (-5271 / 500000 : ℚ) else if k = 332 then (-4821 / 500000 : ℚ) else if k = 336 then (-13833 / 500000 : ℚ) else if k = 360 then (-2831 / 125000 : ℚ) else if k = 368 then (-3297 / 100000 : ℚ) else if k = 372 then (-231 / 15625 : ℚ) else if k = 396 then (-15903 / 500000 : ℚ) else if k = 400 then (-807 / 500000 : ℚ) else if k = 404 then (-6993 / 500000 : ℚ) else if k = 420 then (-2019 / 100000 : ℚ) else if k = 432 then (-2057 / 100000 : ℚ) else if k = 448 then (-231 / 31250 : ℚ) else if k = 456 then (-5187 / 250000 : ℚ) else if k = 484 then (-711 / 50000 : ℚ) else if k = 492 then (-371 / 50000 : ℚ) else if k = 504 then (-339 / 250000 : ℚ) else if k = 528 then (-1311 / 200000 : ℚ) else if k = 544 then (-381 / 125000 : ℚ) else if k = 556 then (-2223 / 250000 : ℚ) else if k = 576 then (-41 / 100000 : ℚ) else if k = 612 then (-1377 / 250000 : ℚ) else if k = 624 then (-2869 / 1000000 : ℚ) else if k = 628 then (-147 / 250000 : ℚ) else if k = 636 then (-147 / 25000 : ℚ) else if k = 640 then (-137 / 20000 : ℚ) else 0
theorem Lsum61 : ∑ k ∈ Finset.range 650, Lq61 k = (9159881 / 1000000 : ℚ) := by
  decide +kernel
theorem head61 (c : ℝ) (hc1 : (91 / 5000 : ℝ) ≤ c) (hc2 : c ≤ (1821 / 100000 : ℝ)) :
    (8 : ℝ) ≤ ∑ k ∈ Finset.range 650, (((⟨0, 0, 0, -(61 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((⟨0, 0, 0, -(61 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF61 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval61 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v5, v9, v13, v17, v25, v29, v37, v41, v45, v49, v53, v65, v73, v89, v113, v117, v121, v137, v145, v157, v185, v197, v205, v221, v233, v241, v261, v269, v281, v289, v293, v313, v325, v333, v337, v361, v369, v373, v397, v401, v405, v421, v433, v449, v457, v485, v493, v505, v529, v545, v557, v577, v613, v625, v629, v637, v641⟩ := cv61
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (91 / 5000 : ℝ) + (((k : ℝ) + 1) * (91 / 5000 : ℝ)) ^ 2 / 2)) *
      (((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (((k : ℝ) + 1) * (91 / 5000 : ℝ)) +
        (3 / 2) / (2 ^ j * (((k : ℝ) + 1) * (91 / 5000 : ℝ)) ^ 2)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wU (c * (k + 1)) (((k : ℝ) + 1) * (91 / 5000 : ℝ)) j (by positivity) (by nlinarith)
  have Lb : ∀ k j : ℕ, ((k : ℝ) + 1) * (1821 / 100000 : ℝ) * 2 ^ j ≤ 8 →
      (j : ℝ) * (6931471803 / 10 ^ 10) * (1 - ((k : ℝ) + 1) * (1821 / 100000 : ℝ) * 2 ^ j / 8) ^ 8 / (((k : ℝ) + 1) * (1821 / 100000 : ℝ)) ≤ w k := by
    intro k j h8
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact wL (c * (k + 1)) (((k : ℝ) + 1) * (1821 / 100000 : ℝ)) j (by positivity) (by nlinarith) h8
  have W0 : (22631207 / 200000 : ℝ) ≤ w 0 := le_trans (by norm_num) (Lb 0 4 (by norm_num))
  have W4 : w 4 ≤ (28751477 / 1000000 : ℝ) := le_trans (Wb 4 4) (by norm_num)
  have W8 : w 8 ≤ (6091263 / 500000 : ℝ) := le_trans (Wb 8 3) (by norm_num)
  have W12 : (534383 / 250000 : ℝ) ≤ w 12 := le_trans (by norm_num) (Lb 12 2 (by norm_num))
  have W16 : w 16 ≤ (1077811 / 250000 : ℝ) := le_trans (Wb 16 3) (by norm_num)
  have W24 : w 24 ≤ (257443 / 125000 : ℝ) := le_trans (Wb 24 2) (by norm_num)
  have W28 : (6607 / 15625 : ℝ) ≤ w 28 := le_trans (by norm_num) (Lb 28 1 (by norm_num))
  have W36 : (235207 / 1000000 : ℝ) ≤ w 36 := le_trans (by norm_num) (Lb 36 1 (by norm_num))
  have W40 : (177803 / 1000000 : ℝ) ≤ w 40 := le_trans (by norm_num) (Lb 40 1 (by norm_num))
  have W44 : (135157 / 1000000 : ℝ) ≤ w 44 := le_trans (by norm_num) (Lb 44 1 (by norm_num))
  have W48 : w 48 ≤ (506503 / 1000000 : ℝ) := le_trans (Wb 48 1) (by norm_num)
  have W52 : w 52 ≤ (414143 / 1000000 : ℝ) := le_trans (Wb 52 1) (by norm_num)
  have W64 : w 64 ≤ (12127 / 50000 : ℝ) := le_trans (Wb 64 1) (by norm_num)
  have W72 : w 72 ≤ (177587 / 1000000 : ℝ) := le_trans (Wb 72 1) (by norm_num)
  have W88 : w 88 ≤ (103033 / 1000000 : ℝ) := le_trans (Wb 88 1) (by norm_num)
  have W112 : w 112 ≤ (1049 / 20000 : ℝ) := le_trans (Wb 112 1) (by norm_num)
  have W116 : w 116 ≤ (23729 / 500000 : ℝ) := le_trans (Wb 116 1) (by norm_num)
  have W120 : w 120 ≤ (4307 / 100000 : ℝ) := le_trans (Wb 120 1) (by norm_num)
  have W136 : w 136 ≤ (30007 / 1000000 : ℝ) := le_trans (Wb 136 1) (by norm_num)
  have W144 : w 144 ≤ (25401 / 1000000 : ℝ) := le_trans (Wb 144 1) (by norm_num)
  have W156 : w 156 ≤ (20083 / 1000000 : ℝ) := le_trans (Wb 156 1) (by norm_num)
  have W184 : w 184 ≤ (12309 / 1000000 : ℝ) := le_trans (Wb 184 1) (by norm_num)
  have W196 : w 196 ≤ (1019 / 100000 : ℝ) := le_trans (Wb 196 1) (by norm_num)
  have W204 : w 204 ≤ (9037 / 1000000 : ℝ) := le_trans (Wb 204 1) (by norm_num)
  have W220 : w 220 ≤ (221 / 31250 : ℝ) := le_trans (Wb 220 0) (by norm_num)
  have W232 : w 232 ≤ (2931 / 500000 : ℝ) := le_trans (Wb 232 0) (by norm_num)
  have W240 : w 240 ≤ (1299 / 250000 : ℝ) := le_trans (Wb 240 0) (by norm_num)
  have W260 : w 260 ≤ (3903 / 1000000 : ℝ) := le_trans (Wb 260 0) (by norm_num)
  have W268 : w 268 ≤ (3501 / 1000000 : ℝ) := le_trans (Wb 268 0) (by norm_num)
  have W280 : w 280 ≤ (2989 / 1000000 : ℝ) := le_trans (Wb 280 0) (by norm_num)
  have W288 : w 288 ≤ (2699 / 1000000 : ℝ) := le_trans (Wb 288 0) (by norm_num)
  have W292 : w 292 ≤ (2567 / 1000000 : ℝ) := le_trans (Wb 292 0) (by norm_num)
  have W312 : w 312 ≤ (2017 / 1000000 : ℝ) := le_trans (Wb 312 0) (by norm_num)
  have W324 : w 324 ≤ (1757 / 1000000 : ℝ) := le_trans (Wb 324 0) (by norm_num)
  have W332 : w 332 ≤ (1607 / 1000000 : ℝ) := le_trans (Wb 332 0) (by norm_num)
  have W336 : w 336 ≤ (1537 / 1000000 : ℝ) := le_trans (Wb 336 0) (by norm_num)
  have W360 : w 360 ≤ (149 / 125000 : ℝ) := le_trans (Wb 360 0) (by norm_num)
  have W368 : w 368 ≤ (1099 / 1000000 : ℝ) := le_trans (Wb 368 0) (by norm_num)
  have W372 : w 372 ≤ (33 / 31250 : ℝ) := le_trans (Wb 372 0) (by norm_num)
  have W396 : w 396 ≤ (837 / 1000000 : ℝ) := le_trans (Wb 396 0) (by norm_num)
  have W400 : w 400 ≤ (807 / 1000000 : ℝ) := le_trans (Wb 400 0) (by norm_num)
  have W404 : w 404 ≤ (777 / 1000000 : ℝ) := le_trans (Wb 404 0) (by norm_num)
  have W420 : w 420 ≤ (673 / 1000000 : ℝ) := le_trans (Wb 420 0) (by norm_num)
  have W432 : w 432 ≤ (121 / 200000 : ℝ) := le_trans (Wb 432 0) (by norm_num)
  have W448 : w 448 ≤ (33 / 62500 : ℝ) := le_trans (Wb 448 0) (by norm_num)
  have W456 : w 456 ≤ (247 / 500000 : ℝ) := le_trans (Wb 456 0) (by norm_num)
  have W484 : w 484 ≤ (79 / 200000 : ℝ) := le_trans (Wb 484 0) (by norm_num)
  have W492 : w 492 ≤ (371 / 1000000 : ℝ) := le_trans (Wb 492 0) (by norm_num)
  have W504 : w 504 ≤ (339 / 1000000 : ℝ) := le_trans (Wb 504 0) (by norm_num)
  have W528 : w 528 ≤ (57 / 200000 : ℝ) := le_trans (Wb 528 0) (by norm_num)
  have W544 : w 544 ≤ (127 / 500000 : ℝ) := le_trans (Wb 544 0) (by norm_num)
  have W556 : w 556 ≤ (117 / 500000 : ℝ) := le_trans (Wb 556 0) (by norm_num)
  have W576 : w 576 ≤ (41 / 200000 : ℝ) := le_trans (Wb 576 0) (by norm_num)
  have W612 : w 612 ≤ (81 / 500000 : ℝ) := le_trans (Wb 612 0) (by norm_num)
  have W624 : w 624 ≤ (151 / 1000000 : ℝ) := le_trans (Wb 624 0) (by norm_num)
  have W628 : w 628 ≤ (147 / 1000000 : ℝ) := le_trans (Wb 628 0) (by norm_num)
  have W636 : w 636 ≤ (7 / 50000 : ℝ) := le_trans (Wb 636 0) (by norm_num)
  have W640 : w 640 ≤ (137 / 1000000 : ℝ) := le_trans (Wb 640 0) (by norm_num)
  have hterm : ∀ k ∈ Finset.range 650, ((Lq61 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 650 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq61] <;> linarith [W0]
    by_cases e4 : k = 4
    · subst e4; rw [ha, v5]; norm_num [Lq61] <;> linarith [W4]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq61] <;> linarith [W8]
    by_cases e12 : k = 12
    · subst e12; rw [ha, v13]; norm_num [Lq61] <;> linarith [W12]
    by_cases e16 : k = 16
    · subst e16; rw [ha, v17]; norm_num [Lq61] <;> linarith [W16]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq61] <;> linarith [W24]
    by_cases e28 : k = 28
    · subst e28; rw [ha, v29]; norm_num [Lq61] <;> linarith [W28]
    by_cases e36 : k = 36
    · subst e36; rw [ha, v37]; norm_num [Lq61] <;> linarith [W36]
    by_cases e40 : k = 40
    · subst e40; rw [ha, v41]; norm_num [Lq61] <;> linarith [W40]
    by_cases e44 : k = 44
    · subst e44; rw [ha, v45]; norm_num [Lq61] <;> linarith [W44]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq61] <;> linarith [W48]
    by_cases e52 : k = 52
    · subst e52; rw [ha, v53]; norm_num [Lq61] <;> linarith [W52]
    by_cases e64 : k = 64
    · subst e64; rw [ha, v65]; norm_num [Lq61] <;> linarith [W64]
    by_cases e72 : k = 72
    · subst e72; rw [ha, v73]; norm_num [Lq61] <;> linarith [W72]
    by_cases e88 : k = 88
    · subst e88; rw [ha, v89]; norm_num [Lq61] <;> linarith [W88]
    by_cases e112 : k = 112
    · subst e112; rw [ha, v113]; norm_num [Lq61] <;> linarith [W112]
    by_cases e116 : k = 116
    · subst e116; rw [ha, v117]; norm_num [Lq61] <;> linarith [W116]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq61] <;> linarith [W120]
    by_cases e136 : k = 136
    · subst e136; rw [ha, v137]; norm_num [Lq61] <;> linarith [W136]
    by_cases e144 : k = 144
    · subst e144; rw [ha, v145]; norm_num [Lq61] <;> linarith [W144]
    by_cases e156 : k = 156
    · subst e156; rw [ha, v157]; norm_num [Lq61] <;> linarith [W156]
    by_cases e184 : k = 184
    · subst e184; rw [ha, v185]; norm_num [Lq61] <;> linarith [W184]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq61] <;> linarith [W196]
    by_cases e204 : k = 204
    · subst e204; rw [ha, v205]; norm_num [Lq61] <;> linarith [W204]
    by_cases e220 : k = 220
    · subst e220; rw [ha, v221]; norm_num [Lq61] <;> linarith [W220]
    by_cases e232 : k = 232
    · subst e232; rw [ha, v233]; norm_num [Lq61] <;> linarith [W232]
    by_cases e240 : k = 240
    · subst e240; rw [ha, v241]; norm_num [Lq61] <;> linarith [W240]
    by_cases e260 : k = 260
    · subst e260; rw [ha, v261]; norm_num [Lq61] <;> linarith [W260]
    by_cases e268 : k = 268
    · subst e268; rw [ha, v269]; norm_num [Lq61] <;> linarith [W268]
    by_cases e280 : k = 280
    · subst e280; rw [ha, v281]; norm_num [Lq61] <;> linarith [W280]
    by_cases e288 : k = 288
    · subst e288; rw [ha, v289]; norm_num [Lq61] <;> linarith [W288]
    by_cases e292 : k = 292
    · subst e292; rw [ha, v293]; norm_num [Lq61] <;> linarith [W292]
    by_cases e312 : k = 312
    · subst e312; rw [ha, v313]; norm_num [Lq61] <;> linarith [W312]
    by_cases e324 : k = 324
    · subst e324; rw [ha, v325]; norm_num [Lq61] <;> linarith [W324]
    by_cases e332 : k = 332
    · subst e332; rw [ha, v333]; norm_num [Lq61] <;> linarith [W332]
    by_cases e336 : k = 336
    · subst e336; rw [ha, v337]; norm_num [Lq61] <;> linarith [W336]
    by_cases e360 : k = 360
    · subst e360; rw [ha, v361]; norm_num [Lq61] <;> linarith [W360]
    by_cases e368 : k = 368
    · subst e368; rw [ha, v369]; norm_num [Lq61] <;> linarith [W368]
    by_cases e372 : k = 372
    · subst e372; rw [ha, v373]; norm_num [Lq61] <;> linarith [W372]
    by_cases e396 : k = 396
    · subst e396; rw [ha, v397]; norm_num [Lq61] <;> linarith [W396]
    by_cases e400 : k = 400
    · subst e400; rw [ha, v401]; norm_num [Lq61] <;> linarith [W400]
    by_cases e404 : k = 404
    · subst e404; rw [ha, v405]; norm_num [Lq61] <;> linarith [W404]
    by_cases e420 : k = 420
    · subst e420; rw [ha, v421]; norm_num [Lq61] <;> linarith [W420]
    by_cases e432 : k = 432
    · subst e432; rw [ha, v433]; norm_num [Lq61] <;> linarith [W432]
    by_cases e448 : k = 448
    · subst e448; rw [ha, v449]; norm_num [Lq61] <;> linarith [W448]
    by_cases e456 : k = 456
    · subst e456; rw [ha, v457]; norm_num [Lq61] <;> linarith [W456]
    by_cases e484 : k = 484
    · subst e484; rw [ha, v485]; norm_num [Lq61] <;> linarith [W484]
    by_cases e492 : k = 492
    · subst e492; rw [ha, v493]; norm_num [Lq61] <;> linarith [W492]
    by_cases e504 : k = 504
    · subst e504; rw [ha, v505]; norm_num [Lq61] <;> linarith [W504]
    by_cases e528 : k = 528
    · subst e528; rw [ha, v529]; norm_num [Lq61] <;> linarith [W528]
    by_cases e544 : k = 544
    · subst e544; rw [ha, v545]; norm_num [Lq61] <;> linarith [W544]
    by_cases e556 : k = 556
    · subst e556; rw [ha, v557]; norm_num [Lq61] <;> linarith [W556]
    by_cases e576 : k = 576
    · subst e576; rw [ha, v577]; norm_num [Lq61] <;> linarith [W576]
    by_cases e612 : k = 612
    · subst e612; rw [ha, v613]; norm_num [Lq61] <;> linarith [W612]
    by_cases e624 : k = 624
    · subst e624; rw [ha, v625]; norm_num [Lq61] <;> linarith [W624]
    by_cases e628 : k = 628
    · subst e628; rw [ha, v629]; norm_num [Lq61] <;> linarith [W628]
    by_cases e636 : k = 636
    · subst e636; rw [ha, v637]; norm_num [Lq61] <;> linarith [W636]
    by_cases e640 : k = 640
    · subst e640; rw [ha, v641]; norm_num [Lq61] <;> linarith [W640]
    have eL : Lq61 k = 0 := by simp [Lq61, e0, e4, e8, e12, e16, e24, e28, e36, e40, e44, e48, e52, e64, e72, e88, e112, e116, e120, e136, e144, e156, e184, e196, e204, e220, e232, e240, e260, e268, e280, e288, e292, e312, e324, e332, e336, e360, e368, e372, e396, e400, e404, e420, e432, e448, e456, e484, e492, e504, e528, e544, e556, e576, e612, e624, e628, e636, e640]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn61 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 650, ((Lq61 k : ℚ) : ℝ) = (((9159881 / 1000000 : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum61]
  have hS : ((((9159881 / 1000000 : ℚ) : ℚ) : ℝ)) = (9159881 / 1000000 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (8 : ℝ) ≤ ∑ k ∈ Finset.range 650, a k * w k
  linarith
theorem tail61 (c : ℝ) (h : (91 / 5000 : ℝ) ≤ c) :
    (4 / c ^ 2) * Real.exp (-c) ^ (650 + 1) * (1 - Real.exp (-c))⁻¹ < 8 :=
  lt_of_le_of_lt (tail_num c (91 / 5000 : ℝ) 650 (by norm_num) h)
    (by rw [show (650 + 1 : ℕ) = 7 * 93 from rfl, pow_mul]; norm_num)

theorem cb61 : (91 / 5000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 119072) ∧ (2 * Real.pi / Real.sqrt 119072) ≤ (1821 / 100000 : ℝ) := by
  have hs1 : (86267 / 250 : ℝ) ≤ Real.sqrt 119072 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 119072 ≤ (345069 / 1000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 119072 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

end HeadN

open HeadN in
/-- E61 HEAD CERTIFICATE (closed-form tail form): K = 650, lo = 8; c = 2π/√119072. -/
theorem E61_head :
    ∃ (K : ℕ) (lo : ℝ),
      lo ≤ ∑ k ∈ Finset.range K, (((⟨0, 0, 0, -(61 ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-((2 * Real.pi / Real.sqrt 119072) * (k + 1) * t)) ∧
      (4 / (2 * Real.pi / Real.sqrt 119072) ^ 2) * Real.exp (-(2 * Real.pi / Real.sqrt 119072)) ^ (K + 1) * (1 - Real.exp (-(2 * Real.pi / Real.sqrt 119072)))⁻¹ < lo := by
  obtain ⟨h1, h2⟩ := cb61
  exact ⟨650, 8, head61 _ h1 h2, tail61 _ (by linarith)⟩

#print axioms E61_head
