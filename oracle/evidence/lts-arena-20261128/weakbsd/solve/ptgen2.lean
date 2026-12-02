import Mathlib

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
