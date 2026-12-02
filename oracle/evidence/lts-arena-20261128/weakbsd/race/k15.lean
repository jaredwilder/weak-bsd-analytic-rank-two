import Mathlib
/-! KBK process r15: RANK ≥ 1 for EVERY curve y² = x³ + a x (a ∈ ℤ, a ≠ 0) carrying a rational point with
v₂(x) < 0 (generalises the peer's E_n chain from a = -n² to any a). Feeds the rank side of E5's isogeny partner
y² = x³ + 100x (point (9/4, 123/8)). -/

open WeierstrassCurve WeierstrassCurve.Affine

def AQ (a : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, (a : ℚ), 0⟩

theorem v2_four'' : padicValRat 2 (4 : ℚ) = 2 := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, h2]; norm_num

theorem v2_int_nonneg (a : ℤ) : 0 ≤ padicValRat 2 (a : ℚ) := by
  rw [padicValRat.of_int]; exact_mod_cast Nat.zero_le _

theorem dbl_v2_a (a : ℤ) (ha : a ≠ 0) (x y : ℚ) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 + a * x)
    (hv : padicValRat 2 x < 0) :
    padicValRat 2 (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  set v := padicValRat 2 x
  have hva := v2_int_nonneg a
  have hid : ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x = (x ^ 2 + -(a : ℚ)) ^ 2 / (4 * y ^ 2) := by
    field_simp
    rw [h]; ring
  rw [hid]
  have hA : padicValRat 2 (x ^ 2) = 2 * v := by rw [padicValRat.pow]; push_cast; rfl
  have hna : padicValRat 2 (-(a : ℚ)) = padicValRat 2 (a : ℚ) := padicValRat.neg _
  have hAB0 : x ^ 2 + -(a : ℚ) ≠ 0 := by
    intro h0
    have e : x ^ 2 = (a : ℚ) := by linear_combination h0
    have := congrArg (padicValRat 2) e
    rw [hA] at this
    linarith
  have hAB : padicValRat 2 (x ^ 2 + -(a : ℚ)) = 2 * v :=
    (padicValRat.add_eq_of_lt hAB0 (pow_ne_zero 2 hx0) (neg_ne_zero.mpr ha0) (by rw [hA, hna]; linarith)).trans hA
  have hC : padicValRat 2 (x ^ 3) = 3 * v := by rw [padicValRat.pow]; push_cast; rfl
  have hD : padicValRat 2 ((a : ℚ) * x) = padicValRat 2 (a : ℚ) + v := padicValRat.mul ha0 hx0
  have hy2 : padicValRat 2 (y ^ 2) = 3 * v := by
    rw [h]
    have hne : x ^ 3 + (a : ℚ) * x ≠ 0 := by rw [← h]; exact pow_ne_zero 2 hy
    exact (padicValRat.add_eq_of_lt hne (pow_ne_zero 3 hx0) (mul_ne_zero ha0 hx0)
      (by rw [hC, hD]; linarith)).trans hC
  rw [padicValRat.div (pow_ne_zero 2 hAB0) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)),
    padicValRat.pow, hAB, padicValRat.mul (by norm_num) (pow_ne_zero 2 hy), v2_four'', hy2]
  push_cast; ring

namespace AR
variable (a : ℤ)

theorem eqn {x y : ℚ} (h : (AQ a).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + (a : ℚ) * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [AQ] at he
  linear_combination he

theorem slope_A (x y : ℚ) (hny : y ≠ (AQ a).toAffine.negY x y) :
    (AQ a).toAffine.slope x x y y = (3 * x ^ 2 + (a : ℚ)) / (2 * y) := by
  rw [Affine.slope_of_Y_ne rfl hny]
  simp only [AQ, Affine.negY]
  congr 1 <;> ring

theorem addX_A (x y : ℚ) (hny : y ≠ (AQ a).toAffine.negY x y) :
    (AQ a).toAffine.addX x x ((AQ a).toAffine.slope x x y y) =
      ((3 * x ^ 2 + (a : ℚ)) / (2 * y)) ^ 2 - 2 * x := by
  rw [Affine.addX, slope_A a x y hny]
  simp only [AQ]
  ring

theorem dbl_step (ha : a ≠ 0) (x y : ℚ) (h : (AQ a).toAffine.Nonsingular x y) (hv : padicValRat 2 x < 0) :
    ∃ (x' y' : ℚ) (h' : (AQ a).toAffine.Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have he := eqn a h
  have hy : y ≠ 0 := by
    rintro rfl
    have hx2 : x ^ 2 = -(a : ℚ) := by
      have : x * (x ^ 2 + (a : ℚ)) = 0 := by linear_combination -he
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hx0
      · linarith
    have h3 := congrArg (padicValRat 2) hx2
    rw [padicValRat.pow, padicValRat.neg] at h3
    have := v2_int_nonneg a
    push_cast at h3; linarith
  have hny : y ≠ (AQ a).toAffine.negY x y := by
    simp only [AQ, Affine.negY]; intro h'; apply hy; linarith
  have hd := Point.add_self_of_Y_ne (h₁ := h) hny
  refine ⟨_, _, _, hd, ?_⟩
  rw [addX_A a x y hny]
  exact dbl_v2_a a ha x y hy he hv

theorem chain (ha : a ≠ 0) (x0 y0 : ℚ) (h0 : (AQ a).toAffine.Nonsingular x0 y0) (hv0 : padicValRat 2 x0 < 0)
    (k : ℕ) : ∃ (x y : ℚ) (h : (AQ a).toAffine.Nonsingular x y),
      (2 ^ k) • Point.some x0 y0 h0 = Point.some x y h ∧ padicValRat 2 x = padicValRat 2 x0 - 2 * k := by
  induction k with
  | zero => exact ⟨x0, y0, h0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, y, h, hk, hv⟩ := ih
    obtain ⟨x', y', h', hd, hv'⟩ := dbl_step a ha x y h (by rw [hv]; push_cast; linarith)
    refine ⟨x', y', h', ?_, ?_⟩
    · rw [pow_succ, mul_nsmul, two_nsmul, hk, hd]
    · rw [hv', hv]; push_cast; ring

theorem not_torsion (ha : a ≠ 0) (x0 y0 : ℚ) (h0 : (AQ a).toAffine.Nonsingular x0 y0)
    (hv0 : padicValRat 2 x0 < 0) : ¬ IsOfFinAddOrder (Point.some x0 y0 h0) := by
  intro hfin
  set N := addOrderOf (Point.some x0 y0 h0)
  have hN : 0 < N := hfin.addOrderOf_pos
  obtain ⟨b, hb, c, hc, hbc, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := Finset.range N) (f := fun k => 2 ^ k % N)
    (by simp) (fun k _ => by simp [Nat.mod_lt _ hN])
  have hpt : (2 ^ b) • Point.some x0 y0 h0 = (2 ^ c) • Point.some x0 y0 h0 := by
    rw [← mod_addOrderOf_nsmul, ← mod_addOrderOf_nsmul (n := 2 ^ c)]
    exact congrArg (· • Point.some x0 y0 h0) heq
  obtain ⟨xb, yb, hb', hkb, hvb⟩ := chain a ha x0 y0 h0 hv0 b
  obtain ⟨xc, yc, hc', hkc, hvc⟩ := chain a ha x0 y0 h0 hv0 c
  rw [hkb, hkc] at hpt
  simp only [Point.some.injEq] at hpt
  rw [hpt.1] at hvb
  rw [hvb] at hvc
  have : (b : ℤ) = c := by linarith
  exact hbc (by exact_mod_cast this)

/-- GENERAL: rank y² = x³ + a x ≥ 1 from one point with v₂(x) < 0 (given finite generation). -/
theorem rank_pos (ha : a ≠ 0) [Module.Finite ℤ (AQ a).toAffine.Point] (x0 y0 : ℚ)
    (h0 : (AQ a).toAffine.Nonsingular x0 y0) (hv0 : padicValRat 2 x0 < 0) :
    1 ≤ Module.finrank ℤ (AQ a).toAffine.Point := by
  by_contra h00
  push_neg at h00
  have h0' : Module.finrank ℤ (AQ a).toAffine.Point = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h0'
  obtain ⟨b, hb, hbP⟩ := h0' (Point.some x0 y0 h0)
  exact not_torsion a ha x0 y0 h0 hv0 ((isOfFinAddOrder_iff_zsmul_eq_zero).2 ⟨b, hb, hbP⟩)
end AR

/-- E5's 2-isogenous partner y² = x³ + 100x: the point (9/4, 123/8) (= 2·(5,25)) has v₂(x) = -2 < 0. -/
theorem W100_point : (AQ 100).toAffine.Nonsingular (9 / 4) (123 / 8) := by
  have hell : (AQ 100).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    exact Ne.isUnit (by simp [AQ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈])
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp only [AQ]
  norm_num

theorem W100_v2 : padicValRat 2 (9 / 4 : ℚ) < 0 := by
  rw [padicValRat.div (by norm_num) (by norm_num), v2_four'']
  have : padicValRat 2 (9 : ℚ) = 0 := by
    rw [show (9 : ℚ) = ((9 : ℤ) : ℚ) by norm_num, padicValRat.of_int]
    simp [padicValInt.eq_zero_of_not_dvd (show ¬ (2 : ℤ) ∣ 9 by decide)]
  rw [this]; norm_num

#print axioms AR.rank_pos
#print axioms W100_point
#print axioms W100_v2
