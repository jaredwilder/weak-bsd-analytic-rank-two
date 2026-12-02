
/- /solve#3 step 5 (/jspace): rank ≥ 1 for EVERY E_n carrying a point with v₂(x) < 0 - the race agent's
2-adic doubling engine generalized from n = 5 (v₂ n = 0) to any integer n (v₂ n ≥ 0). Closes the triangle
family's rank lower bound for even t. -/
theorem dbl_v2_gen (n x y : ℚ) (hn0 : n ≠ 0) (hn : 0 ≤ padicValRat 2 n) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (hv : padicValRat 2 x < 0) :
    padicValRat 2 (((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x) = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  set v := padicValRat 2 x
  have hid : ((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x = (x ^ 2 + n ^ 2) ^ 2 / (4 * y ^ 2) := by
    field_simp
    rw [h]; ring
  rw [hid]
  have hA : padicValRat 2 (x ^ 2) = 2 * v := by rw [padicValRat.pow]; push_cast; rfl
  have hB : padicValRat 2 (n ^ 2) = 2 * padicValRat 2 n := by rw [padicValRat.pow]; push_cast; ring
  have hAB0 : x ^ 2 + n ^ 2 ≠ 0 := by positivity
  have hAB : padicValRat 2 (x ^ 2 + n ^ 2) = 2 * v :=
    (padicValRat.add_eq_of_lt hAB0 (pow_ne_zero 2 hx0) (pow_ne_zero 2 hn0) (by rw [hA, hB]; linarith)).trans hA
  have hC : padicValRat 2 (x ^ 3) = 3 * v := by rw [padicValRat.pow]; push_cast; rfl
  have hD : padicValRat 2 (-(n ^ 2 * x)) = 2 * padicValRat 2 n + v := by
    rw [padicValRat.neg, padicValRat.mul (pow_ne_zero 2 hn0) hx0, hB]
  have hy2 : padicValRat 2 (y ^ 2) = 3 * v := by
    rw [h, sub_eq_add_neg]
    have hne : x ^ 3 + -(n ^ 2 * x) ≠ 0 := by rw [← sub_eq_add_neg, ← h]; exact pow_ne_zero 2 hy
    exact (padicValRat.add_eq_of_lt hne (pow_ne_zero 3 hx0) (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hn0) hx0))
      (by rw [hC, hD]; linarith)).trans hC
  rw [padicValRat.div (pow_ne_zero 2 hAB0) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)),
    padicValRat.pow, hAB, padicValRat.mul (by norm_num) (pow_ne_zero 2 hy), v2_four', hy2]
  push_cast; ring

namespace EnR
open WeierstrassCurve WeierstrassCurve.Affine

variable (n : ℤ)

theorem isElliptic (hn : n ≠ 0) : (EnQ n).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, EnQ_Δ]
  exact Ne.isUnit (by exact_mod_cast (show (64 * n ^ 6 : ℤ) ≠ 0 by positivity))

theorem eqn {x y : ℚ} (h : (EnQ n).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [EnQ] at he
  linear_combination he

theorem slope_En (x y : ℚ) (hny : y ≠ (EnQ n).toAffine.negY x y) :
    (EnQ n).toAffine.slope x x y y = (3 * x ^ 2 - (n : ℚ) ^ 2) / (2 * y) := by
  rw [Affine.slope_of_Y_ne rfl hny]
  simp only [EnQ, Affine.negY]
  push_cast
  congr 1 <;> ring

theorem addX_En (x y : ℚ) (hny : y ≠ (EnQ n).toAffine.negY x y) :
    (EnQ n).toAffine.addX x x ((EnQ n).toAffine.slope x x y y) =
      ((3 * x ^ 2 - (n : ℚ) ^ 2) / (2 * y)) ^ 2 - 2 * x := by
  rw [Affine.addX, slope_En n x y hny]
  simp only [EnQ]
  ring

theorem v2_n_nonneg (hn : n ≠ 0) : 0 ≤ padicValRat 2 (n : ℚ) := by
  rw [padicValRat.of_int]; exact_mod_cast Nat.zero_le _

theorem dbl_step (hn : n ≠ 0) (x y : ℚ) (h : (EnQ n).toAffine.Nonsingular x y) (hv : padicValRat 2 x < 0) :
    ∃ (x' y' : ℚ) (h' : (EnQ n).toAffine.Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have he := eqn n h
  have hy : y ≠ 0 := by
    rintro rfl
    have hx2 : x ^ 2 = (n : ℚ) ^ 2 := by
      have : x * (x ^ 2 - (n : ℚ) ^ 2) = 0 := by linear_combination -he
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hx0
      · linarith
    have h3 : padicValRat 2 (x ^ 2) = padicValRat 2 ((n : ℚ) ^ 2) := by rw [hx2]
    rw [padicValRat.pow, padicValRat.pow] at h3
    have := v2_n_nonneg n hn
    push_cast at h3; linarith
  have hny : y ≠ (EnQ n).toAffine.negY x y := by
    simp only [EnQ, Affine.negY]; intro h'; apply hy; push_cast at h'; linarith
  have hd := Point.add_self_of_Y_ne (h₁ := h) hny
  refine ⟨_, _, _, hd, ?_⟩
  rw [addX_En n x y hny]
  exact dbl_v2_gen n x y hn0 (v2_n_nonneg n hn) hy he hv

theorem chain (hn : n ≠ 0) (x0 y0 : ℚ) (h0 : (EnQ n).toAffine.Nonsingular x0 y0) (hv0 : padicValRat 2 x0 < 0)
    (k : ℕ) : ∃ (x y : ℚ) (h : (EnQ n).toAffine.Nonsingular x y),
      (2 ^ k) • Point.some x0 y0 h0 = Point.some x y h ∧ padicValRat 2 x = padicValRat 2 x0 - 2 * k := by
  induction k with
  | zero => exact ⟨x0, y0, h0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, y, h, hk, hv⟩ := ih
    obtain ⟨x', y', h', hd, hv'⟩ := dbl_step n hn x y h (by rw [hv]; push_cast; linarith)
    refine ⟨x', y', h', ?_, ?_⟩
    · rw [pow_succ, mul_nsmul, two_nsmul, hk, hd]
    · rw [hv', hv]; push_cast; ring

theorem not_torsion (hn : n ≠ 0) (x0 y0 : ℚ) (h0 : (EnQ n).toAffine.Nonsingular x0 y0)
    (hv0 : padicValRat 2 x0 < 0) : ¬ IsOfFinAddOrder (Point.some x0 y0 h0) := by
  intro hfin
  set N := addOrderOf (Point.some x0 y0 h0)
  have hN : 0 < N := hfin.addOrderOf_pos
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := Finset.range N) (f := fun k => 2 ^ k % N)
    (by simp) (fun k _ => by simp [Nat.mod_lt _ hN])
  have hpt : (2 ^ a) • Point.some x0 y0 h0 = (2 ^ b) • Point.some x0 y0 h0 := by
    rw [← mod_addOrderOf_nsmul, ← mod_addOrderOf_nsmul (n := 2 ^ b)]
    exact congrArg (· • Point.some x0 y0 h0) heq
  obtain ⟨xa, ya, ha', hka, hva⟩ := chain n hn x0 y0 h0 hv0 a
  obtain ⟨xb, yb, hb', hkb, hvb⟩ := chain n hn x0 y0 h0 hv0 b
  rw [hka, hkb] at hpt
  simp only [Point.some.injEq] at hpt
  rw [hpt.1] at hva
  rw [hva] at hvb
  have : (a : ℤ) = b := by linarith
  exact hab (by exact_mod_cast this)

/-- **rank E_n ≥ 1** for every n ≠ 0 whose curve carries a point with v₂(x) < 0. -/
theorem rank_pos (hn : n ≠ 0) (x0 y0 : ℚ) (h0 : (EnQ n).toAffine.Nonsingular x0 y0)
    (hv0 : padicValRat 2 x0 < 0) : 1 ≤ Module.finrank ℤ (EnQ n).toAffine.Point := by
  haveI := isElliptic n hn
  haveI : Module.Finite ℤ (EnQ n).toAffine.Point := mordell_weil_Q (EnQ n).toAffine
  by_contra h00
  push_neg at h00
  have h0' : Module.finrank ℤ (EnQ n).toAffine.Point = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h0'
  obtain ⟨a, ha, haP⟩ := h0' (Point.some x0 y0 h0)
  exact not_torsion n hn x0 y0 h0 hv0 ((isOfFinAddOrder_iff_zsmul_eq_zero).2 ⟨a, ha, haP⟩)
end EnR

#print axioms EnR.rank_pos
