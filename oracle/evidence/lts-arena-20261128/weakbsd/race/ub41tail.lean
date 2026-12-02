

/-! /solve#6 step 2 (/thinkbigger): GAP B lower half, FULLY: finrank ℤ E5(ℚ) ≥ 1 for y² = x³ − 25x.
Doubling engine (2-adic) + Mathlib's group law + pigeonhole + sorry-free Mordell-Weil. -/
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

namespace E5R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -25, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -25, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := by unfold E; infer_instance

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 5 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E] at he
  linear_combination he

theorem v2_five : padicValRat 2 (5 : ℚ) = 0 := by
  rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 5 by norm_num)]

theorem slope_E (x y : ℚ) (hny : y ≠ E.negY x y) :
    E.slope x x y y = (3 * x ^ 2 - 5 ^ 2) / (2 * y) := by
  rw [Affine.slope_of_Y_ne rfl hny]
  simp only [E, Affine.negY]
  congr 1 <;> ring

theorem addX_E (x y : ℚ) (hny : y ≠ E.negY x y) :
    E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 5 ^ 2) / (2 * y)) ^ 2 - 2 * x := by
  rw [Affine.addX, slope_E x y hny]
  simp only [E]
  ring

/-- the 2-adic doubling step inside Mathlib's group law. -/
theorem dbl_step (x y : ℚ) (h : E.Nonsingular x y) (hv : padicValRat 2 x < 0) :
    ∃ (x' y' : ℚ) (h' : E.Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have he := eqn h
  have hy : y ≠ 0 := by
    rintro rfl
    have h3 : padicValRat 2 (x ^ 3) = padicValRat 2 (5 ^ 2 * x) := by
      have : x ^ 3 = 5 ^ 2 * x := by linear_combination -he
      rw [this]
    rw [padicValRat.pow, padicValRat.mul (by norm_num) hx0, padicValRat.pow, v2_five] at h3
    push_cast at h3; linarith
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  have hd := Point.add_self_of_Y_ne (h₁ := h) hny
  refine ⟨_, _, _, hd, ?_⟩
  rw [addX_E x y hny]
  exact dbl_v2' 5 x y (by norm_num) v2_five hy he hv

theorem P_ns : E.Nonsingular (-4) 6 := by
  rw [Affine.nonsingular_iff]
  refine ⟨by rw [Affine.equation_iff]; norm_num [E], ?_⟩
  left; norm_num [E]

/-- the base point P = (-4, 6). -/
noncomputable def P : E.Point := Point.some (-4) 6 P_ns

theorem v2_base : padicValRat 2 (1681 / 144 : ℚ) = -4 := by
  have h1681 : padicValRat 2 (1681 : ℚ) = 0 := by
    rw [show (1681 : ℚ) = ((1681 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 1681 by norm_num)]
  have h9 : padicValRat 2 (9 : ℚ) = 0 := by
    rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 9 by norm_num)]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (144 : ℚ) = 2 ^ 4 * 9 by norm_num, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h1681, h9, h2]
  norm_num

theorem chain (k : ℕ) : ∃ (x y : ℚ) (h : E.Nonsingular x y),
    (2 ^ (k + 1)) • P = Point.some x y h ∧ padicValRat 2 x = -4 - 2 * k := by
  induction k with
  | zero =>
    have hny : (6 : ℚ) ≠ E.negY (-4) 6 := by simp only [E, Affine.negY]; norm_num
    have hd := Point.add_self_of_Y_ne (h₁ := P_ns) hny
    refine ⟨_, _, _, by rw [pow_one, two_nsmul]; exact hd, ?_⟩
    rw [addX_E _ _ hny]
    norm_num
    exact v2_base
  | succ k ih =>
    obtain ⟨x, y, h, hk, hv⟩ := ih
    obtain ⟨x', y', h', hd, hv'⟩ := dbl_step x y h (by rw [hv]; push_cast; linarith)
    refine ⟨x', y', h', ?_, ?_⟩
    · rw [pow_succ, mul_nsmul, two_nsmul, hk, hd]
    · rw [hv', hv]; push_cast; ring

theorem not_torsion : ¬ IsOfFinAddOrder P := by
  intro hfin
  set N := addOrderOf P
  have hN : 0 < N := hfin.addOrderOf_pos
  -- pigeonhole on k ↦ 2^(k+1) mod N over k ∈ range (N+1)
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := Finset.range N) (f := fun k => 2 ^ (k + 1) % N)
    (by simp) (fun k _ => by simp [Nat.mod_lt _ hN])
  have hpt : (2 ^ (a + 1)) • P = (2 ^ (b + 1)) • P := by
    rw [← mod_addOrderOf_nsmul, ← mod_addOrderOf_nsmul (n := 2 ^ (b + 1))]
    exact congrArg (· • P) heq
  obtain ⟨xa, ya, ha', hka, hva⟩ := chain a
  obtain ⟨xb, yb, hb', hkb, hvb⟩ := chain b
  rw [hka, hkb] at hpt
  simp only [Point.some.injEq] at hpt
  rw [hpt.1] at hva
  rw [hva] at hvb
  have : (a : ℤ) = b := by linarith
  exact hab (by exact_mod_cast this)

/-- **GAP B, LOWER HALF: rank of y² = x³ − 25x is at least 1.** -/
theorem rank_pos : 1 ≤ Module.finrank ℤ E.Point := by
  haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
  by_contra h0
  push_neg at h0
  have h00 : Module.finrank ℤ E.Point = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h00
  obtain ⟨a, ha, haP⟩ := h00 P
  apply not_torsion
  exact (isOfFinAddOrder_iff_zsmul_eq_zero).2 ⟨a, ha, haP⟩

end E5R

#print axioms E5R.rank_pos
