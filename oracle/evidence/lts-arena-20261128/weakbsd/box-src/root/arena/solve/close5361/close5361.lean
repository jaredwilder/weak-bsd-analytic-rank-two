import FamHB
import HN53
import HN61

set_option maxHeartbeats 4000000

/-- FULL RATIONAL 2-TORSION FOR THE WHOLE CONGRUENT FAMILY, any curve W = y² = x³ - n²x with n ≠ 0 over ℚ: the four
    points O, (0,0), (n,0), (-n,0) are distinct and each has order dividing 2 - the T2 input of En_data_gap for every n. -/
theorem En_two_torsion (W : WeierstrassCurve ℚ) (n : ℚ) (hn : n ≠ 0) (hW : W = ⟨0, 0, 0, -(n ^ 2), 0⟩) :
    ∃ T2 : Finset W.toAffine.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
  classical
  subst hW
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have hns : ∀ x : ℚ, x ^ 3 - n ^ 2 * x = 0 → 3 * x ^ 2 - n ^ 2 ≠ 0 →
      (WeierstrassCurve.toAffine (⟨0, 0, 0, -(n ^ 2), 0⟩ : WeierstrassCurve ℚ)).Nonsingular x 0 := by
    intro x hx hd
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; simp; linear_combination -hx, ?_⟩
    left; simp; intro h; apply hd; linear_combination -h
  have hO := hns 0 (by ring) (by simpa using hn2)
  have hP := hns n (by ring) (by intro h; apply hn2; linear_combination h / 2)
  have hM := hns (-n) (by ring) (by intro h; apply hn2; linear_combination h / 2)
  have two_tors : ∀ (x : ℚ) (h : (WeierstrassCurve.toAffine (⟨0, 0, 0, -(n ^ 2), 0⟩ : WeierstrassCurve ℚ)).Nonsingular x 0),
      (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x 0 h) = 0 := by
    intro x h
    rw [two_zsmul]
    have hneg : -(WeierstrassCurve.Affine.Point.some x 0 h) = WeierstrassCurve.Affine.Point.some x 0 h := by
      rw [WeierstrassCurve.Affine.Point.neg_some]; congr 1; simp [WeierstrassCurve.Affine.negY]
    nth_rewrite 2 [← hneg]
    exact add_neg_cancel _
  have hn' : n ≠ -n := by intro h; apply hn; linarith
  refine ⟨{0, .some 0 0 hO, .some n 0 hP, .some (-n) 0 hM}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; simp only [WeierstrassCurve.Affine.Point.some.injEq] at h; exact hn' h.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, WeierstrassCurve.Affine.Point.some.injEq, not_or]
      exact ⟨fun h => hn h.1.symm, fun h => hn (by linarith [h.1])⟩
    · simp
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact zsmul_zero 2
    · exact two_tors 0 hO
    · exact two_tors n hP
    · exact two_tors (-n) hM


section EnRSec
open WeierstrassCurve WeierstrassCurve.Affine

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


end EnRSec

namespace E53Desc

open WeierstrassCurve

namespace E53R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -2809, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -2809, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := by unfold E; infer_instance

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 53 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E] at he
  linear_combination he

end E53R

namespace E53R
open WeierstrassCurve WeierstrassCurve.Affine

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 53) (h3 : r3 ^ 2 = r1 ^ 2 + 53)
    (hns : E.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
  have h12 : r1 + r2 ≠ 0 := by
    intro h; have : r2 = -r1 := by linarith
    rw [this] at h2; nlinarith
  have h13 : r1 + r3 ≠ 0 := by
    intro h; have : r3 = -r1 := by linarith
    rw [this] at h3; nlinarith
  have h23 : r2 + r3 ≠ 0 := by
    intro h; have : r3 = -r2 := by linarith
    rw [this] at h3; nlinarith
  set xQ := r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3 with hxQ
  set yQ := (r1 + r2) * (r1 + r3) * (r2 + r3) with hyQdef
  have hyQ : yQ ≠ 0 := mul_ne_zero (mul_ne_zero h12 h13) h23
  -- Q on the curve: yQ² = xQ³ − 2809 xQ
  have hcurve : yQ ^ 2 = xQ ^ 3 - 2809 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 53)) * h2 + (xQ * (xQ - 53) + xQ * (r2 ^ 2 - (r1 ^ 2 - 53))) * h3
  have heq : E.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E]; linear_combination hcurve
  have hQ : E.Nonsingular xQ yQ := (E.equation_iff_nonsingular).1 heq
  -- the tangent slope at Q is r1 + r2 + r3
  have hslope : (3 * xQ ^ 2 - 2809) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 53) * h2 + (-2 * xQ + 53 - (r2 ^ 2 - (r1 ^ 2 - 53))) * h3
  have hny : yQ ≠ E.negY xQ yQ := by
    simp only [E, Affine.negY]; intro h; apply hyQ; linarith
  refine ⟨Point.some xQ yQ hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hny]
  have hl : E.slope xQ xQ yQ yQ = r1 + r2 + r3 := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    rw [div_eq_iff (by intro h; apply hyQ; linarith)]
    linear_combination hslope
  congr 1
  · rw [Affine.addX, hl]; simp only [E, hxQ]
    first | linear_combination h2 + h3 | linear_combination -h2 - h3
  · rw [Affine.addY, Affine.negAddY, Affine.addX, hl]; simp only [E, Affine.negY, hxQ, hyQdef]
    first | linear_combination (-(r1 + r2 + r3)) * h2 + (-(r1 + r2 + r3)) * h3 | linear_combination (r1 + r2 + r3) * h2 + (r1 + r2 + r3) * h3

/-- B2 kernel direction: x, x−53, x+53 squares ⇒ P ∈ 2E. -/
theorem halve (x y : ℚ) (h : E.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 53) (hr3 : r3 ^ 2 = x + 53) :
    ∃ Q : E.Point, Q + Q = Point.some x y h := by
  have he := eqn h
  have hy2 : y ^ 2 = (r1 * r2 * r3) ^ 2 := by rw [he]; rw [mul_pow, mul_pow, hr1, hr2, hr3]; ring
  have hsq : y = r1 * r2 * r3 ∨ y = -(r1 * r2 * r3) := sq_eq_sq_iff_eq_or_eq_neg.1 hy2
  subst hr1
  rcases hsq with hy | hy
  · subst hy
    exact halve_core r1 r2 r3 (by rw [hr2]) (by rw [hr3]) h
  · have hy' : y = (-r1) * r2 * r3 := by rw [hy]; ring
    subst hy'
    have := halve_core (-r1) r2 r3 (by rw [hr2]; ring) (by rw [hr3]; ring) (by simpa using h)
    simpa using this

end E53R

theorem chord_vieta (n x1 y1 x2 y2 : ℚ) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2) :
    let l := (y1 - y2) / (x1 - x2)
    let ν := y1 - l * x1
    let x3 := l ^ 2 - x1 - x2
    x1 * x2 * x3 = ν ^ 2 ∧ (x1 - n) * (x2 - n) * (x3 - n) = (l * n + ν) ^ 2 := by
  intro l ν x3
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  -- key: y2 = l*x2 + ν as well
  have hy2 : y2 = l * x2 + ν := by simp only [ν, l]; field_simp; ring
  -- the cubic minus the line square has roots x1, x2, x3
  have key : ∀ t : ℚ, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 = (t - x1) * (t - x2) * (t - x3) := by
    intro t
    -- compare coefficients: degree-2 coefficient gives x3; the rest from h1, h2
    have e1 : x1 ^ 3 - n ^ 2 * x1 - (l * x1 + ν) ^ 2 = 0 := by
      have : l * x1 + ν = y1 := by simp only [ν]; ring
      rw [this, ← h1]; ring
    have e2 : x2 ^ 3 - n ^ 2 * x2 - (l * x2 + ν) ^ 2 = 0 := by rw [← hy2, ← h2]; ring
    -- the polynomial P(t) - (t-x1)(t-x2)(t-x3) is of degree ≤ 1 (cubic and quadratic terms cancel)
    -- and vanishes at x1, x2 with x1 ≠ x2, hence identically
    have lin : ∀ t, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 - (t - x1) * (t - x2) * (t - x3) =
        (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * t + (-(ν ^ 2) + x1 * x2 * x3) := by
      intro t; simp only [x3]; ring
    have hA := lin x1
    have hB := lin x2
    rw [e1] at hA; rw [e2] at hB
    simp only [sub_self, mul_zero, zero_mul, sub_zero] at hA hB
    have hc : -(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0 := by
      have := hA.symm.trans hB
      have h' : (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
        linear_combination this
      rcases mul_eq_zero.mp h' with h | h
      · exact h
      · exact absurd h hd
    have hc0 : -(ν ^ 2) + x1 * x2 * x3 = 0 := by rw [hc, zero_mul, zero_add] at hA; linarith
    have := lin t
    rw [hc, hc0, zero_mul, zero_add] at this
    linarith
  constructor
  · have := key 0; ring_nf at this ⊢; linarith
  · have := key n; ring_nf at this ⊢; linarith

theorem card_quot_two_le_of_descent {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (δ : G →+ H) (hker : δ.ker = (zsmulAddGroupHom (α := G) 2).range)
    (S : Finset H) (himg : ∀ g, δ g ∈ S) :
    Nat.card (G ⧸ (zsmulAddGroupHom (α := G) 2).range) ≤ S.card := by
  classical
  rw [← hker]
  -- G / ker δ ≃ range δ ⊆ S
  have e := QuotientAddGroup.quotientKerEquivRange δ
  rw [Nat.card_congr e.toEquiv]
  have hsub : (δ.range : Set H) ⊆ (S : Set H) := by
    rintro _ ⟨g, rfl⟩; exact himg g
  calc Nat.card δ.range = Nat.card (δ.range : Set H) := rfl
    _ ≤ Nat.card (S : Set H) := Nat.card_mono (S.finite_toSet) hsub
    _ = S.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

namespace E53R
open WeierstrassCurve WeierstrassCurve.Affine

theorem double_squares (x y : ℚ) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 2809) / (2 * y)) ^ 2 ∧
      x3 - 53 = ((x ^ 2 - 106 * x - 2809) / (2 * y)) ^ 2 ∧
      x3 + 53 = ((x ^ 2 + 106 * x - 2809) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E.slope x x y y = (3 * x ^ 2 - 2809) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    congr 1 <;> ring
  have hX : E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 2809) / (2 * y)) ^ 2 - 2 * x := by
    rw [Affine.addX, hl]; simp [E]; ring
  rw [hX]
  have h2y : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  have gen : ∀ a b c : ℚ, a ^ 2 - 8 * x * y ^ 2 + 4 * c * y ^ 2 = b ^ 2 →
      (a / (2 * y)) ^ 2 - 2 * x + c = (b / (2 * y)) ^ 2 := by
    intro a b c hab
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 h2y)]
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    linear_combination hab
  refine ⟨?_, ?_, ?_⟩
  · have := gen (3 * x ^ 2 - 2809) (x ^ 2 + 2809) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 2809) (x ^ 2 - 106 * x - 2809) (-53)
      (by linear_combination (-(8 * x + 212)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 2809) (x ^ 2 + 106 * x - 2809) 53
      (by linear_combination (-(8 * x - 212)) * he)
    linear_combination this

end E53R

namespace E53D
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E53R.E.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-2809) else sq x, if x = 53 then sq 5618 else sq (x - 53))
end E53D

namespace E53D

theorem sq_mul (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq (a * b) = sq a + sq b := by
  unfold sq
  rw [dif_neg (mul_ne_zero ha hb), dif_neg ha, dif_neg hb, ← ofMul_mul, ← QuotientGroup.mk_mul]
  congr 2
  ext; simp

theorem sq_pow_two (s : ℚ) (hs : s ≠ 0) : sq (s ^ 2) = 0 := by
  unfold sq
  rw [dif_neg (pow_ne_zero 2 hs)]
  show Additive.ofMul _ = Additive.ofMul 1
  congr 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 s hs, by ext; simp⟩

theorem sq_self_add (a : ℚ) (ha : a ≠ 0) : sq a + sq a = 0 := by
  rw [← sq_mul a a ha ha, ← pow_two]; exact sq_pow_two a ha

/-- the generic chord step of δ in one coordinate: abc = s² ⇒ [c] = [a] + [b]. -/
theorem sq_chord (a b c s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a * b * c = s ^ 2) :
    sq c = sq a + sq b := by
  have hs : s ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
    rcases h with (h | h) | h <;> contradiction
  have h0 : sq a + sq b + sq c = 0 := by
    rw [← sq_mul a b ha hb, ← sq_mul (a * b) c (mul_ne_zero ha hb) hc, h]
    exact sq_pow_two s hs
  have hab := sq_self_add a ha
  have hbb := sq_self_add b hb
  have hsum : sq a + sq b + (sq a + sq b) = 0 := by
    calc sq a + sq b + (sq a + sq b) = (sq a + sq a) + (sq b + sq b) := by abel
      _ = 0 := by rw [hab, hbb, add_zero]
  calc sq c = -(sq a + sq b) := eq_neg_of_add_eq_zero_right h0
    _ = sq a + sq b := neg_eq_of_add_eq_zero_right hsum

end E53D

namespace E53D
open WeierstrassCurve WeierstrassCurve.Affine

theorem five_not_square (r : ℚ) : r ^ 2 ≠ 53 := by
  intro h
  have : IsSquare (53 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  first
  | (rw [Rat.isSquare_iff]; decide)
  | (rw [Rat.isSquare_iff]; norm_num)
  | (intro hs
     have hirr := (show Nat.Prime 53 by norm_num).irrational_sqrt
     obtain ⟨q, hq⟩ := hs
     apply hirr
     refine ⟨|q|, ?_⟩
     rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
     congr 1
     have : ((53 : ℚ) : ℝ) = ((q * q : ℚ) : ℝ) := by rw [hq]
     push_cast at this ⊢; rw [this]; ring)


theorem δ_self (x y : ℚ) (h : E53R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx53 : x ≠ 53) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx53, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx53))

/-- doubling: δ(2P) = 0 = δP + δP (generic x). -/
theorem δ_double (x y : ℚ) (h : E53R.E.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx53 : x ≠ 53) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx53]
  obtain ⟨x3, y3, h3, hsum, e0, e53, -⟩ := E53R.double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n53 : x3 ≠ 53 := by
    intro h53; rw [e0] at h53; exact five_not_square _ h53
  have n53' : x3 - 53 ≠ 0 := sub_ne_zero.2 n53
  simp only [δfun, if_neg n0, if_neg n53]
  have z0 : (x ^ 2 + 2809) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z53 : (x ^ 2 - 106 * x - 2809) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e53; simp at e53; exact n53' e53
  rw [e53, e0, sq_pow_two _ z0, sq_pow_two _ z53]; rfl

/-- inverse pair: δ(P + (-P)) = δ 0 = 0 = δP + δ(-P) (generic x). -/
theorem δ_neg_pair (x y : ℚ) (h : E53R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx53 : x ≠ 53) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx53, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx53))).symm

end E53D

namespace E53D

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha53 : a ≠ 53) (hb53 : b ≠ 53)
    (hab : a * b = -2809) (ht : (a - 53) * (b - 53) * (-53) = t ^ 2) :
    ((sq (-2809), sq (-53)) : Q2 × Q2) = (sq a, sq (a - 53)) + (sq b, sq (b - 53)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-2809) 2809 ha hb (by norm_num) ?_) ?_
  · show a * b * (-2809) = 2809 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha53) (sub_ne_zero.2 hb53) (by norm_num) ht

end E53D



/- /solve#6 step 19 kbk r1: the (53,0) chord class identity (twin of δ_origin_classes):
(x1-53)(x2-53) = 5618 (n_chord_vieta, n = 53) ⇒ δ(53,0) = (sq 53, sq 5618) = δP1 + δP2. -/
namespace E53D

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha53 : a ≠ 53) (hb53 : b ≠ 53)
    (hab : (a - 53) * (b - 53) = 5618) (hs : a * b * 53 = s ^ 2) :
    ((sq 53, sq 5618) : Q2 × Q2) = (sq a, sq (a - 53)) + (sq b, sq (b - 53)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 53 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 5618 5618 (sub_ne_zero.2 ha53) (sub_ne_zero.2 hb53) (by norm_num)
    (by rw [hab]; norm_num)

end E53D

theorem origin_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * x2 = y2 * x1) : x1 * x2 = -n ^ 2 := by
  set l := y1 / x1 with hl
  have hy1 : y1 = l * x1 := by rw [hl]; field_simp
  have hy2 : y2 = l * x2 := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hx1]; linear_combination -hcol
  have q1 : x1 ^ 2 - l ^ 2 * x1 - n ^ 2 = 0 := by
    have : x1 * (x1 ^ 2 - l ^ 2 * x1 - n ^ 2) = 0 := by rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx1
    · exact h
  have q2 : x2 ^ 2 - l ^ 2 * x2 - n ^ 2 = 0 := by
    have : x2 * (x2 ^ 2 - l ^ 2 * x2 - n ^ 2) = 0 := by rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx2
    · exact h
  have hsum : l ^ 2 = x1 + x2 := by
    have : (x1 - x2) * (x1 + x2 - l ^ 2) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination -h
  rw [hsum] at q1
  linear_combination -q1

/-! /solve#6 step 18 GENERAL shot at GAP B2.1a-torsion, the (n,0) twin: a line through (n,0) meets
y² = x³ − n²x again at x1, x2 with (x1 − n)(x2 − n) = 2n² (every congruent curve, every field). -/

theorem n_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ n) (hx2 : x2 ≠ n)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * (x2 - n) = y2 * (x1 - n)) : (x1 - n) * (x2 - n) = 2 * n ^ 2 := by
  have d1 : x1 - n ≠ 0 := sub_ne_zero.2 hx1
  have d2 : x2 - n ≠ 0 := sub_ne_zero.2 hx2
  set l := y1 / (x1 - n) with hl
  have hy1 : y1 = l * (x1 - n) := by rw [hl]; field_simp
  have hy2 : y2 = l * (x2 - n) := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff d1]; linear_combination -hcol
  have q1 : (x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2 = 0 := by
    have : (x1 - n) * ((x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2) = 0 := by
      rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d1
    · exact h
  have q2 : (x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2 = 0 := by
    have : (x2 - n) * ((x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2) = 0 := by
      rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d2
    · exact h
  have hsum : 3 * n - l ^ 2 = -((x1 - n) + (x2 - n)) := by
    have : (x1 - x2) * ((x1 - n) + (x2 - n) + (3 * n - l ^ 2)) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination h
  rw [hsum] at q1
  linear_combination -q1


namespace E53D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δfun_some (x y : ℚ) (h : E53R.E.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-2809) else sq x, if x = 53 then sq 5618 else sq (x - 53)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E53R.E.Nonsingular x1 y1) (h2 : E53R.E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a53 : x1 ≠ 53) (b0 : x2 ≠ 0) (b53 : x2 ≠ 53) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E53R.E.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E53R.E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E53R.E.addX x1 x2 (E53R.E.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E53R.E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 53 x1 y1 x2 y2 hx (E53R.eqn h1) (E53R.eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a53, if_neg b0, if_neg b53, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c53 : x3 ≠ 53 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c53]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 53 x1 y1 x2 y2 hx a0 b0 (E53R.eqn h1) (E53R.eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 53 + (y1 - l * x1)) a0 b0 a53 b53 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c53 : x3 = 53
    · rw [if_neg c0, if_pos c53, c53]
      rw [c53] at A B
      have hν : l * 53 + (y1 - l * x1) = 0 := by
        have : (l * 53 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 53) = y2 * (x1 - 53) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 53 x1 y1 x2 y2 hx a53 b53 (E53R.eqn h1) (E53R.eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a53 b53 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c53]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a53) (sub_ne_zero.2 b53) (sub_ne_zero.2 c53) B)

end E53D



/- /solve#6 step 21 (/winner) push: δ_add with the 2-torsion point T0 = (0,0) as a summand
(P generic, y ≠ 0): P + T0 = (-2809/x, ·) and δ(P + T0) = δP + δT0. -/
namespace E53D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_origin (x y : ℚ) (h : E53R.E.Nonsingular x y) (h0 : E53R.E.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a53 : x ≠ 53) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := E53R.eqn h
  have am53 : x ≠ -53 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E53R.E.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E53R.E.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E53R.E.addX x 0 (E53R.E.slope x 0 y 0) = -2809 / x := by
    rw [Affine.addX, hl]; simp [E53R.E]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-2809 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c53 : (-2809 / x : ℚ) ≠ 53 := by
    intro hc; apply am53; field_simp at hc; linarith
  have c53' : (-2809 / x : ℚ) - 53 ≠ 0 := sub_ne_zero.2 c53
  rw [if_neg c0, if_neg c53, if_neg a0, if_neg a53, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 53),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-2809) _ 2809 a0 (by norm_num) c0 ?_) ?_
  · show x * (-2809) * (-2809 / x) = 2809 ^ 2
    field_simp
  · show sq (-2809 / x - 53) = sq (x - 53) + sq (0 - 53)
    rw [show (0 : ℚ) - 53 = -53 by norm_num]
    refine sq_chord (x - 53) (-53) _ (53 * y / x) (sub_ne_zero.2 a53) (by norm_num) c53' ?_
    field_simp
    linear_combination (-53) * he

end E53D

theorem den_is_square (m e n Y : ℤ) (he : 0 < e) (hco : IsCoprime e m)
    (h : Y ^ 2 = e * (m * (m - n * e) * (m + n * e))) : ∃ a : ℤ, e = a ^ 2 := by
  have c1 : IsCoprime e (m - n * e) := by
    rw [show m - n * e = m + e * (-n) by ring]; exact hco.add_mul_left_right (-n)
  have c2 : IsCoprime e (m + n * e) := by
    rw [show m + n * e = m + e * n by ring]; exact hco.add_mul_left_right n
  have hc : IsCoprime e (m * (m - n * e) * (m + n * e)) := (hco.mul_right c1).mul_right c2
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h.symm
  · exact ⟨a, ha⟩
  · exfalso
    have : -a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
    omega

/-! COWBOY R3 (GAP B2.3, δ_image second coordinate): the generic square-class engine, and its use for
x − n: if (m−ne)·(m(m+ne)) = W², m, e coprime, then m − ne = ± g·s² with g ∣ 2n². -/

theorem square_class_of_mul (u V W K : ℤ) (hu : u ≠ 0) (h : W ^ 2 = u * V)
    (hdiv : ∀ g : ℤ, g ∣ u → g ∣ V → g ∣ K) :
    ∃ g s : ℤ, g ∣ K ∧ (u = g * s ^ 2 ∨ u = -(g * s ^ 2)) := by
  have hpos : 0 < Int.gcd u V := Int.gcd_pos_of_ne_zero_left V hu
  obtain ⟨g, m1, R1, hg, hgcd, hm1, hR1⟩ := Int.exists_gcd_one' hpos
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hgu : (g : ℤ) ∣ u := ⟨m1, by rw [hm1]; ring⟩
  have hgV : (g : ℤ) ∣ V := ⟨R1, by rw [hR1]; ring⟩
  have hgK := hdiv g hgu hgV
  have hW : W ^ 2 = (g : ℤ) ^ 2 * (m1 * R1) := by rw [h, hm1, hR1]; ring
  have hgW : (g : ℤ) ∣ W := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨m1 * R1, hW⟩
  obtain ⟨w, hw⟩ := hgW
  have hmR : m1 * R1 = w ^ 2 := by
    have : (g : ℤ) ^ 2 * (m1 * R1) = (g : ℤ) ^ 2 * w ^ 2 := by rw [← hW, hw]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) this
  obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hgcd hmR
  · exact ⟨g, s, hgK, Or.inl (by rw [hm1, hs]; ring)⟩
  · exact ⟨g, s, hgK, Or.inr (by rw [hm1, hs]; ring)⟩

theorem second_class (m n e W : ℤ) (hu : m - n * e ≠ 0) (hco : IsCoprime m e)
    (h : W ^ 2 = (m - n * e) * (m * (m + n * e))) :
    ∃ g s : ℤ, g ∣ 2 * n ^ 2 ∧ (m - n * e = g * s ^ 2 ∨ m - n * e = -(g * s ^ 2)) := by
  refine square_class_of_mul _ _ W _ hu h ?_
  intro g h1 h2
  have hce : IsCoprime (m - n * e) e := by
    rw [show m - n * e = m + (-n) * e by ring]
    exact (IsCoprime.add_mul_right_left_iff).2 hco
  have hge : IsCoprime g e := by
    obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
  have hd : g ∣ 2 * n ^ 2 * e ^ 2 := by
    have : 2 * n ^ 2 * e ^ 2 = m * (m + n * e) - (m - n * e) * (m + 2 * n * e) := by ring
    rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
  exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right hd

/-! COWBOY R4 (GAP B2.3, the cut that makes |image| ≤ 15): the conic u² − 2v² = 53 has NO rational
point (53-adic descent: 2 is not a square mod 53). Kills the class (1, 2) of the 2-descent of E53. -/

theorem mod53_key : ∀ a b : ZMod 53, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem no_int_sol : ∀ (k : ℕ) (U V W : ℤ), W.natAbs = k → U ^ 2 - 2 * V ^ 2 = 53 * W ^ 2 → W = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W hk h
    by_contra hW
    have hz : ((U : ZMod 53)) ^ 2 = 2 * ((V : ZMod 53)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 53)) h
      push_cast at this
      have h53 : ((53 : ℤ) : ZMod 53) = 0 := by decide
      simp only [Int.cast_ofNat] at h53
      rw [show ((53 : ZMod 53)) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this
    obtain ⟨hU, hV⟩ := mod53_key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = 53 * (U1 ^ 2 - 2 * V1 ^ 2) := by
      have h' : (53 : ℤ) * W ^ 2 = 53 * (53 * (U1 ^ 2 - 2 * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have h53W : (53 : ℤ) ∣ W := by
      have : (53 : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := h53W
    have h3 : U1 ^ 2 - 2 * V1 ^ 2 = 53 * W1 ^ 2 := by
      have h' : (53 : ℤ) * (U1 ^ 2 - 2 * V1 ^ 2) = 53 * (53 * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    have hlt : W1.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have : W1.natAbs ≠ 0 := by
        intro h0; apply hW; rw [Int.natAbs_eq_zero.1 h0]; ring
      simp; omega
    have := ih _ hlt U1 V1 W1 rfl h3
    apply hW; rw [this]; ring

theorem no_rat_conic (u v : ℚ) : u ^ 2 - 2 * v ^ 2 ≠ 53 := by
  intro h
  set d : ℤ := (u.den : ℤ) * v.den with hd
  have hd0 : (d : ℚ) ≠ 0 := by rw [hd]; push_cast; exact mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)
  have hu : u * d = (u.num * v.den : ℤ) := by
    rw [hd]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hv : v * d = (v.num * u.den : ℤ) := by
    rw [hd]; push_cast; rw [mul_comm (u.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have key : ((u.num * v.den : ℤ) : ℚ) ^ 2 - 2 * ((v.num * u.den : ℤ) : ℚ) ^ 2 = 53 * (d : ℚ) ^ 2 := by
    rw [← hu, ← hv]; linear_combination (d : ℚ) ^ 2 * h
  have keyZ : (u.num * v.den) ^ 2 - 2 * (v.num * u.den) ^ 2 = 53 * d ^ 2 := by exact_mod_cast key
  have := no_int_sol _ _ _ d rfl keyZ
  exact hd0 (by rw [this]; simp)



/- COWBOY R53 (GAP B2.3 on E53 itself): every affine point with y ≠ 0 has x = g·r² with g ∣ 2809 and
x − 53 = g'·r'² with g' ∣ 5618 (num/den clearing + den_is_square + square_class_of_mul). -/
namespace E53Img

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 2809 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 53 * x.den) * (x.num + 53 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 2809 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 2809 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 53 * x.den) * (x.num + 53 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 53 * x.den) * (x.num + 53 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem first_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 2809 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 2809 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 53 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - 53 * e) * (m + 53 * e))) Z 2809 hm0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 53 * e) * (m + 53 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 2809 * e ^ 2 := by
        have : 2809 * e ^ 2 = m * m - (m - 53 * e) * (m + 53 * e) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 m) h3
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hm0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp

theorem second_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 2809 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 5618 ∧ ∃ r : ℚ, r ≠ 0 ∧ x - 53 = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 53 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  have hu0 : m - 53 * e ≠ 0 := by
    intro h0
    have hx53 : x = 53 := by
      rw [hxe]; have : (m : ℚ) = 53 * e := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    apply hy; have : y ^ 2 = 0 := by rw [h, hx53]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul (m - 53 * e) (e * (m * (m + 53 * e))) Z 5618 hu0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 53 * e) e := by
        rw [show m - 53 * e = m + (-53) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 53 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 5618 * e ^ 2 := by
        have : 5618 * e ^ 2 = m * (m + 53 * e) - (m - 53 * e) * (m + 106 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hu0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hx53e : x - 53 = ((m - 53 * e : ℤ) : ℚ) / e := by
    rw [hxe]; push_cast; field_simp
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx53e, h', hea]; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx53e, h', hea]; push_cast; field_simp

end E53Img

namespace E53D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

theorem sq2809 : sq (2809 : ℚ) = sq 1 := by
  rw [show (2809 : ℚ) = 1 * 53 ^ 2 by norm_num, sq_scale 1 53 one_ne_zero (by norm_num)]
theorem sqm2809 : sq (-2809 : ℚ) = sq (-1) := by
  rw [show (-2809 : ℚ) = -1 * 53 ^ 2 by norm_num, sq_scale (-1) 53 (by norm_num) (by norm_num)]
theorem sq5618 : sq (5618 : ℚ) = sq 2 := by
  rw [show (5618 : ℚ) = 2 * 53 ^ 2 by norm_num, sq_scale 2 53 (by norm_num) (by norm_num)]
theorem sqm5618 : sq (-5618 : ℚ) = sq (-2) := by
  rw [show (-5618 : ℚ) = -2 * 53 ^ 2 by norm_num, sq_scale (-2) 53 (by norm_num) (by norm_num)]

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 1, sq 53), (sq 1, sq 106), (sq 53, sq 1), (sq 53, sq 2), (sq 53, sq 53), (sq 53, sq 106),
   (sq (-1), sq (-1)), (sq (-1), sq (-2)), (sq (-1), sq (-53)), (sq (-1), sq (-106)),
   (sq (-53), sq (-1)), (sq (-53), sq (-2)), (sq (-53), sq (-53)), (sq (-53), sq (-106))].toFinset

theorem S_card : S.card ≤ 15 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

set_option maxHeartbeats 8000000 in
theorem div2809 (g : ℤ) (hg : g ∣ 2809) : g = 1 ∨ g = -1 ∨ g = 53 ∨ g = -53 ∨ g = 2809 ∨ g = -2809 := by
  have hb : g.natAbs ≤ 2809 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -2809 ≤ g := by omega
  have h2 : g ≤ 2809 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 8000000 in
theorem div5618 (g : ℤ) (hg : g ∣ 5618) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 ∨ g = 53 ∨ g = -53 ∨ g = 106 ∨
    g = -106 ∨ g = 2809 ∨ g = -2809 ∨ g = 5618 ∨ g = -5618 := by
  have hb : g.natAbs ≤ 5618 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -5618 ≤ g := by omega
  have h2 : g ≤ 5618 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 4000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 2809 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 53)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx53 : x ≠ 53 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hprod : 0 ≤ x * (x - 53) * (x + 53) := by nlinarith [sq_nonneg y]
  have hA : 0 < x → 0 < x - 53 := by
    intro hx; by_contra hc; push_neg at hc
    have : x - 53 < 0 := lt_of_le_of_ne hc (sub_ne_zero.2 hx53)
    have h1 : x * (x - 53) < 0 := mul_neg_of_pos_of_neg hx this
    have h2 : x * (x - 53) * (x + 53) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  have hB : 0 < x - 53 → 0 < x := by intro h; linarith
  obtain ⟨g1, hg1, r1, hr1, hx1⟩ := E53Img.first_coord x y he hy
  obtain ⟨g2, hg2, r2, hr2, hx2⟩ := E53Img.second_coord x y he hy
  have p1 : 0 < r1 ^ 2 := by positivity
  have p2 : 0 < r2 ^ 2 := by positivity
  have g10 : (g1 : ℚ) ≠ 0 := by
    have : g1 ≠ 0 := by rintro rfl; norm_num at hg1
    exact_mod_cast this
  have g20 : (g2 : ℚ) ≠ 0 := by
    have : g2 ≠ 0 := by rintro rfl; norm_num at hg2
    exact_mod_cast this
  rw [hx2, hx1, sq_scale _ _ g10 hr1, sq_scale _ _ g20 hr2]
  rcases div2809 g1 hg1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases div5618 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  push_cast at hx1 hx2 ⊢ <;>
  first
  | (simp only [sq2809, sqm2809, sq5618, sqm5618, S]; simp; done)
  | (exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith)
  | (exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith)
  | (exfalso; exact no_rat_conic r1 r2 (by linarith))
  | (exfalso; exact no_rat_conic (53 * r1) r2 (by linarith))
  | (exfalso; exact no_rat_conic r1 (53 * r2) (by linarith))
  | (exfalso; exact no_rat_conic (53 * r1) (53 * r2) (by linarith))

end E53D



/- COWBOY R7: GAP B2 CLOSED - δ is a homomorphism on ALL of E53(ℚ), ker δ = 2E, image ⊆ S (15),
hence |E53/2E53| ≤ 15, rank ≤ 1, rank = 1. -/
namespace E53D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem G_two (w : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) : w * w = 1 := by
  induction w using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, by simp [pow_two]⟩

theorem Q2_two (z : Q2) : z + z = 0 := G_two (Additive.toMul z)

theorem Q2P_two (z : Q2 × Q2) : z + z = 0 := Prod.ext (Q2_two _) (Q2_two _)

theorem sq_zero_imp (q : ℚ) (hq : q ≠ 0) (h : sq q = 0) : ∃ r : ℚ, r ≠ 0 ∧ q = r ^ 2 := by
  unfold sq at h
  rw [dif_neg hq] at h
  have h1 : (QuotientGroup.mk (Units.mk0 q hq) : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) = 1 := h
  rw [QuotientGroup.eq_one_iff] at h1
  obtain ⟨u, hu⟩ := h1
  refine ⟨(u : ℚ), u.ne_zero, ?_⟩
  have := congrArg Units.val hu
  simp at this
  rw [← this]

theorem sq_neg_ne (q : ℚ) (hq : q < 0) : sq q ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp q hq.ne h
  nlinarith [sq_nonneg r]

theorem sq_five_ne : sq (53 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 53 (by norm_num) h
  exact five_not_square r hr.symm

/-- the product rule on explicit nonzero numerals -/
theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E53R.E.negY x 0 = 0 := by simp [E53R.E, Affine.negY]

/-- addition of two points with y = 0 and different x: the third 2-torsion point (x3 = -x1-x2). -/
theorem add_tors (x1 x2 : ℚ) (h1 : E53R.E.Nonsingular x1 0) (h2 : E53R.E.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-2809) else sq (-x1 - x2),
       if -x1 - x2 = 53 then sq 5618 else sq (-x1 - x2 - 53)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E53R.E.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E53R.E.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E53R.E.addX x1 x2 (E53R.E.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E53R.E]
  rw [hX]

end E53D


/- COWBOY R8: δ is a homomorphism on all of E53(ℚ); ker = 2E; image ⊆ S; GAP B2 CLOSED. -/
namespace E53D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E53R.E.Nonsingular x 0) : x = 0 ∨ x = 53 ∨ x = -53 := by
  have he := E53R.eqn h
  have : x * (x - 53) * (x + 53) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x053 (x y : ℚ) (h : E53R.E.Nonsingular x y) (hx : x = 0 ∨ x = 53) : y = 0 := by
  have he := E53R.eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E53R.E.Nonsingular x1 y1) (h2 : E53R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a53 : x1 ≠ 53) (b0 : x2 ≠ 0) (b53 : x2 ≠ 53) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E53R.eqn h1
    have e2 := E53R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E53R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a53).symm
      · exact δ_double x1 y2 h1 hy0 a0 a53
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E53R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E53R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a53
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a53 b0 b53

theorem δ_add_P_T53 (x y : ℚ) (h : E53R.E.Nonsingular x y) (h53 : E53R.E.Nonsingular 53 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a53 : x ≠ 53) :
    δfun (.some x y h + .some 53 0 h53) = δfun (.some x y h) + δfun (.some 53 0 h53) := by
  have he := E53R.eqn h
  have am53 : x ≠ -53 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d53 : x - 53 ≠ 0 := sub_ne_zero.2 a53
  have p53 : x + 53 ≠ 0 := by intro h'; apply am53; linarith
  have hxy : ¬(x = 53 ∧ y = E53R.E.negY 53 0) := fun h' => a53 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E53R.E.slope x 53 y 0 = (y - 0) / (x - 53) := Affine.slope_of_X_ne a53
  have hX : E53R.E.addX x 53 (E53R.E.slope x 53 y 0) = 53 * (x + 53) / (x - 53) := by
    rw [Affine.addX, hl]; simp [E53R.E]
    rw [div_pow, eq_div_iff d53]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 53) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 53)) * he
  rw [hX]
  have c0 : 53 * (x + 53) / (x - 53) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p53) d53
  have c53' : 53 * (x + 53) / (x - 53) - 53 = 5618 / (x - 53) := by field_simp; ring
  have c53 : 53 * (x + 53) / (x - 53) ≠ 53 := by
    intro hc; have : 5618 / (x - 53) = 0 := by rw [← c53', hc]; ring
    exact (div_ne_zero (by norm_num) d53) this
  rw [if_neg c0, if_neg c53, if_neg a0, if_neg a53, if_neg (by norm_num : (53 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c53']
  refine Prod.ext (sq_chord x 53 _ (53 * y / (x - 53)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 53) 5618 _ 5618 d53 (by norm_num) (div_ne_zero (by norm_num) d53) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-2809 * (x - 53)) * he
    | linear_combination (-2809) * he
  · field_simp

theorem δ_add_T0 (P : E53R.E.Point) (h0 : E53R.E.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x053 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx53 : x = 53
  · subst hx53
    have := y_of_x053 53 y h (Or.inr rfl); subst this
    rw [add_tors 53 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-53) = sq 53 + sq (-2809)
      rw [sqm 53 (-2809) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-53) _ 53 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-106) = sq 5618 + sq (-53)
      rw [sqm 5618 (-53) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-106) _ 53 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm53 : x = -53 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx53 | exact h'
    subst hm53
    rw [add_tors (-53) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq 53 = sq (-53) + sq (-2809)
      rw [sqm (-53) (-2809) (by norm_num) (by norm_num)]
      exact (sq_eq_of 53 _ 53 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 5618 = sq (-106) + sq (-53)
      rw [sqm (-106) (-53) (by norm_num) (by norm_num)]
      exact (sq_eq_of 5618 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx53

theorem δ_add_T53 (P : E53R.E.Point) (h53 : E53R.E.Nonsingular 53 0) :
    δfun (P + .some 53 0 h53) = δfun P + δfun (.some 53 0 h53) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x053 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 53 h h53 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-53) = sq (-2809) + sq 53
      rw [sqm (-2809) 53 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-53) _ 53 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-106) = sq (-53) + sq 5618
      rw [sqm (-53) 5618 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-106) _ 53 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx53 : x = 53
  · subst hx53
    have := y_of_x053 53 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 53).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm53 : x = -53 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx53 | exact h'
    subst hm53
    rw [add_tors (-53) 53 h h53 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-2809) = sq (-53) + sq 53
      rw [sqm (-53) 53 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-2809) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-53) = sq (-106) + sq 5618
      rw [sqm (-106) 5618 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-53) _ 106 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T53 x y h h53 hy hx0 hx53

theorem δ_add_all (P Q : E53R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x053 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b53 : x2 = 53
  · subst b53; have := y_of_x053 53 y2 h2 (Or.inr rfl); subst this; exact δ_add_T53 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x053 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a53 : x1 = 53
  · subst a53; have := y_of_x053 53 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T53, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a53 b0 b53

noncomputable def δh : E53R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E53R.E.Point) 2).range := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hP
    change δfun P = 0 at hP
    rcases P with _ | @⟨x, y, h⟩
    · exact ⟨0, by rw [zsmulAddGroupHom_apply, zsmul_zero]; rfl⟩
    rw [δfun_some] at hP
    have h1 := congrArg Prod.fst hP
    have h2 := congrArg Prod.snd hP
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    by_cases hx0 : x = 0
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-2809) (by norm_num))
    by_cases hx53 : x = 53
    · rw [if_neg hx0, hx53] at h1; exact absurd h1 sq_five_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx53] at h2
    by_cases hy : y = 0
    · subst hy
      have hm53 : x = -53 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx53 | exact h'
      rw [hm53] at h1; exact absurd h1 (sq_neg_ne (-53) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 53) (sub_ne_zero.2 hx53) h2
    have he := E53R.eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 53 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := E53R.halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E53R.E.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]; norm_num; rw [sqm2809]; simp [S]
  by_cases hx53 : x = 53
  · rw [if_neg hx0, if_pos hx53, hx53, sq5618]; simp [S]
  rw [if_neg hx0, if_neg hx53]
  by_cases hy : y = 0
  · subst hy
    have hm53 : x = -53 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx53 | exact h'
    rw [hm53]; norm_num; simp [S]
  exact image_generic x y (by have := E53R.eqn h; linear_combination this) hy

end E53D

theorem E53_descent_bound15_E :
    Nat.card (E53R.E.Point ⧸ (zsmulAddGroupHom (α := E53R.E.Point) 2).range) ≤ 15 :=
  (card_quot_two_le_of_descent E53D.δh E53D.δh_ker E53D.S E53D.δh_img).trans E53D.S_card

/-- the goal, stated on the literal curve y^2 = x^3 - 2809x. -/
theorem E53_descent_bound15 :
    Nat.card ((⟨0,0,0,-2809,0⟩ : WeierstrassCurve ℚ).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (⟨0,0,0,-2809,0⟩ : WeierstrassCurve ℚ).toAffine.Point) 2).range) ≤ 15 :=
  E53_descent_bound15_E
#print axioms E53_descent_bound15

end E53Desc


namespace E61Desc

open WeierstrassCurve

namespace E61R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -3721, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -3721, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := by unfold E; infer_instance

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 61 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E] at he
  linear_combination he

end E61R

namespace E61R
open WeierstrassCurve WeierstrassCurve.Affine

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 61) (h3 : r3 ^ 2 = r1 ^ 2 + 61)
    (hns : E.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
  have h12 : r1 + r2 ≠ 0 := by
    intro h; have : r2 = -r1 := by linarith
    rw [this] at h2; nlinarith
  have h13 : r1 + r3 ≠ 0 := by
    intro h; have : r3 = -r1 := by linarith
    rw [this] at h3; nlinarith
  have h23 : r2 + r3 ≠ 0 := by
    intro h; have : r3 = -r2 := by linarith
    rw [this] at h3; nlinarith
  set xQ := r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3 with hxQ
  set yQ := (r1 + r2) * (r1 + r3) * (r2 + r3) with hyQdef
  have hyQ : yQ ≠ 0 := mul_ne_zero (mul_ne_zero h12 h13) h23
  -- Q on the curve: yQ² = xQ³ − 3721 xQ
  have hcurve : yQ ^ 2 = xQ ^ 3 - 3721 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 61)) * h2 + (xQ * (xQ - 61) + xQ * (r2 ^ 2 - (r1 ^ 2 - 61))) * h3
  have heq : E.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E]; linear_combination hcurve
  have hQ : E.Nonsingular xQ yQ := (E.equation_iff_nonsingular).1 heq
  -- the tangent slope at Q is r1 + r2 + r3
  have hslope : (3 * xQ ^ 2 - 3721) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 61) * h2 + (-2 * xQ + 61 - (r2 ^ 2 - (r1 ^ 2 - 61))) * h3
  have hny : yQ ≠ E.negY xQ yQ := by
    simp only [E, Affine.negY]; intro h; apply hyQ; linarith
  refine ⟨Point.some xQ yQ hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hny]
  have hl : E.slope xQ xQ yQ yQ = r1 + r2 + r3 := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    rw [div_eq_iff (by intro h; apply hyQ; linarith)]
    linear_combination hslope
  congr 1
  · rw [Affine.addX, hl]; simp only [E, hxQ]
    first | linear_combination h2 + h3 | linear_combination -h2 - h3
  · rw [Affine.addY, Affine.negAddY, Affine.addX, hl]; simp only [E, Affine.negY, hxQ, hyQdef]
    first | linear_combination (-(r1 + r2 + r3)) * h2 + (-(r1 + r2 + r3)) * h3 | linear_combination (r1 + r2 + r3) * h2 + (r1 + r2 + r3) * h3

/-- B2 kernel direction: x, x−61, x+61 squares ⇒ P ∈ 2E. -/
theorem halve (x y : ℚ) (h : E.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 61) (hr3 : r3 ^ 2 = x + 61) :
    ∃ Q : E.Point, Q + Q = Point.some x y h := by
  have he := eqn h
  have hy2 : y ^ 2 = (r1 * r2 * r3) ^ 2 := by rw [he]; rw [mul_pow, mul_pow, hr1, hr2, hr3]; ring
  have hsq : y = r1 * r2 * r3 ∨ y = -(r1 * r2 * r3) := sq_eq_sq_iff_eq_or_eq_neg.1 hy2
  subst hr1
  rcases hsq with hy | hy
  · subst hy
    exact halve_core r1 r2 r3 (by rw [hr2]) (by rw [hr3]) h
  · have hy' : y = (-r1) * r2 * r3 := by rw [hy]; ring
    subst hy'
    have := halve_core (-r1) r2 r3 (by rw [hr2]; ring) (by rw [hr3]; ring) (by simpa using h)
    simpa using this

end E61R

theorem chord_vieta (n x1 y1 x2 y2 : ℚ) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2) :
    let l := (y1 - y2) / (x1 - x2)
    let ν := y1 - l * x1
    let x3 := l ^ 2 - x1 - x2
    x1 * x2 * x3 = ν ^ 2 ∧ (x1 - n) * (x2 - n) * (x3 - n) = (l * n + ν) ^ 2 := by
  intro l ν x3
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  -- key: y2 = l*x2 + ν as well
  have hy2 : y2 = l * x2 + ν := by simp only [ν, l]; field_simp; ring
  -- the cubic minus the line square has roots x1, x2, x3
  have key : ∀ t : ℚ, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 = (t - x1) * (t - x2) * (t - x3) := by
    intro t
    -- compare coefficients: degree-2 coefficient gives x3; the rest from h1, h2
    have e1 : x1 ^ 3 - n ^ 2 * x1 - (l * x1 + ν) ^ 2 = 0 := by
      have : l * x1 + ν = y1 := by simp only [ν]; ring
      rw [this, ← h1]; ring
    have e2 : x2 ^ 3 - n ^ 2 * x2 - (l * x2 + ν) ^ 2 = 0 := by rw [← hy2, ← h2]; ring
    -- the polynomial P(t) - (t-x1)(t-x2)(t-x3) is of degree ≤ 1 (cubic and quadratic terms cancel)
    -- and vanishes at x1, x2 with x1 ≠ x2, hence identically
    have lin : ∀ t, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 - (t - x1) * (t - x2) * (t - x3) =
        (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * t + (-(ν ^ 2) + x1 * x2 * x3) := by
      intro t; simp only [x3]; ring
    have hA := lin x1
    have hB := lin x2
    rw [e1] at hA; rw [e2] at hB
    simp only [sub_self, mul_zero, zero_mul, sub_zero] at hA hB
    have hc : -(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0 := by
      have := hA.symm.trans hB
      have h' : (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
        linear_combination this
      rcases mul_eq_zero.mp h' with h | h
      · exact h
      · exact absurd h hd
    have hc0 : -(ν ^ 2) + x1 * x2 * x3 = 0 := by rw [hc, zero_mul, zero_add] at hA; linarith
    have := lin t
    rw [hc, hc0, zero_mul, zero_add] at this
    linarith
  constructor
  · have := key 0; ring_nf at this ⊢; linarith
  · have := key n; ring_nf at this ⊢; linarith

theorem card_quot_two_le_of_descent {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (δ : G →+ H) (hker : δ.ker = (zsmulAddGroupHom (α := G) 2).range)
    (S : Finset H) (himg : ∀ g, δ g ∈ S) :
    Nat.card (G ⧸ (zsmulAddGroupHom (α := G) 2).range) ≤ S.card := by
  classical
  rw [← hker]
  -- G / ker δ ≃ range δ ⊆ S
  have e := QuotientAddGroup.quotientKerEquivRange δ
  rw [Nat.card_congr e.toEquiv]
  have hsub : (δ.range : Set H) ⊆ (S : Set H) := by
    rintro _ ⟨g, rfl⟩; exact himg g
  calc Nat.card δ.range = Nat.card (δ.range : Set H) := rfl
    _ ≤ Nat.card (S : Set H) := Nat.card_mono (S.finite_toSet) hsub
    _ = S.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

namespace E61R
open WeierstrassCurve WeierstrassCurve.Affine

theorem double_squares (x y : ℚ) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 3721) / (2 * y)) ^ 2 ∧
      x3 - 61 = ((x ^ 2 - 122 * x - 3721) / (2 * y)) ^ 2 ∧
      x3 + 61 = ((x ^ 2 + 122 * x - 3721) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E.slope x x y y = (3 * x ^ 2 - 3721) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    congr 1 <;> ring
  have hX : E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 3721) / (2 * y)) ^ 2 - 2 * x := by
    rw [Affine.addX, hl]; simp [E]; ring
  rw [hX]
  have h2y : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  have gen : ∀ a b c : ℚ, a ^ 2 - 8 * x * y ^ 2 + 4 * c * y ^ 2 = b ^ 2 →
      (a / (2 * y)) ^ 2 - 2 * x + c = (b / (2 * y)) ^ 2 := by
    intro a b c hab
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 h2y)]
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    linear_combination hab
  refine ⟨?_, ?_, ?_⟩
  · have := gen (3 * x ^ 2 - 3721) (x ^ 2 + 3721) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 3721) (x ^ 2 - 122 * x - 3721) (-61)
      (by linear_combination (-(8 * x + 244)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 3721) (x ^ 2 + 122 * x - 3721) 61
      (by linear_combination (-(8 * x - 244)) * he)
    linear_combination this

end E61R

namespace E61D
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E61R.E.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-3721) else sq x, if x = 61 then sq 7442 else sq (x - 61))
end E61D

namespace E61D

theorem sq_mul (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq (a * b) = sq a + sq b := by
  unfold sq
  rw [dif_neg (mul_ne_zero ha hb), dif_neg ha, dif_neg hb, ← ofMul_mul, ← QuotientGroup.mk_mul]
  congr 2
  ext; simp

theorem sq_pow_two (s : ℚ) (hs : s ≠ 0) : sq (s ^ 2) = 0 := by
  unfold sq
  rw [dif_neg (pow_ne_zero 2 hs)]
  show Additive.ofMul _ = Additive.ofMul 1
  congr 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 s hs, by ext; simp⟩

theorem sq_self_add (a : ℚ) (ha : a ≠ 0) : sq a + sq a = 0 := by
  rw [← sq_mul a a ha ha, ← pow_two]; exact sq_pow_two a ha

/-- the generic chord step of δ in one coordinate: abc = s² ⇒ [c] = [a] + [b]. -/
theorem sq_chord (a b c s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a * b * c = s ^ 2) :
    sq c = sq a + sq b := by
  have hs : s ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
    rcases h with (h | h) | h <;> contradiction
  have h0 : sq a + sq b + sq c = 0 := by
    rw [← sq_mul a b ha hb, ← sq_mul (a * b) c (mul_ne_zero ha hb) hc, h]
    exact sq_pow_two s hs
  have hab := sq_self_add a ha
  have hbb := sq_self_add b hb
  have hsum : sq a + sq b + (sq a + sq b) = 0 := by
    calc sq a + sq b + (sq a + sq b) = (sq a + sq a) + (sq b + sq b) := by abel
      _ = 0 := by rw [hab, hbb, add_zero]
  calc sq c = -(sq a + sq b) := eq_neg_of_add_eq_zero_right h0
    _ = sq a + sq b := neg_eq_of_add_eq_zero_right hsum

end E61D

namespace E61D
open WeierstrassCurve WeierstrassCurve.Affine

theorem five_not_square (r : ℚ) : r ^ 2 ≠ 61 := by
  intro h
  have : IsSquare (61 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  first
  | (rw [Rat.isSquare_iff]; decide)
  | (rw [Rat.isSquare_iff]; norm_num)
  | (intro hs
     have hirr := (show Nat.Prime 61 by norm_num).irrational_sqrt
     obtain ⟨q, hq⟩ := hs
     apply hirr
     refine ⟨|q|, ?_⟩
     rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
     congr 1
     have : ((61 : ℚ) : ℝ) = ((q * q : ℚ) : ℝ) := by rw [hq]
     push_cast at this ⊢; rw [this]; ring)


theorem δ_self (x y : ℚ) (h : E61R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx61 : x ≠ 61) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx61, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx61))

/-- doubling: δ(2P) = 0 = δP + δP (generic x). -/
theorem δ_double (x y : ℚ) (h : E61R.E.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx61 : x ≠ 61) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx61]
  obtain ⟨x3, y3, h3, hsum, e0, e61, -⟩ := E61R.double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n61 : x3 ≠ 61 := by
    intro h61; rw [e0] at h61; exact five_not_square _ h61
  have n61' : x3 - 61 ≠ 0 := sub_ne_zero.2 n61
  simp only [δfun, if_neg n0, if_neg n61]
  have z0 : (x ^ 2 + 3721) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z61 : (x ^ 2 - 122 * x - 3721) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e61; simp at e61; exact n61' e61
  rw [e61, e0, sq_pow_two _ z0, sq_pow_two _ z61]; rfl

/-- inverse pair: δ(P + (-P)) = δ 0 = 0 = δP + δ(-P) (generic x). -/
theorem δ_neg_pair (x y : ℚ) (h : E61R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx61 : x ≠ 61) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx61, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx61))).symm

end E61D

namespace E61D

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha61 : a ≠ 61) (hb61 : b ≠ 61)
    (hab : a * b = -3721) (ht : (a - 61) * (b - 61) * (-61) = t ^ 2) :
    ((sq (-3721), sq (-61)) : Q2 × Q2) = (sq a, sq (a - 61)) + (sq b, sq (b - 61)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-3721) 3721 ha hb (by norm_num) ?_) ?_
  · show a * b * (-3721) = 3721 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha61) (sub_ne_zero.2 hb61) (by norm_num) ht

end E61D



/- /solve#6 step 19 kbk r1: the (61,0) chord class identity (twin of δ_origin_classes):
(x1-61)(x2-61) = 7442 (n_chord_vieta, n = 61) ⇒ δ(61,0) = (sq 61, sq 7442) = δP1 + δP2. -/
namespace E61D

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha61 : a ≠ 61) (hb61 : b ≠ 61)
    (hab : (a - 61) * (b - 61) = 7442) (hs : a * b * 61 = s ^ 2) :
    ((sq 61, sq 7442) : Q2 × Q2) = (sq a, sq (a - 61)) + (sq b, sq (b - 61)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 61 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 7442 7442 (sub_ne_zero.2 ha61) (sub_ne_zero.2 hb61) (by norm_num)
    (by rw [hab]; norm_num)

end E61D

theorem origin_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * x2 = y2 * x1) : x1 * x2 = -n ^ 2 := by
  set l := y1 / x1 with hl
  have hy1 : y1 = l * x1 := by rw [hl]; field_simp
  have hy2 : y2 = l * x2 := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hx1]; linear_combination -hcol
  have q1 : x1 ^ 2 - l ^ 2 * x1 - n ^ 2 = 0 := by
    have : x1 * (x1 ^ 2 - l ^ 2 * x1 - n ^ 2) = 0 := by rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx1
    · exact h
  have q2 : x2 ^ 2 - l ^ 2 * x2 - n ^ 2 = 0 := by
    have : x2 * (x2 ^ 2 - l ^ 2 * x2 - n ^ 2) = 0 := by rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx2
    · exact h
  have hsum : l ^ 2 = x1 + x2 := by
    have : (x1 - x2) * (x1 + x2 - l ^ 2) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination -h
  rw [hsum] at q1
  linear_combination -q1

/-! /solve#6 step 18 GENERAL shot at GAP B2.1a-torsion, the (n,0) twin: a line through (n,0) meets
y² = x³ − n²x again at x1, x2 with (x1 − n)(x2 − n) = 2n² (every congruent curve, every field). -/

theorem n_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ n) (hx2 : x2 ≠ n)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * (x2 - n) = y2 * (x1 - n)) : (x1 - n) * (x2 - n) = 2 * n ^ 2 := by
  have d1 : x1 - n ≠ 0 := sub_ne_zero.2 hx1
  have d2 : x2 - n ≠ 0 := sub_ne_zero.2 hx2
  set l := y1 / (x1 - n) with hl
  have hy1 : y1 = l * (x1 - n) := by rw [hl]; field_simp
  have hy2 : y2 = l * (x2 - n) := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff d1]; linear_combination -hcol
  have q1 : (x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2 = 0 := by
    have : (x1 - n) * ((x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2) = 0 := by
      rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d1
    · exact h
  have q2 : (x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2 = 0 := by
    have : (x2 - n) * ((x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2) = 0 := by
      rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d2
    · exact h
  have hsum : 3 * n - l ^ 2 = -((x1 - n) + (x2 - n)) := by
    have : (x1 - x2) * ((x1 - n) + (x2 - n) + (3 * n - l ^ 2)) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination h
  rw [hsum] at q1
  linear_combination -q1


namespace E61D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δfun_some (x y : ℚ) (h : E61R.E.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-3721) else sq x, if x = 61 then sq 7442 else sq (x - 61)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E61R.E.Nonsingular x1 y1) (h2 : E61R.E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a61 : x1 ≠ 61) (b0 : x2 ≠ 0) (b61 : x2 ≠ 61) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E61R.E.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E61R.E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E61R.E.addX x1 x2 (E61R.E.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E61R.E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 61 x1 y1 x2 y2 hx (E61R.eqn h1) (E61R.eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a61, if_neg b0, if_neg b61, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c61 : x3 ≠ 61 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c61]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 61 x1 y1 x2 y2 hx a0 b0 (E61R.eqn h1) (E61R.eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 61 + (y1 - l * x1)) a0 b0 a61 b61 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c61 : x3 = 61
    · rw [if_neg c0, if_pos c61, c61]
      rw [c61] at A B
      have hν : l * 61 + (y1 - l * x1) = 0 := by
        have : (l * 61 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 61) = y2 * (x1 - 61) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 61 x1 y1 x2 y2 hx a61 b61 (E61R.eqn h1) (E61R.eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a61 b61 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c61]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a61) (sub_ne_zero.2 b61) (sub_ne_zero.2 c61) B)

end E61D



/- /solve#6 step 21 (/winner) push: δ_add with the 2-torsion point T0 = (0,0) as a summand
(P generic, y ≠ 0): P + T0 = (-3721/x, ·) and δ(P + T0) = δP + δT0. -/
namespace E61D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_origin (x y : ℚ) (h : E61R.E.Nonsingular x y) (h0 : E61R.E.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a61 : x ≠ 61) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := E61R.eqn h
  have am61 : x ≠ -61 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E61R.E.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E61R.E.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E61R.E.addX x 0 (E61R.E.slope x 0 y 0) = -3721 / x := by
    rw [Affine.addX, hl]; simp [E61R.E]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-3721 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c61 : (-3721 / x : ℚ) ≠ 61 := by
    intro hc; apply am61; field_simp at hc; linarith
  have c61' : (-3721 / x : ℚ) - 61 ≠ 0 := sub_ne_zero.2 c61
  rw [if_neg c0, if_neg c61, if_neg a0, if_neg a61, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 61),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-3721) _ 3721 a0 (by norm_num) c0 ?_) ?_
  · show x * (-3721) * (-3721 / x) = 3721 ^ 2
    field_simp
  · show sq (-3721 / x - 61) = sq (x - 61) + sq (0 - 61)
    rw [show (0 : ℚ) - 61 = -61 by norm_num]
    refine sq_chord (x - 61) (-61) _ (61 * y / x) (sub_ne_zero.2 a61) (by norm_num) c61' ?_
    field_simp
    linear_combination (-61) * he

end E61D

theorem den_is_square (m e n Y : ℤ) (he : 0 < e) (hco : IsCoprime e m)
    (h : Y ^ 2 = e * (m * (m - n * e) * (m + n * e))) : ∃ a : ℤ, e = a ^ 2 := by
  have c1 : IsCoprime e (m - n * e) := by
    rw [show m - n * e = m + e * (-n) by ring]; exact hco.add_mul_left_right (-n)
  have c2 : IsCoprime e (m + n * e) := by
    rw [show m + n * e = m + e * n by ring]; exact hco.add_mul_left_right n
  have hc : IsCoprime e (m * (m - n * e) * (m + n * e)) := (hco.mul_right c1).mul_right c2
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h.symm
  · exact ⟨a, ha⟩
  · exfalso
    have : -a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
    omega

/-! COWBOY R3 (GAP B2.3, δ_image second coordinate): the generic square-class engine, and its use for
x − n: if (m−ne)·(m(m+ne)) = W², m, e coprime, then m − ne = ± g·s² with g ∣ 2n². -/

theorem square_class_of_mul (u V W K : ℤ) (hu : u ≠ 0) (h : W ^ 2 = u * V)
    (hdiv : ∀ g : ℤ, g ∣ u → g ∣ V → g ∣ K) :
    ∃ g s : ℤ, g ∣ K ∧ (u = g * s ^ 2 ∨ u = -(g * s ^ 2)) := by
  have hpos : 0 < Int.gcd u V := Int.gcd_pos_of_ne_zero_left V hu
  obtain ⟨g, m1, R1, hg, hgcd, hm1, hR1⟩ := Int.exists_gcd_one' hpos
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hgu : (g : ℤ) ∣ u := ⟨m1, by rw [hm1]; ring⟩
  have hgV : (g : ℤ) ∣ V := ⟨R1, by rw [hR1]; ring⟩
  have hgK := hdiv g hgu hgV
  have hW : W ^ 2 = (g : ℤ) ^ 2 * (m1 * R1) := by rw [h, hm1, hR1]; ring
  have hgW : (g : ℤ) ∣ W := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨m1 * R1, hW⟩
  obtain ⟨w, hw⟩ := hgW
  have hmR : m1 * R1 = w ^ 2 := by
    have : (g : ℤ) ^ 2 * (m1 * R1) = (g : ℤ) ^ 2 * w ^ 2 := by rw [← hW, hw]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) this
  obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hgcd hmR
  · exact ⟨g, s, hgK, Or.inl (by rw [hm1, hs]; ring)⟩
  · exact ⟨g, s, hgK, Or.inr (by rw [hm1, hs]; ring)⟩

theorem second_class (m n e W : ℤ) (hu : m - n * e ≠ 0) (hco : IsCoprime m e)
    (h : W ^ 2 = (m - n * e) * (m * (m + n * e))) :
    ∃ g s : ℤ, g ∣ 2 * n ^ 2 ∧ (m - n * e = g * s ^ 2 ∨ m - n * e = -(g * s ^ 2)) := by
  refine square_class_of_mul _ _ W _ hu h ?_
  intro g h1 h2
  have hce : IsCoprime (m - n * e) e := by
    rw [show m - n * e = m + (-n) * e by ring]
    exact (IsCoprime.add_mul_right_left_iff).2 hco
  have hge : IsCoprime g e := by
    obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
  have hd : g ∣ 2 * n ^ 2 * e ^ 2 := by
    have : 2 * n ^ 2 * e ^ 2 = m * (m + n * e) - (m - n * e) * (m + 2 * n * e) := by ring
    rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
  exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right hd

/-! COWBOY R4 (GAP B2.3, the cut that makes |image| ≤ 15): the conic u² − 2v² = 61 has NO rational
point (61-adic descent: 2 is not a square mod 61). Kills the class (1, 2) of the 2-descent of E61. -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem mod61_key : ∀ a b : ZMod 61, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem no_int_sol : ∀ (k : ℕ) (U V W : ℤ), W.natAbs = k → U ^ 2 - 2 * V ^ 2 = 61 * W ^ 2 → W = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W hk h
    by_contra hW
    have hz : ((U : ZMod 61)) ^ 2 = 2 * ((V : ZMod 61)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 61)) h
      push_cast at this
      have h61 : ((61 : ℤ) : ZMod 61) = 0 := by decide
      simp only [Int.cast_ofNat] at h61
      rw [show ((61 : ZMod 61)) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this
    obtain ⟨hU, hV⟩ := mod61_key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = 61 * (U1 ^ 2 - 2 * V1 ^ 2) := by
      have h' : (61 : ℤ) * W ^ 2 = 61 * (61 * (U1 ^ 2 - 2 * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have h61W : (61 : ℤ) ∣ W := by
      have : (61 : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := h61W
    have h3 : U1 ^ 2 - 2 * V1 ^ 2 = 61 * W1 ^ 2 := by
      have h' : (61 : ℤ) * (U1 ^ 2 - 2 * V1 ^ 2) = 61 * (61 * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    have hlt : W1.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have : W1.natAbs ≠ 0 := by
        intro h0; apply hW; rw [Int.natAbs_eq_zero.1 h0]; ring
      simp; omega
    have := ih _ hlt U1 V1 W1 rfl h3
    apply hW; rw [this]; ring

theorem no_rat_conic (u v : ℚ) : u ^ 2 - 2 * v ^ 2 ≠ 61 := by
  intro h
  set d : ℤ := (u.den : ℤ) * v.den with hd
  have hd0 : (d : ℚ) ≠ 0 := by rw [hd]; push_cast; exact mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)
  have hu : u * d = (u.num * v.den : ℤ) := by
    rw [hd]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hv : v * d = (v.num * u.den : ℤ) := by
    rw [hd]; push_cast; rw [mul_comm (u.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have key : ((u.num * v.den : ℤ) : ℚ) ^ 2 - 2 * ((v.num * u.den : ℤ) : ℚ) ^ 2 = 61 * (d : ℚ) ^ 2 := by
    rw [← hu, ← hv]; linear_combination (d : ℚ) ^ 2 * h
  have keyZ : (u.num * v.den) ^ 2 - 2 * (v.num * u.den) ^ 2 = 61 * d ^ 2 := by exact_mod_cast key
  have := no_int_sol _ _ _ d rfl keyZ
  exact hd0 (by rw [this]; simp)



/- COWBOY R61 (GAP B2.3 on E61 itself): every affine point with y ≠ 0 has x = g·r² with g ∣ 3721 and
x − 61 = g'·r'² with g' ∣ 7442 (num/den clearing + den_is_square + square_class_of_mul). -/
namespace E61Img

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 3721 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 61 * x.den) * (x.num + 61 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 3721 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 3721 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 61 * x.den) * (x.num + 61 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 61 * x.den) * (x.num + 61 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem first_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 3721 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 3721 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 61 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - 61 * e) * (m + 61 * e))) Z 3721 hm0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 61 * e) * (m + 61 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 3721 * e ^ 2 := by
        have : 3721 * e ^ 2 = m * m - (m - 61 * e) * (m + 61 * e) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 m) h3
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hm0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp

theorem second_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 3721 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 7442 ∧ ∃ r : ℚ, r ≠ 0 ∧ x - 61 = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 61 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  have hu0 : m - 61 * e ≠ 0 := by
    intro h0
    have hx61 : x = 61 := by
      rw [hxe]; have : (m : ℚ) = 61 * e := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    apply hy; have : y ^ 2 = 0 := by rw [h, hx61]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul (m - 61 * e) (e * (m * (m + 61 * e))) Z 7442 hu0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 61 * e) e := by
        rw [show m - 61 * e = m + (-61) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 61 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 7442 * e ^ 2 := by
        have : 7442 * e ^ 2 = m * (m + 61 * e) - (m - 61 * e) * (m + 122 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hu0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hx61e : x - 61 = ((m - 61 * e : ℤ) : ℚ) / e := by
    rw [hxe]; push_cast; field_simp
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx61e, h', hea]; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx61e, h', hea]; push_cast; field_simp

end E61Img

namespace E61D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

theorem sq3721 : sq (3721 : ℚ) = sq 1 := by
  rw [show (3721 : ℚ) = 1 * 61 ^ 2 by norm_num, sq_scale 1 61 one_ne_zero (by norm_num)]
theorem sqm3721 : sq (-3721 : ℚ) = sq (-1) := by
  rw [show (-3721 : ℚ) = -1 * 61 ^ 2 by norm_num, sq_scale (-1) 61 (by norm_num) (by norm_num)]
theorem sq7442 : sq (7442 : ℚ) = sq 2 := by
  rw [show (7442 : ℚ) = 2 * 61 ^ 2 by norm_num, sq_scale 2 61 (by norm_num) (by norm_num)]
theorem sqm7442 : sq (-7442 : ℚ) = sq (-2) := by
  rw [show (-7442 : ℚ) = -2 * 61 ^ 2 by norm_num, sq_scale (-2) 61 (by norm_num) (by norm_num)]

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 1, sq 61), (sq 1, sq 122), (sq 61, sq 1), (sq 61, sq 2), (sq 61, sq 61), (sq 61, sq 122),
   (sq (-1), sq (-1)), (sq (-1), sq (-2)), (sq (-1), sq (-61)), (sq (-1), sq (-122)),
   (sq (-61), sq (-1)), (sq (-61), sq (-2)), (sq (-61), sq (-61)), (sq (-61), sq (-122))].toFinset

theorem S_card : S.card ≤ 15 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

set_option maxHeartbeats 8000000 in
theorem div3721 (g : ℤ) (hg : g ∣ 3721) : g = 1 ∨ g = -1 ∨ g = 61 ∨ g = -61 ∨ g = 3721 ∨ g = -3721 := by
  have hb : g.natAbs ≤ 3721 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -3721 ≤ g := by omega
  have h2 : g ≤ 3721 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 8000000 in
theorem div7442 (g : ℤ) (hg : g ∣ 7442) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 ∨ g = 61 ∨ g = -61 ∨ g = 122 ∨
    g = -122 ∨ g = 3721 ∨ g = -3721 ∨ g = 7442 ∨ g = -7442 := by
  have hb : g.natAbs ≤ 7442 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -7442 ≤ g := by omega
  have h2 : g ≤ 7442 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 4000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 3721 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 61)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx61 : x ≠ 61 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hprod : 0 ≤ x * (x - 61) * (x + 61) := by nlinarith [sq_nonneg y]
  have hA : 0 < x → 0 < x - 61 := by
    intro hx; by_contra hc; push_neg at hc
    have : x - 61 < 0 := lt_of_le_of_ne hc (sub_ne_zero.2 hx61)
    have h1 : x * (x - 61) < 0 := mul_neg_of_pos_of_neg hx this
    have h2 : x * (x - 61) * (x + 61) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  have hB : 0 < x - 61 → 0 < x := by intro h; linarith
  obtain ⟨g1, hg1, r1, hr1, hx1⟩ := E61Img.first_coord x y he hy
  obtain ⟨g2, hg2, r2, hr2, hx2⟩ := E61Img.second_coord x y he hy
  have p1 : 0 < r1 ^ 2 := by positivity
  have p2 : 0 < r2 ^ 2 := by positivity
  have g10 : (g1 : ℚ) ≠ 0 := by
    have : g1 ≠ 0 := by rintro rfl; norm_num at hg1
    exact_mod_cast this
  have g20 : (g2 : ℚ) ≠ 0 := by
    have : g2 ≠ 0 := by rintro rfl; norm_num at hg2
    exact_mod_cast this
  rw [hx2, hx1, sq_scale _ _ g10 hr1, sq_scale _ _ g20 hr2]
  rcases div3721 g1 hg1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases div7442 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  push_cast at hx1 hx2 ⊢ <;>
  first
  | (simp only [sq3721, sqm3721, sq7442, sqm7442, S]; simp; done)
  | (exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith)
  | (exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith)
  | (exfalso; exact no_rat_conic r1 r2 (by linarith))
  | (exfalso; exact no_rat_conic (61 * r1) r2 (by linarith))
  | (exfalso; exact no_rat_conic r1 (61 * r2) (by linarith))
  | (exfalso; exact no_rat_conic (61 * r1) (61 * r2) (by linarith))

end E61D



/- COWBOY R7: GAP B2 CLOSED - δ is a homomorphism on ALL of E61(ℚ), ker δ = 2E, image ⊆ S (15),
hence |E61/2E61| ≤ 15, rank ≤ 1, rank = 1. -/
namespace E61D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem G_two (w : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) : w * w = 1 := by
  induction w using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, by simp [pow_two]⟩

theorem Q2_two (z : Q2) : z + z = 0 := G_two (Additive.toMul z)

theorem Q2P_two (z : Q2 × Q2) : z + z = 0 := Prod.ext (Q2_two _) (Q2_two _)

theorem sq_zero_imp (q : ℚ) (hq : q ≠ 0) (h : sq q = 0) : ∃ r : ℚ, r ≠ 0 ∧ q = r ^ 2 := by
  unfold sq at h
  rw [dif_neg hq] at h
  have h1 : (QuotientGroup.mk (Units.mk0 q hq) : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) = 1 := h
  rw [QuotientGroup.eq_one_iff] at h1
  obtain ⟨u, hu⟩ := h1
  refine ⟨(u : ℚ), u.ne_zero, ?_⟩
  have := congrArg Units.val hu
  simp at this
  rw [← this]

theorem sq_neg_ne (q : ℚ) (hq : q < 0) : sq q ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp q hq.ne h
  nlinarith [sq_nonneg r]

theorem sq_five_ne : sq (61 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 61 (by norm_num) h
  exact five_not_square r hr.symm

/-- the product rule on explicit nonzero numerals -/
theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E61R.E.negY x 0 = 0 := by simp [E61R.E, Affine.negY]

/-- addition of two points with y = 0 and different x: the third 2-torsion point (x3 = -x1-x2). -/
theorem add_tors (x1 x2 : ℚ) (h1 : E61R.E.Nonsingular x1 0) (h2 : E61R.E.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-3721) else sq (-x1 - x2),
       if -x1 - x2 = 61 then sq 7442 else sq (-x1 - x2 - 61)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E61R.E.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E61R.E.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E61R.E.addX x1 x2 (E61R.E.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E61R.E]
  rw [hX]

end E61D


/- COWBOY R8: δ is a homomorphism on all of E61(ℚ); ker = 2E; image ⊆ S; GAP B2 CLOSED. -/
namespace E61D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E61R.E.Nonsingular x 0) : x = 0 ∨ x = 61 ∨ x = -61 := by
  have he := E61R.eqn h
  have : x * (x - 61) * (x + 61) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x061 (x y : ℚ) (h : E61R.E.Nonsingular x y) (hx : x = 0 ∨ x = 61) : y = 0 := by
  have he := E61R.eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E61R.E.Nonsingular x1 y1) (h2 : E61R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a61 : x1 ≠ 61) (b0 : x2 ≠ 0) (b61 : x2 ≠ 61) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E61R.eqn h1
    have e2 := E61R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E61R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a61).symm
      · exact δ_double x1 y2 h1 hy0 a0 a61
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E61R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E61R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a61
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a61 b0 b61

theorem δ_add_P_T61 (x y : ℚ) (h : E61R.E.Nonsingular x y) (h61 : E61R.E.Nonsingular 61 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a61 : x ≠ 61) :
    δfun (.some x y h + .some 61 0 h61) = δfun (.some x y h) + δfun (.some 61 0 h61) := by
  have he := E61R.eqn h
  have am61 : x ≠ -61 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d61 : x - 61 ≠ 0 := sub_ne_zero.2 a61
  have p61 : x + 61 ≠ 0 := by intro h'; apply am61; linarith
  have hxy : ¬(x = 61 ∧ y = E61R.E.negY 61 0) := fun h' => a61 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E61R.E.slope x 61 y 0 = (y - 0) / (x - 61) := Affine.slope_of_X_ne a61
  have hX : E61R.E.addX x 61 (E61R.E.slope x 61 y 0) = 61 * (x + 61) / (x - 61) := by
    rw [Affine.addX, hl]; simp [E61R.E]
    rw [div_pow, eq_div_iff d61]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 61) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 61)) * he
  rw [hX]
  have c0 : 61 * (x + 61) / (x - 61) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p61) d61
  have c61' : 61 * (x + 61) / (x - 61) - 61 = 7442 / (x - 61) := by field_simp; ring
  have c61 : 61 * (x + 61) / (x - 61) ≠ 61 := by
    intro hc; have : 7442 / (x - 61) = 0 := by rw [← c61', hc]; ring
    exact (div_ne_zero (by norm_num) d61) this
  rw [if_neg c0, if_neg c61, if_neg a0, if_neg a61, if_neg (by norm_num : (61 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c61']
  refine Prod.ext (sq_chord x 61 _ (61 * y / (x - 61)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 61) 7442 _ 7442 d61 (by norm_num) (div_ne_zero (by norm_num) d61) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-3721 * (x - 61)) * he
    | linear_combination (-3721) * he
  · field_simp

theorem δ_add_T0 (P : E61R.E.Point) (h0 : E61R.E.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x061 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx61 : x = 61
  · subst hx61
    have := y_of_x061 61 y h (Or.inr rfl); subst this
    rw [add_tors 61 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-61) = sq 61 + sq (-3721)
      rw [sqm 61 (-3721) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-61) _ 61 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-122) = sq 7442 + sq (-61)
      rw [sqm 7442 (-61) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-122) _ 61 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm61 : x = -61 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx61 | exact h'
    subst hm61
    rw [add_tors (-61) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq 61 = sq (-61) + sq (-3721)
      rw [sqm (-61) (-3721) (by norm_num) (by norm_num)]
      exact (sq_eq_of 61 _ 61 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 7442 = sq (-122) + sq (-61)
      rw [sqm (-122) (-61) (by norm_num) (by norm_num)]
      exact (sq_eq_of 7442 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx61

theorem δ_add_T61 (P : E61R.E.Point) (h61 : E61R.E.Nonsingular 61 0) :
    δfun (P + .some 61 0 h61) = δfun P + δfun (.some 61 0 h61) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x061 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 61 h h61 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-61) = sq (-3721) + sq 61
      rw [sqm (-3721) 61 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-61) _ 61 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-122) = sq (-61) + sq 7442
      rw [sqm (-61) 7442 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-122) _ 61 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx61 : x = 61
  · subst hx61
    have := y_of_x061 61 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 61).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm61 : x = -61 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx61 | exact h'
    subst hm61
    rw [add_tors (-61) 61 h h61 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-3721) = sq (-61) + sq 61
      rw [sqm (-61) 61 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-3721) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-61) = sq (-122) + sq 7442
      rw [sqm (-122) 7442 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-61) _ 122 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T61 x y h h61 hy hx0 hx61

theorem δ_add_all (P Q : E61R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x061 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b61 : x2 = 61
  · subst b61; have := y_of_x061 61 y2 h2 (Or.inr rfl); subst this; exact δ_add_T61 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x061 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a61 : x1 = 61
  · subst a61; have := y_of_x061 61 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T61, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a61 b0 b61

noncomputable def δh : E61R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E61R.E.Point) 2).range := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hP
    change δfun P = 0 at hP
    rcases P with _ | @⟨x, y, h⟩
    · exact ⟨0, by rw [zsmulAddGroupHom_apply, zsmul_zero]; rfl⟩
    rw [δfun_some] at hP
    have h1 := congrArg Prod.fst hP
    have h2 := congrArg Prod.snd hP
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    by_cases hx0 : x = 0
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-3721) (by norm_num))
    by_cases hx61 : x = 61
    · rw [if_neg hx0, hx61] at h1; exact absurd h1 sq_five_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx61] at h2
    by_cases hy : y = 0
    · subst hy
      have hm61 : x = -61 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx61 | exact h'
      rw [hm61] at h1; exact absurd h1 (sq_neg_ne (-61) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 61) (sub_ne_zero.2 hx61) h2
    have he := E61R.eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 61 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := E61R.halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E61R.E.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]; norm_num; rw [sqm3721]; simp [S]
  by_cases hx61 : x = 61
  · rw [if_neg hx0, if_pos hx61, hx61, sq7442]; simp [S]
  rw [if_neg hx0, if_neg hx61]
  by_cases hy : y = 0
  · subst hy
    have hm61 : x = -61 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx61 | exact h'
    rw [hm61]; norm_num; simp [S]
  exact image_generic x y (by have := E61R.eqn h; linear_combination this) hy

end E61D

theorem E61_descent_bound15_E :
    Nat.card (E61R.E.Point ⧸ (zsmulAddGroupHom (α := E61R.E.Point) 2).range) ≤ 15 :=
  (card_quot_two_le_of_descent E61D.δh E61D.δh_ker E61D.S E61D.δh_img).trans E61D.S_card

/-- the goal, stated on the literal curve y^2 = x^3 - 3721x. -/
theorem E61_descent_bound15 :
    Nat.card ((⟨0,0,0,-3721,0⟩ : WeierstrassCurve ℚ).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (⟨0,0,0,-3721,0⟩ : WeierstrassCurve ℚ).toAffine.Point) 2).range) ≤ 15 :=
  E61_descent_bound15_E
#print axioms E61_descent_bound15

end E61Desc

/-! ===== CLOSE 53/61: weak BSD for y² = x³ − 2809x and y² = x³ − 3721x. ===== -/
section Close5361
open Filter Asymptotics

/-- The peer's En_real_kernel, with the values of M and c exposed (same proof). -/
theorem En_real_kernel_c (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) :
    ∃ (Fr : ℝ → ℝ) (M κ c : ℝ), M = 2 * ((4 * n : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) x = (Fr x : ℂ)) := by
  have hN : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by have := hn.1.pos; exact_mod_cast (show 0 < 4 * n by omega)
  set M : ℝ := 2 * ((4 * n : ℕ) : ℝ) ^ 2 with hMdef
  have hM : 0 < M := by positivity
  set Fr : ℝ → ℝ := fun x => (1 / ((4 * n : ℕ) : ℝ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
    Real.exp (-(2 * Real.pi * (k + 1) * (x / M))) with hFr
  have key : ∀ y : ℝ, 0 < y → blockF (famS n) (famW n) (4 * n) y = (Fr y : ℂ) := by
    intro y hy
    have h := En_qseries_L n hn W E hW hE (x := y / M) (by positivity)
    rw [show 2 * ((4 * n : ℕ) : ℝ) ^ 2 * (y / M) = y by rw [hMdef]; field_simp] at h
    rw [h, hFr]
    push_cast
    try rfl
  refine ⟨Fr, M, 1 / ((4 * n : ℕ) : ℝ), 2 * Real.pi / Real.sqrt M, hMdef, rfl, hM, by positivity,
    by positivity, ?_, ?_, key⟩
  · intro x hx
    have hFE := fam_kernel_FE_v8 n hn hx
    rw [key _ (by positivity), key _ (by positivity), ← hMdef] at hFE
    have : ((Fr (1 / x) : ℝ) : ℂ) = ((-(M * x ^ 2) * Fr (M * x) : ℝ) : ℂ) := by
      rw [hFE]; push_cast; ring
    exact_mod_cast this
  · intro x hx
    simp only [hFr]
    congr 1
    refine tsum_congr (fun k => ?_)
    congr 2
    have hs : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    have hs0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    field_simp
    rw [Real.sq_sqrt hM.le]

open HurwitzZeta MeasureTheory Set in
/-- The peer's En_analytic_package with M and c exposed (same proof, via En_real_kernel_c). -/
theorem En_analytic_package_c (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * n : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) := by
  obtain ⟨Fr, M, κ, c, hMv, hcv, hM, hκ, hc, hFE, hser, key⟩ := En_real_kernel_c n hn W E hW hE
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hcont : ContinuousOn Fr (Set.Ioi 0) :=
    (continuousOn_const.mul (series_contOn _ hb _ ha)).congr (fun x hx => hser x hx)
  have hdec : (fun x => Fr x) =O[atTop] (fun x => Real.exp (-(c / Real.sqrt M) * x)) := by
    refine ((series_decay _ hb _ ha).const_mul_left κ).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hser x hx).symm
  set A : ℂ := (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) with hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn.1.pos
  have hN4 : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hApos : (0 : ℝ) < (((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 := by positivity
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hApos.ne'
  refine ⟨Fr, M, κ, c, c / Real.sqrt M, fun s => A ^ (-s) * GN n s, hMv, hcv, hM, hκ, hc, ha, hcont, hFE, hdec,
    hser, (differentiable_id.neg.const_cpow (Or.inl hA0)).mul (GN_differentiable n), ?_, ?_⟩
  · refine mul_ne_zero ?_ (GN_one_ne_zero n hn.1.pos)
    rw [Complex.cpow_def_of_ne_zero hA0]; exact Complex.exp_ne_zero _
  · intro s hs
    have hmel : mellin (fun x => (Fr x : ℂ)) s = mellin (blockF (famS n) (famW n) (4 * n)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only
      rw [key t ht]
    rw [hmel, blockF_mellin n hn.1.pos s]
    have hc1 : A ^ s * A ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ hA0]; simp
    show A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s) = _root_.LSeries (fun m => ((W.LFunction m : ℤ) : ℂ)) s
    calc A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s)
        = (A ^ s * A ^ (-s)) * (LamN n hn.1.pos s * GN n s) := by ring
      _ = _ := by rw [hc1, one_mul, En_hB n hn W E hW hE hs]

/-- |a_m(E_n)| ≤ m² for every prime n ≡ 5 mod 8 (twist of 32a by the Jacobi symbol). -/
theorem Fam_abs_le_sq (n : ℕ) (hn : n.Prime) (h8 : n % 8 = 5) (m : ℕ) :
    |(⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [EnT.En_coeff_match n hn h8 m hm.ne', abs_mul]
  have hχ : |jacobiSym (m : ℤ) n| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) n| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

/-- tail_general (weakbsd/solve/tailgen_tail.lean) with the coefficient bound as a hypothesis. -/
theorem tail_general_of_bound (W : WeierstrassCurve ℚ) (c : ℝ) (hc : 0 < c) (K : ℕ)
    (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤
      (4 / c ^ 2) * Real.exp (-c) ^ (K + 1) * (1 - Real.exp (-c))⁻¹ := by
  intro m
  set a : ℕ → ℝ := fun k => ((W.LFunction (k + 1) : ℤ) : ℝ) with ha_def
  have ha : ∀ k : ℕ, |a k| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa [ha_def] using h'
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  calc ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t))
      ≤ ∑ j ∈ Finset.range m, (4 / c ^ 2) * r ^ (j + K + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact w1_env a c hc ha (j + K)
    _ = (4 / c ^ 2) * r ^ (K + 1) * ∑ j ∈ Finset.range m, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ (4 / c ^ 2) * r ^ (K + 1) * (1 - r)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)

/-- RANK ONE for y² = x³ − m²x from 2-torsion + descent ≤ 15 + a point with y ≠ 0 (E13 template). -/
theorem rank_one_family (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : ℚ) (hW : W = ⟨0, 0, 0, -(m ^ 2), 0⟩)
    (hm0 : m ≠ 0) (hv : padicValRat 2 m = 0) (x y : ℚ) (hxy : W.toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15) :
    Module.finrank ℤ W.toAffine.Point = 1 := by
  haveI : Module.Finite ℤ W.toAffine.Point := mordell_weil_Q W.toAffine
  obtain ⟨Pt, hPt⟩ := EnR.En_point_of_y_ne W m hW hm0 hv _ _ hxy hy
  obtain ⟨T2, hc, ht⟩ := En_two_torsion W m hm0 hW
  apply le_antisymm
  · have h1 := B1.two_pow_finrank_mul_card_le W.toAffine.Point T2 ht
    rw [hc] at h1
    have h2 := h1.trans hq
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ W.toAffine.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  · by_contra h0
    push_neg at h0
    have h00 : Module.finrank ℤ W.toAffine.Point = 0 := by omega
    rw [Module.finrank_eq_zero_iff] at h00
    obtain ⟨a, ha, haP⟩ := h00 Pt
    exact hPt a ha haP

/-- ANALYTIC ORDER ONE + RANK ONE ⇒ WeakBSD, for E_n (n prime ≡ 5 mod 8), given a head certificate. -/
theorem weakBSD_family (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W : WeierstrassCurve ℚ)
    (hWn : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (M0 : ℝ) (hM0 : 2 * ((4 * n : ℕ) : ℝ) ^ 2 = M0)
    (hhead : ∃ (K : ℕ) (lo : ℝ),
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-((2 * Real.pi / Real.sqrt M0) * (k + 1) * t)) ∧
      (4 / (2 * Real.pi / Real.sqrt M0) ^ 2) * Real.exp (-(2 * Real.pi / Real.sqrt M0)) ^ (K + 1) *
        (1 - Real.exp (-(2 * Real.pi / Real.sqrt M0)))⁻¹ < lo)
    (hr : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hW' : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E32Q.LFunction m := by
    intro m hm; rw [hWn]; exact EnT.En_coeff_match n hn.1 hn.2 m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  have hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2 := by
    intro m; rw [hWn]; exact Fam_abs_le_sq n hn.1 hn.2 m
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch⟩ :=
    En_analytic_package_c n hn W E32Q hW' hE hL
  obtain ⟨K, lo, hhd, hlt⟩ := hhead
  have hcc : c = 2 * Real.pi / Real.sqrt M0 := by rw [hcv, hMv, hM0]
  subst hcc
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr M κ _ hM hκ hc (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) W.toAffine.LSeries Gr
      hcont hFE hd hdec hser hGr hGr1 hmatch
  have ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hord : meromorphicOrderAt P.Λ 1 = 1 :=
    rank_one_of_T_cert P hfg h0 hg hk he F hF hFEF hint (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) _ hc ha hserF
      K lo _ hhd (tail_general_of_bound W _ hc K hL) hlt
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact weakBSD_of_order_one W P.Λ G hΛ hG hm hord hG1 hr

-- n = 53

instance E53_isElliptic : (⟨0, 0, 0, -(53 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem E53_rank_one :
    Module.finrank ℤ (⟨0, 0, 0, -(53 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 1 := by
  have hv : padicValRat 2 (53 : ℚ) = 0 := by
    rw [show (53 : ℚ) = ((53 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 53 by norm_num)]
  have hns : (⟨0, 0, 0, -(53 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular
      (160669154493 / 714867169) (62585670261174060 / 19113403497553) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  have hq := E53Desc.E53_descent_bound15
  rw [show (⟨0, 0, 0, -2809, 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -(53 ^ 2 : ℚ), 0⟩ by norm_num] at hq
  exact rank_one_family _ 53 rfl (by norm_num) hv _ _ hns (by norm_num) hq

/-- **WEAK BSD FOR y² = x³ − 2809x (n = 53), unconditional.** -/
theorem E53_weakBSD :
    WeierstrassCurve.Affine.NumberField.WeakBSD (⟨0, 0, 0, -(53 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine :=
  weakBSD_family 53 ⟨by norm_num, by norm_num⟩ _ (by norm_num) 89888 (by norm_num) E53_head E53_rank_one

-- n = 61

instance E61_isElliptic : (⟨0, 0, 0, -(61 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem E61_rank_one :
    Module.finrank ℤ (⟨0, 0, 0, -(61 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 1 := by
  have hv : padicValRat 2 (61 : ℚ) = 0 := by
    rw [show (61 : ℚ) = ((61 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 61 by norm_num)]
  have hns : (⟨0, 0, 0, -(61 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular
      (1360710469 / 1852321) (50020275760260 / 2521008881) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  have hq := E61Desc.E61_descent_bound15
  rw [show (⟨0, 0, 0, -3721, 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -(61 ^ 2 : ℚ), 0⟩ by norm_num] at hq
  exact rank_one_family _ 61 rfl (by norm_num) hv _ _ hns (by norm_num) hq

/-- **WEAK BSD FOR y² = x³ − 3721x (n = 61), unconditional.** -/
theorem E61_weakBSD :
    WeierstrassCurve.Affine.NumberField.WeakBSD (⟨0, 0, 0, -(61 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine :=
  weakBSD_family 61 ⟨by norm_num, by norm_num⟩ _ (by norm_num) 119072 (by norm_num) E61_head E61_rank_one

end Close5361

#print axioms E53_head
#print axioms E61_head
#print axioms E53_rank_one
#print axioms E53_weakBSD
#print axioms E61_rank_one
#print axioms E61_weakBSD
