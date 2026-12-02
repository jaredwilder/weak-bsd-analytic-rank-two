import Mathlib
/-! Adapted from Claude /root/arena/solve/descn/e29d.lean.
Specialized two-descent map for E_2605.
No rank upper bound claimed. -/
namespace FearlessE2605
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

open WeierstrassCurve

namespace E2605R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -6786025, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -6786025, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := by unfold E; infer_instance

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 2605 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E] at he
  linear_combination he

end E2605R

namespace E2605R
open WeierstrassCurve WeierstrassCurve.Affine

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 2605) (h3 : r3 ^ 2 = r1 ^ 2 + 2605)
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
  -- Q on the curve: yQ² = xQ³ − 6786025 xQ
  have hcurve : yQ ^ 2 = xQ ^ 3 - 6786025 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 2605)) * h2 + (xQ * (xQ - 2605) + xQ * (r2 ^ 2 - (r1 ^ 2 - 2605))) * h3
  have heq : E.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E]; linear_combination hcurve
  have hQ : E.Nonsingular xQ yQ := (E.equation_iff_nonsingular).1 heq
  -- the tangent slope at Q is r1 + r2 + r3
  have hslope : (3 * xQ ^ 2 - 6786025) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 2605) * h2 + (-2 * xQ + 2605 - (r2 ^ 2 - (r1 ^ 2 - 2605))) * h3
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

/-- B2 kernel direction: x, x−2605, x+2605 squares ⇒ P ∈ 2E. -/
theorem halve (x y : ℚ) (h : E.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 2605) (hr3 : r3 ^ 2 = x + 2605) :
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

end E2605R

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

namespace E2605R
open WeierstrassCurve WeierstrassCurve.Affine

theorem double_squares (x y : ℚ) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 6786025) / (2 * y)) ^ 2 ∧
      x3 - 2605 = ((x ^ 2 - 5210 * x - 6786025) / (2 * y)) ^ 2 ∧
      x3 + 2605 = ((x ^ 2 + 5210 * x - 6786025) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E.slope x x y y = (3 * x ^ 2 - 6786025) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    congr 1 <;> ring
  have hX : E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 6786025) / (2 * y)) ^ 2 - 2 * x := by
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
  · have := gen (3 * x ^ 2 - 6786025) (x ^ 2 + 6786025) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 6786025) (x ^ 2 - 5210 * x - 6786025) (-2605)
      (by linear_combination (-(8 * x + 10420)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 6786025) (x ^ 2 + 5210 * x - 6786025) 2605
      (by linear_combination (-(8 * x - 10420)) * he)
    linear_combination this

end E2605R

namespace E2605D
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E2605R.E.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-6786025) else sq x, if x = 2605 then sq 13572050 else sq (x - 2605))
end E2605D

namespace E2605D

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

end E2605D

namespace E2605D
open WeierstrassCurve WeierstrassCurve.Affine

theorem five_not_square (r : ℚ) : r ^ 2 ≠ 2605 := by
  intro h
  have : IsSquare (2605 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  first
  | (rw [Rat.isSquare_iff]; decide)
  | (rw [Rat.isSquare_iff]; norm_num)
  | (intro hs
     have hirr := (show Nat.Prime 2605 by norm_num).irrational_sqrt
     obtain ⟨q, hq⟩ := hs
     apply hirr
     refine ⟨|q|, ?_⟩
     rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
     congr 1
     have : ((2605 : ℚ) : ℝ) = ((q * q : ℚ) : ℝ) := by rw [hq]
     push_cast at this ⊢; rw [this]; ring)


theorem δ_self (x y : ℚ) (h : E2605R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx2605 : x ≠ 2605) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx2605, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx2605))

/-- doubling: δ(2P) = 0 = δP + δP (generic x). -/
theorem δ_double (x y : ℚ) (h : E2605R.E.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx2605 : x ≠ 2605) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx2605]
  obtain ⟨x3, y3, h3, hsum, e0, e2605, -⟩ := E2605R.double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n2605 : x3 ≠ 2605 := by
    intro h2605; rw [e0] at h2605; exact five_not_square _ h2605
  have n2605' : x3 - 2605 ≠ 0 := sub_ne_zero.2 n2605
  simp only [δfun, if_neg n0, if_neg n2605]
  have z0 : (x ^ 2 + 6786025) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z2605 : (x ^ 2 - 5210 * x - 6786025) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e2605; simp at e2605; exact n2605' e2605
  rw [e2605, e0, sq_pow_two _ z0, sq_pow_two _ z2605]; rfl

/-- inverse pair: δ(P + (-P)) = δ 0 = 0 = δP + δ(-P) (generic x). -/
theorem δ_neg_pair (x y : ℚ) (h : E2605R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx2605 : x ≠ 2605) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx2605, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx2605))).symm

end E2605D

namespace E2605D

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha2605 : a ≠ 2605) (hb2605 : b ≠ 2605)
    (hab : a * b = -6786025) (ht : (a - 2605) * (b - 2605) * (-2605) = t ^ 2) :
    ((sq (-6786025), sq (-2605)) : Q2 × Q2) = (sq a, sq (a - 2605)) + (sq b, sq (b - 2605)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-6786025) 6786025 ha hb (by norm_num) ?_) ?_
  · show a * b * (-6786025) = 6786025 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha2605) (sub_ne_zero.2 hb2605) (by norm_num) ht

end E2605D



/- /solve#6 step 19 kbk r1: the (2605,0) chord class identity (twin of δ_origin_classes):
(x1-2605)(x2-2605) = 13572050 (n_chord_vieta, n = 2605) ⇒ δ(2605,0) = (sq 2605, sq 13572050) = δP1 + δP2. -/
namespace E2605D

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha2605 : a ≠ 2605) (hb2605 : b ≠ 2605)
    (hab : (a - 2605) * (b - 2605) = 13572050) (hs : a * b * 2605 = s ^ 2) :
    ((sq 2605, sq 13572050) : Q2 × Q2) = (sq a, sq (a - 2605)) + (sq b, sq (b - 2605)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 2605 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 13572050 13572050 (sub_ne_zero.2 ha2605) (sub_ne_zero.2 hb2605) (by norm_num)
    (by rw [hab]; norm_num)

end E2605D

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


namespace E2605D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δfun_some (x y : ℚ) (h : E2605R.E.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-6786025) else sq x, if x = 2605 then sq 13572050 else sq (x - 2605)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E2605R.E.Nonsingular x1 y1) (h2 : E2605R.E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a2605 : x1 ≠ 2605) (b0 : x2 ≠ 0) (b2605 : x2 ≠ 2605) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E2605R.E.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E2605R.E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E2605R.E.addX x1 x2 (E2605R.E.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E2605R.E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 2605 x1 y1 x2 y2 hx (E2605R.eqn h1) (E2605R.eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a2605, if_neg b0, if_neg b2605, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c2605 : x3 ≠ 2605 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c2605]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 2605 x1 y1 x2 y2 hx a0 b0 (E2605R.eqn h1) (E2605R.eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 2605 + (y1 - l * x1)) a0 b0 a2605 b2605 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c2605 : x3 = 2605
    · rw [if_neg c0, if_pos c2605, c2605]
      rw [c2605] at A B
      have hν : l * 2605 + (y1 - l * x1) = 0 := by
        have : (l * 2605 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 2605) = y2 * (x1 - 2605) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 2605 x1 y1 x2 y2 hx a2605 b2605 (E2605R.eqn h1) (E2605R.eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a2605 b2605 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c2605]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a2605) (sub_ne_zero.2 b2605) (sub_ne_zero.2 c2605) B)

end E2605D



/- /solve#6 step 21 (/winner) push: δ_add with the 2-torsion point T0 = (0,0) as a summand
(P generic, y ≠ 0): P + T0 = (-6786025/x, ·) and δ(P + T0) = δP + δT0. -/
namespace E2605D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_origin (x y : ℚ) (h : E2605R.E.Nonsingular x y) (h0 : E2605R.E.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a2605 : x ≠ 2605) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := E2605R.eqn h
  have am2605 : x ≠ -2605 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E2605R.E.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E2605R.E.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E2605R.E.addX x 0 (E2605R.E.slope x 0 y 0) = -6786025 / x := by
    rw [Affine.addX, hl]; simp [E2605R.E]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-6786025 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c2605 : (-6786025 / x : ℚ) ≠ 2605 := by
    intro hc; apply am2605; field_simp at hc; linarith
  have c2605' : (-6786025 / x : ℚ) - 2605 ≠ 0 := sub_ne_zero.2 c2605
  rw [if_neg c0, if_neg c2605, if_neg a0, if_neg a2605, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 2605),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-6786025) _ 6786025 a0 (by norm_num) c0 ?_) ?_
  · show x * (-6786025) * (-6786025 / x) = 6786025 ^ 2
    field_simp
  · show sq (-6786025 / x - 2605) = sq (x - 2605) + sq (0 - 2605)
    rw [show (0 : ℚ) - 2605 = -2605 by norm_num]
    refine sq_chord (x - 2605) (-2605) _ (2605 * y / x) (sub_ne_zero.2 a2605) (by norm_num) c2605' ?_
    field_simp
    linear_combination (-2605) * he

end E2605D

namespace E2605D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

theorem sq6786025 : sq (6786025 : ℚ) = sq 1 := by
  rw [show (6786025 : ℚ) = 1 * 2605 ^ 2 by norm_num, sq_scale 1 2605 one_ne_zero (by norm_num)]
theorem sqm6786025 : sq (-6786025 : ℚ) = sq (-1) := by
  rw [show (-6786025 : ℚ) = -1 * 2605 ^ 2 by norm_num, sq_scale (-1) 2605 (by norm_num) (by norm_num)]
theorem sq13572050 : sq (13572050 : ℚ) = sq 2 := by
  rw [show (13572050 : ℚ) = 2 * 2605 ^ 2 by norm_num, sq_scale 2 2605 (by norm_num) (by norm_num)]
theorem sqm13572050 : sq (-13572050 : ℚ) = sq (-2) := by
  rw [show (-13572050 : ℚ) = -2 * 2605 ^ 2 by norm_num, sq_scale (-2) 2605 (by norm_num) (by norm_num)]

end E2605D
namespace E2605D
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

theorem sq_five_ne : sq (2605 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 2605 (by norm_num) h
  exact five_not_square r hr.symm

/-- the product rule on explicit nonzero numerals -/
theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E2605R.E.negY x 0 = 0 := by simp [E2605R.E, Affine.negY]

/-- addition of two points with y = 0 and different x: the third 2-torsion point (x3 = -x1-x2). -/
theorem add_tors (x1 x2 : ℚ) (h1 : E2605R.E.Nonsingular x1 0) (h2 : E2605R.E.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-6786025) else sq (-x1 - x2),
       if -x1 - x2 = 2605 then sq 13572050 else sq (-x1 - x2 - 2605)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E2605R.E.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E2605R.E.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E2605R.E.addX x1 x2 (E2605R.E.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E2605R.E]
  rw [hX]

end E2605D


/- COWBOY R8: δ is a homomorphism on all of E2605(ℚ); ker = 2E; image ⊆ S; GAP B2 CLOSED. -/
namespace E2605D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E2605R.E.Nonsingular x 0) : x = 0 ∨ x = 2605 ∨ x = -2605 := by
  have he := E2605R.eqn h
  have : x * (x - 2605) * (x + 2605) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x029 (x y : ℚ) (h : E2605R.E.Nonsingular x y) (hx : x = 0 ∨ x = 2605) : y = 0 := by
  have he := E2605R.eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E2605R.E.Nonsingular x1 y1) (h2 : E2605R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a2605 : x1 ≠ 2605) (b0 : x2 ≠ 0) (b2605 : x2 ≠ 2605) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E2605R.eqn h1
    have e2 := E2605R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E2605R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a2605).symm
      · exact δ_double x1 y2 h1 hy0 a0 a2605
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E2605R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E2605R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a2605
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a2605 b0 b2605

theorem δ_add_P_T2605 (x y : ℚ) (h : E2605R.E.Nonsingular x y) (h2605 : E2605R.E.Nonsingular 2605 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a2605 : x ≠ 2605) :
    δfun (.some x y h + .some 2605 0 h2605) = δfun (.some x y h) + δfun (.some 2605 0 h2605) := by
  have he := E2605R.eqn h
  have am2605 : x ≠ -2605 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d2605 : x - 2605 ≠ 0 := sub_ne_zero.2 a2605
  have p2605 : x + 2605 ≠ 0 := by intro h'; apply am2605; linarith
  have hxy : ¬(x = 2605 ∧ y = E2605R.E.negY 2605 0) := fun h' => a2605 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E2605R.E.slope x 2605 y 0 = (y - 0) / (x - 2605) := Affine.slope_of_X_ne a2605
  have hX : E2605R.E.addX x 2605 (E2605R.E.slope x 2605 y 0) = 2605 * (x + 2605) / (x - 2605) := by
    rw [Affine.addX, hl]; simp [E2605R.E]
    rw [div_pow, eq_div_iff d2605]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 2605) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 2605)) * he
  rw [hX]
  have c0 : 2605 * (x + 2605) / (x - 2605) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p2605) d2605
  have c2605' : 2605 * (x + 2605) / (x - 2605) - 2605 = 13572050 / (x - 2605) := by field_simp; ring
  have c2605 : 2605 * (x + 2605) / (x - 2605) ≠ 2605 := by
    intro hc; have : 13572050 / (x - 2605) = 0 := by rw [← c2605', hc]; ring
    exact (div_ne_zero (by norm_num) d2605) this
  rw [if_neg c0, if_neg c2605, if_neg a0, if_neg a2605, if_neg (by norm_num : (2605 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c2605']
  refine Prod.ext (sq_chord x 2605 _ (2605 * y / (x - 2605)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 2605) 13572050 _ 13572050 d2605 (by norm_num) (div_ne_zero (by norm_num) d2605) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-6786025 * (x - 2605)) * he
    | linear_combination (-6786025) * he
  · field_simp

theorem δ_add_T0 (P : E2605R.E.Point) (h0 : E2605R.E.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x029 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx2605 : x = 2605
  · subst hx2605
    have := y_of_x029 2605 y h (Or.inr rfl); subst this
    rw [add_tors 2605 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-2605) = sq 2605 + sq (-6786025)
      rw [sqm 2605 (-6786025) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-2605) _ 2605 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-5210) = sq 13572050 + sq (-2605)
      rw [sqm 13572050 (-2605) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-5210) _ 2605 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm2605 : x = -2605 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx2605 | exact h'
    subst hm2605
    rw [add_tors (-2605) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq 2605 = sq (-2605) + sq (-6786025)
      rw [sqm (-2605) (-6786025) (by norm_num) (by norm_num)]
      exact (sq_eq_of 2605 _ 2605 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 13572050 = sq (-5210) + sq (-2605)
      rw [sqm (-5210) (-2605) (by norm_num) (by norm_num)]
      exact (sq_eq_of 13572050 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx2605

theorem δ_add_T2605 (P : E2605R.E.Point) (h2605 : E2605R.E.Nonsingular 2605 0) :
    δfun (P + .some 2605 0 h2605) = δfun P + δfun (.some 2605 0 h2605) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x029 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 2605 h h2605 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-2605) = sq (-6786025) + sq 2605
      rw [sqm (-6786025) 2605 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-2605) _ 2605 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-5210) = sq (-2605) + sq 13572050
      rw [sqm (-2605) 13572050 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-5210) _ 2605 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx2605 : x = 2605
  · subst hx2605
    have := y_of_x029 2605 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 2605).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm2605 : x = -2605 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx2605 | exact h'
    subst hm2605
    rw [add_tors (-2605) 2605 h h2605 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-6786025) = sq (-2605) + sq 2605
      rw [sqm (-2605) 2605 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-6786025) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-2605) = sq (-5210) + sq 13572050
      rw [sqm (-5210) 13572050 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-2605) _ 5210 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T2605 x y h h2605 hy hx0 hx2605

theorem δ_add_all (P Q : E2605R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x029 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b2605 : x2 = 2605
  · subst b2605; have := y_of_x029 2605 y2 h2 (Or.inr rfl); subst this; exact δ_add_T2605 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x029 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a2605 : x1 = 2605
  · subst a2605; have := y_of_x029 2605 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T2605, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a2605 b0 b2605

noncomputable def δh : E2605R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E2605R.E.Point) 2).range := by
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
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-6786025) (by norm_num))
    by_cases hx2605 : x = 2605
    · rw [if_neg hx0, hx2605] at h1; exact absurd h1 sq_five_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx2605] at h2
    by_cases hy : y = 0
    · subst hy
      have hm2605 : x = -2605 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx2605 | exact h'
      rw [hm2605] at h1; exact absurd h1 (sq_neg_ne (-2605) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 2605) (sub_ne_zero.2 hx2605) h2
    have he := E2605R.eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 2605 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := E2605R.halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

end E2605D
end FearlessE2605

#print axioms FearlessE2605.E2605D.δh_ker
