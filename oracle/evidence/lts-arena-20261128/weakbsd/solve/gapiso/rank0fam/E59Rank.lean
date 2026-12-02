import E13Base

namespace R0F59

open WeierstrassCurve

namespace E59R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -3481, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -3481, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := by unfold E; infer_instance

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 59 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E] at he
  linear_combination he

end E59R

namespace E59R
open WeierstrassCurve WeierstrassCurve.Affine

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 59) (h3 : r3 ^ 2 = r1 ^ 2 + 59)
    (hns : E.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
  have h12 : r1 + r2 ≠ 0 := by
    intro h; have : r2 = -r1 := by linarith
    rw [this] at h2; nlinarith
  have h59 : r1 + r3 ≠ 0 := by
    intro h; have : r3 = -r1 := by linarith
    rw [this] at h3; nlinarith
  have h23 : r2 + r3 ≠ 0 := by
    intro h; have : r3 = -r2 := by linarith
    rw [this] at h3; nlinarith
  set xQ := r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3 with hxQ
  set yQ := (r1 + r2) * (r1 + r3) * (r2 + r3) with hyQdef
  have hyQ : yQ ≠ 0 := mul_ne_zero (mul_ne_zero h12 h59) h23
  -- Q on the curve: yQ² = xQ³ − 3481 xQ
  have hcurve : yQ ^ 2 = xQ ^ 3 - 3481 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 59)) * h2 + (xQ * (xQ - 59) + xQ * (r2 ^ 2 - (r1 ^ 2 - 59))) * h3
  have heq : E.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E]; linear_combination hcurve
  have hQ : E.Nonsingular xQ yQ := (E.equation_iff_nonsingular).1 heq
  -- the tangent slope at Q is r1 + r2 + r3
  have hslope : (3 * xQ ^ 2 - 3481) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 59) * h2 + (-2 * xQ + 59 - (r2 ^ 2 - (r1 ^ 2 - 59))) * h3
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

/-- B2 kernel direction: x, x−59, x+59 squares ⇒ P ∈ 2E. -/
theorem halve (x y : ℚ) (h : E.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 59) (hr3 : r3 ^ 2 = x + 59) :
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

end E59R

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

namespace E59R
open WeierstrassCurve WeierstrassCurve.Affine

theorem double_squares (x y : ℚ) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 3481) / (2 * y)) ^ 2 ∧
      x3 - 59 = ((x ^ 2 - 118 * x - 3481) / (2 * y)) ^ 2 ∧
      x3 + 59 = ((x ^ 2 + 118 * x - 3481) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E.slope x x y y = (3 * x ^ 2 - 3481) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    congr 1 <;> ring
  have hX : E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 3481) / (2 * y)) ^ 2 - 2 * x := by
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
  · have := gen (3 * x ^ 2 - 3481) (x ^ 2 + 3481) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 3481) (x ^ 2 - 118 * x - 3481) (-59)
      (by linear_combination (-(8 * x + 236)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 3481) (x ^ 2 + 118 * x - 3481) 59
      (by linear_combination (-(8 * x - 236)) * he)
    linear_combination this

end E59R

namespace E59D
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E59R.E.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-3481) else sq x, if x = 59 then sq 6962 else sq (x - 59))
end E59D

namespace E59D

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

end E59D

namespace E59D
open WeierstrassCurve WeierstrassCurve.Affine

theorem five_not_square (r : ℚ) : r ^ 2 ≠ 59 := by
  intro h
  have : IsSquare (59 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  first
  | (rw [Rat.isSquare_iff]; decide)
  | (rw [Rat.isSquare_iff]; norm_num)
  | (intro hs
     have hirr := (show Nat.Prime 59 by norm_num).irrational_sqrt
     obtain ⟨q, hq⟩ := hs
     apply hirr
     refine ⟨|q|, ?_⟩
     rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
     congr 1
     have : ((59 : ℚ) : ℝ) = ((q * q : ℚ) : ℝ) := by rw [hq]
     push_cast at this ⊢; rw [this]; ring)


theorem δ_self (x y : ℚ) (h : E59R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx59 : x ≠ 59) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx59, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx59))

/-- doubling: δ(2P) = 0 = δP + δP (generic x). -/
theorem δ_double (x y : ℚ) (h : E59R.E.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx59 : x ≠ 59) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx59]
  obtain ⟨x3, y3, h3, hsum, e0, e59, -⟩ := E59R.double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n59 : x3 ≠ 59 := by
    intro h59; rw [e0] at h59; exact five_not_square _ h59
  have n59' : x3 - 59 ≠ 0 := sub_ne_zero.2 n59
  simp only [δfun, if_neg n0, if_neg n59]
  have z0 : (x ^ 2 + 3481) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z59 : (x ^ 2 - 118 * x - 3481) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e59; simp at e59; exact n59' e59
  rw [e59, e0, sq_pow_two _ z0, sq_pow_two _ z59]; rfl

/-- inverse pair: δ(P + (-P)) = δ 0 = 0 = δP + δ(-P) (generic x). -/
theorem δ_neg_pair (x y : ℚ) (h : E59R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx59 : x ≠ 59) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx59, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx59))).symm

end E59D

namespace E59D

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha59 : a ≠ 59) (hb59 : b ≠ 59)
    (hab : a * b = -3481) (ht : (a - 59) * (b - 59) * (-59) = t ^ 2) :
    ((sq (-3481), sq (-59)) : Q2 × Q2) = (sq a, sq (a - 59)) + (sq b, sq (b - 59)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-3481) 3481 ha hb (by norm_num) ?_) ?_
  · show a * b * (-3481) = 3481 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha59) (sub_ne_zero.2 hb59) (by norm_num) ht

end E59D



/- /solve#6 step 19 kbk r1: the (59,0) chord class identity (twin of δ_origin_classes):
(x1-59)(x2-59) = 6962 (n_chord_vieta, n = 59) ⇒ δ(59,0) = (sq 59, sq 6962) = δP1 + δP2. -/
namespace E59D

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha59 : a ≠ 59) (hb59 : b ≠ 59)
    (hab : (a - 59) * (b - 59) = 6962) (hs : a * b * 59 = s ^ 2) :
    ((sq 59, sq 6962) : Q2 × Q2) = (sq a, sq (a - 59)) + (sq b, sq (b - 59)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 59 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 6962 6962 (sub_ne_zero.2 ha59) (sub_ne_zero.2 hb59) (by norm_num)
    (by rw [hab]; norm_num)

end E59D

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


namespace E59D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δfun_some (x y : ℚ) (h : E59R.E.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-3481) else sq x, if x = 59 then sq 6962 else sq (x - 59)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E59R.E.Nonsingular x1 y1) (h2 : E59R.E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a59 : x1 ≠ 59) (b0 : x2 ≠ 0) (b59 : x2 ≠ 59) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E59R.E.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E59R.E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E59R.E.addX x1 x2 (E59R.E.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E59R.E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 59 x1 y1 x2 y2 hx (E59R.eqn h1) (E59R.eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a59, if_neg b0, if_neg b59, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c59 : x3 ≠ 59 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c59]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 59 x1 y1 x2 y2 hx a0 b0 (E59R.eqn h1) (E59R.eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 59 + (y1 - l * x1)) a0 b0 a59 b59 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c59 : x3 = 59
    · rw [if_neg c0, if_pos c59, c59]
      rw [c59] at A B
      have hν : l * 59 + (y1 - l * x1) = 0 := by
        have : (l * 59 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 59) = y2 * (x1 - 59) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 59 x1 y1 x2 y2 hx a59 b59 (E59R.eqn h1) (E59R.eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a59 b59 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c59]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a59) (sub_ne_zero.2 b59) (sub_ne_zero.2 c59) B)

end E59D



/- /solve#6 step 21 (/winner) push: δ_add with the 2-torsion point T0 = (0,0) as a summand
(P generic, y ≠ 0): P + T0 = (-3481/x, ·) and δ(P + T0) = δP + δT0. -/
namespace E59D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_origin (x y : ℚ) (h : E59R.E.Nonsingular x y) (h0 : E59R.E.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a59 : x ≠ 59) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := E59R.eqn h
  have am59 : x ≠ -59 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E59R.E.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E59R.E.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E59R.E.addX x 0 (E59R.E.slope x 0 y 0) = -3481 / x := by
    rw [Affine.addX, hl]; simp [E59R.E]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-3481 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c59 : (-3481 / x : ℚ) ≠ 59 := by
    intro hc; apply am59; field_simp at hc; linarith
  have c59' : (-3481 / x : ℚ) - 59 ≠ 0 := sub_ne_zero.2 c59
  rw [if_neg c0, if_neg c59, if_neg a0, if_neg a59, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 59),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-3481) _ 3481 a0 (by norm_num) c0 ?_) ?_
  · show x * (-3481) * (-3481 / x) = 3481 ^ 2
    field_simp
  · show sq (-3481 / x - 59) = sq (x - 59) + sq (0 - 59)
    rw [show (0 : ℚ) - 59 = -59 by norm_num]
    refine sq_chord (x - 59) (-59) _ (59 * y / x) (sub_ne_zero.2 a59) (by norm_num) c59' ?_
    field_simp
    linear_combination (-59) * he

end E59D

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

/-! rank0fam: the class cut for N = 59 = 3 mod 8. Both a^2 - 2b^2 = N c^2 and a^2 + b^2 = N c^2 have
only the zero rational solution (mod-N infinite descent: 2 and -1 are non-residues mod N). -/

set_option maxRecDepth 400000 in
theorem key2 : ∀ a b : ZMod 59, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide
set_option maxRecDepth 400000 in
theorem keym : ∀ a b : ZMod 59, a ^ 2 = -1 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem nt_int (k : ℤ) (key : ∀ a b : ZMod 59, a ^ 2 = (k : ZMod 59) * b ^ 2 → a = 0 ∧ b = 0) :
    ∀ (m : ℕ) (U V W : ℤ), U.natAbs + V.natAbs + W.natAbs = m → U ^ 2 - k * V ^ 2 = 59 * W ^ 2 →
      U = 0 ∧ V = 0 ∧ W = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U V W hm h
    have hz : ((U : ZMod 59)) ^ 2 = (k : ZMod 59) * ((V : ZMod 59)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 59)) h
      push_cast at this
      rw [show ((59 : ZMod 59)) = 0 from rfl] at this
      simpa [sub_eq_zero] using this
    obtain ⟨hU, hV⟩ := key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = 59 * (U1 ^ 2 - k * V1 ^ 2) := by
      have h' : (59 : ℤ) * W ^ 2 = 59 * (59 * (U1 ^ 2 - k * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have hNW : (59 : ℤ) ∣ W := by
      have : (59 : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := hNW
    have h3 : U1 ^ 2 - k * V1 ^ 2 = 59 * W1 ^ 2 := by
      have h' : (59 : ℤ) * (U1 ^ 2 - k * V1 ^ 2) = 59 * (59 * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    by_cases h0 : U1 = 0 ∧ V1 = 0 ∧ W1 = 0
    · obtain ⟨a0, b0, c0⟩ := h0
      subst a0 b0 c0; simp
    · exfalso
      have hpos : 0 < U1.natAbs + V1.natAbs + W1.natAbs := by
        by_contra hc
        apply h0
        refine ⟨?_, ?_, ?_⟩ <;> omega
      have hlt : U1.natAbs + V1.natAbs + W1.natAbs < m := by
        rw [← hm]; simp only [Int.natAbs_mul]; norm_num; omega
      exact h0 (ih _ hlt U1 V1 W1 rfl h3)

theorem nt_rat (k : ℤ) (key : ∀ a b : ZMod 59, a ^ 2 = (k : ZMod 59) * b ^ 2 → a = 0 ∧ b = 0)
    (a b c : ℚ) (h : a ^ 2 - k * b ^ 2 = 59 * c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 := by
  set D : ℤ := (a.den : ℤ) * b.den * c.den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD]; push_cast
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast a.den_nz) (by exact_mod_cast b.den_nz))
      (by exact_mod_cast c.den_nz)
  have ha : a * D = (a.num * (b.den * c.den) : ℤ) := by
    rw [hD]; push_cast
    rw [show a * (↑a.den * ↑b.den * ↑c.den) = (a * a.den) * (b.den * c.den) by ring, Rat.mul_den_eq_num]
  have hb : b * D = (b.num * (a.den * c.den) : ℤ) := by
    rw [hD]; push_cast
    rw [show b * (↑a.den * ↑b.den * ↑c.den) = (b * b.den) * (a.den * c.den) by ring, Rat.mul_den_eq_num]
  have hc : c * D = (c.num * (a.den * b.den) : ℤ) := by
    rw [hD]; push_cast
    rw [show c * (↑a.den * ↑b.den * ↑c.den) = (c * c.den) * (a.den * b.den) by ring, Rat.mul_den_eq_num]
  have key' : ((a.num * (b.den * c.den) : ℤ) : ℚ) ^ 2 - (k : ℚ) * ((b.num * (a.den * c.den) : ℤ) : ℚ) ^ 2 =
      59 * ((c.num * (a.den * b.den) : ℤ) : ℚ) ^ 2 := by
    rw [← ha, ← hb, ← hc]; linear_combination (D : ℚ) ^ 2 * h
  have keyZ : (a.num * (b.den * c.den)) ^ 2 - k * (b.num * (a.den * c.den)) ^ 2 =
      59 * (c.num * (a.den * b.den)) ^ 2 := by exact_mod_cast key'
  obtain ⟨h1, h2, h3⟩ := nt_int k key _ _ _ _ rfl keyZ
  refine ⟨?_, ?_, ?_⟩
  · have : a * D = 0 := by rw [ha, h1]; simp
    exact (mul_eq_zero.1 this).resolve_right hD0
  · have : b * D = 0 := by rw [hb, h2]; simp
    exact (mul_eq_zero.1 this).resolve_right hD0
  · have : c * D = 0 := by rw [hc, h3]; simp
    exact (mul_eq_zero.1 this).resolve_right hD0

theorem NT2 (a b c : ℚ) (h : a ^ 2 - 2 * b ^ 2 = 59 * c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 :=
  nt_rat 2 (by exact_mod_cast key2) a b c (by exact_mod_cast h)

theorem NT1 (a b c : ℚ) (h : a ^ 2 + b ^ 2 = 59 * c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 :=
  nt_rat (-1) (by intro u v huv; exact keym u v (by simpa using huv)) a b c (by push_cast; linear_combination h)

/-- x + N carries the product class: x + N = c1 c2 r3^2 with r3 = y / (c1 c2 r1 r2). -/
theorem third_class (x y r1 r2 c1 c2 : ℚ) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = c1 * r1 ^ 2) (h2 : x - 59 = c2 * r2 ^ 2) :
    x + 59 = c1 * c2 * (y / (c1 * c2 * r1 * r2)) ^ 2 := by
  have hxx : x * (x - 59) = c1 * c2 * r1 ^ 2 * r2 ^ 2 := by rw [h2, h1]; ring
  have hy2 : y ^ 2 = (c1 * c2 * r1 ^ 2 * r2 ^ 2) * (x + 59) := by rw [← hxx]; linear_combination he
  have hD' : c1 * c2 * r1 * r2 ≠ 0 := by simp [hc1, hc2, hr1, hr2]
  rw [div_pow, mul_div_assoc', eq_comm, div_eq_iff (pow_ne_zero 2 hD')]
  linear_combination (c1 * c2) * hy2

theorem kill_1_2 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = 1 * r1 ^ 2) (h2 : x - 59 = 2 * r2 ^ 2) : False := by
  have hc : 1 * r1 ^ 2 - 2 * r2 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (r1) (r2) (1) (by linear_combination 1 * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_1_59 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = 1 * r1 ^ 2) (h2 : x - 59 = 59 * r2 ^ 2) : False := by
  have hc : 1 * r1 ^ 2 - 59 * r2 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (r2) (1) (r1 / 59) (by linear_combination (-1 / 59) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m1_m2 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = (-1) * r1 ^ 2) (h2 : x - 59 = (-2) * r2 ^ 2) : False := by
  have hc : (-1) * r1 ^ 2 - (-2) * r2 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (r1 + 2 * r2) (r1 + r2) (1) (by linear_combination 1 * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m1_m118 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = (-1) * r1 ^ 2) (h2 : x - 59 = (-118) * r2 ^ 2) : False := by
  have hc : (-1) * r1 ^ 2 - (-118) * r2 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (1 + 2 * r2) (1 + r2) (r1 / 59) (by linear_combination (1 / 59) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m59_m1 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = (-59) * r1 ^ 2) (h2 : x - 59 = (-1) * r2 ^ 2) : False := by
  have hc : (-59) * r1 ^ 2 - (-1) * r2 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (r1) (1) (r2 / 59) (by linear_combination (-1 / 59) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m59_m2 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = (-59) * r1 ^ 2) (h2 : x - 59 = (-2) * r2 ^ 2) : False := by
  have hc : (-59) * r1 ^ 2 - (-2) * r2 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (1 + r1) (1 - r1) (2 * r2 / 59) (by linear_combination (-2 / 59) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_1_118 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = 1 * r1 ^ 2) (h2 : x - 59 = 118 * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 1 118 hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / (1 * 118 * r1 * r2)
  have hc : 1 * 118 * r3 ^ 2 - 1 * r1 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (1 + 2 * r3) (1 + r3) (r1 / 59) (by linear_combination (1 / 59) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_59_1 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = 59 * r1 ^ 2) (h2 : x - 59 = 1 * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 59 1 hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / (59 * 1 * r1 * r2)
  have hc : 59 * 1 * r3 ^ 2 - 1 * r2 ^ 2 = 118 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (r3) (1) (r2 / 59) (by linear_combination (1 / 59) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_59_59 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = 59 * r1 ^ 2) (h2 : x - 59 = 59 * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 59 59 hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / (59 * 59 * r1 * r2)
  have hc : 59 * 59 * r3 ^ 2 - 59 * r1 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (r1) (1) (r3) (by linear_combination (-1 / 59) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_59_118 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = 59 * r1 ^ 2) (h2 : x - 59 = 118 * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 59 118 hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / (59 * 118 * r1 * r2)
  have hc : 59 * 118 * r3 ^ 2 - 59 * r1 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (1 + r1) (1 - r1) (2 * r3) (by linear_combination (-2 / 59) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m1_m1 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = (-1) * r1 ^ 2) (h2 : x - 59 = (-1) * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 (-1) (-1) hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / ((-1) * (-1) * r1 * r2)
  have hc : (-1) * (-1) * r3 ^ 2 - (-1) * r1 ^ 2 = 59 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (r3) (r1) (1) (by linear_combination 1 * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m59_m59 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 3481 * x) (h1 : x = (-59) * r1 ^ 2) (h2 : x - 59 = (-59) * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 (-59) (-59) hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / ((-59) * (-59) * r1 * r2)
  have hc : (-59) * (-59) * r3 ^ 2 - (-59) * r2 ^ 2 = 118 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (r2 + 2) (r2 + 1) (r3) (by linear_combination (-1 / 59) * hc)
  first | linarith | norm_num at ha hb hcz


/- COWBOY R59 (GAP B2.3 on E59 itself): every affine point with y ≠ 0 has x = g·r² with g ∣ 3481 and
x − 59 = g'·r'² with g' ∣ 6962 (num/den clearing + den_is_square + square_class_of_mul). -/
namespace E59Img

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 3481 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 59 * x.den) * (x.num + 59 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 3481 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 3481 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 59 * x.den) * (x.num + 59 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 59 * x.den) * (x.num + 59 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem first_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 3481 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 3481 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 59 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - 59 * e) * (m + 59 * e))) Z 3481 hm0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 59 * e) * (m + 59 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 3481 * e ^ 2 := by
        have : 3481 * e ^ 2 = m * m - (m - 59 * e) * (m + 59 * e) := by ring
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

theorem second_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 3481 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 6962 ∧ ∃ r : ℚ, r ≠ 0 ∧ x - 59 = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 59 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  have hu0 : m - 59 * e ≠ 0 := by
    intro h0
    have hx59 : x = 59 := by
      rw [hxe]; have : (m : ℚ) = 59 * e := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    apply hy; have : y ^ 2 = 0 := by rw [h, hx59]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul (m - 59 * e) (e * (m * (m + 59 * e))) Z 6962 hu0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 59 * e) e := by
        rw [show m - 59 * e = m + (-59) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 59 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 6962 * e ^ 2 := by
        have : 6962 * e ^ 2 = m * (m + 59 * e) - (m - 59 * e) * (m + 118 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hu0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hx59e : x - 59 = ((m - 59 * e : ℤ) : ℚ) / e := by
    rw [hxe]; push_cast; field_simp
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx59e, h', hea]; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx59e, h', hea]; push_cast; field_simp

end E59Img

namespace E59D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

theorem sq3481 : sq (3481 : ℚ) = sq 1 := by
  rw [show (3481 : ℚ) = 1 * 59 ^ 2 by norm_num, sq_scale 1 59 one_ne_zero (by norm_num)]
theorem sqm3481 : sq (-3481 : ℚ) = sq (-1) := by
  rw [show (-3481 : ℚ) = -1 * 59 ^ 2 by norm_num, sq_scale (-1) 59 (by norm_num) (by norm_num)]
theorem sq6962 : sq (6962 : ℚ) = sq 2 := by
  rw [show (6962 : ℚ) = 2 * 59 ^ 2 by norm_num, sq_scale 2 59 (by norm_num) (by norm_num)]
theorem sqm6962 : sq (-6962 : ℚ) = sq (-2) := by
  rw [show (-6962 : ℚ) = -2 * 59 ^ 2 by norm_num, sq_scale (-2) 59 (by norm_num) (by norm_num)]

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 59, sq 2), (sq (-1), sq (-59)), (sq (-59), sq (-118))].toFinset

theorem S_card : S.card ≤ 4 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

set_option maxHeartbeats 40000000 in
theorem div3481 (g : ℤ) (hg : g ∣ 3481) : g = 1 ∨ g = -1 ∨ g = 59 ∨ g = -59 ∨ g = 3481 ∨ g = -3481 := by
  have hb : g.natAbs ≤ 3481 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -3481 ≤ g := by omega
  have h2 : g ≤ 3481 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 40000000 in
theorem div6962 (g : ℤ) (hg : g ∣ 6962) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 ∨ g = 59 ∨ g = -59 ∨ g = 118 ∨
    g = -118 ∨ g = 3481 ∨ g = -3481 ∨ g = 6962 ∨ g = -6962 := by
  have hb : g.natAbs ≤ 6962 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -6962 ≤ g := by omega
  have h2 : g ≤ 6962 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 16000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 3481 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 59)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx59 : x ≠ 59 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hprod : 0 ≤ x * (x - 59) * (x + 59) := by nlinarith [sq_nonneg y]
  have hA : 0 < x → 0 < x - 59 := by
    intro hx; by_contra hc; push_neg at hc
    have : x - 59 < 0 := lt_of_le_of_ne hc (sub_ne_zero.2 hx59)
    have h1 : x * (x - 59) < 0 := mul_neg_of_pos_of_neg hx this
    have h2 : x * (x - 59) * (x + 59) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  have hB : 0 < x - 59 → 0 < x := by intro h; linarith
  obtain ⟨g1, hg1, r1, hr1, hx1⟩ := E59Img.first_coord x y he hy
  obtain ⟨g2, hg2, r2, hr2, hx2⟩ := E59Img.second_coord x y he hy
  have p1 : 0 < r1 ^ 2 := by positivity
  have p2 : 0 < r2 ^ 2 := by positivity
  have g10 : (g1 : ℚ) ≠ 0 := by
    have : g1 ≠ 0 := by rintro rfl; norm_num at hg1
    exact_mod_cast this
  have g20 : (g2 : ℚ) ≠ 0 := by
    have : g2 ≠ 0 := by rintro rfl; norm_num at hg2
    exact_mod_cast this
  rw [hx2, hx1, sq_scale _ _ g10 hr1, sq_scale _ _ g20 hr2]
  rcases div3481 g1 hg1 with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases div6962 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; simp only [sq3481, sqm3481, sq6962, sqm6962, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_2 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_59 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_118 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq3481, sqm3481, sq6962, sqm6962, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_2 x y (1 * r1) (59 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
  · rcases div6962 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m1 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m2 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq3481, sqm3481, sq6962, sqm6962, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m118 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m1 x y (1 * r1) (59 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m2 x y (1 * r1) (59 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
  · rcases div6962 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; exact (kill_59_1 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq3481, sqm3481, sq6962, sqm6962, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_59_59 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_59_118 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_59_1 x y (1 * r1) (59 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq3481, sqm3481, sq6962, sqm6962, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
  · rcases div6962 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m59_m1 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m59_m2 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m59_m59 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq3481, sqm3481, sq6962, sqm6962, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m59_m1 x y (1 * r1) (59 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m59_m2 x y (1 * r1) (59 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
  · rcases div6962 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; simp only [sq3481, sqm3481, sq6962, sqm6962, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_2 x y (59 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_59 x y (59 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_118 x y (59 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq3481, sqm3481, sq6962, sqm6962, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_2 x y (59 * r1) (59 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
  · rcases div6962 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m1 x y (59 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m2 x y (59 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq3481, sqm3481, sq6962, sqm6962, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m118 x y (59 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m1 x y (59 * r1) (59 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m2 x y (59 * r1) (59 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim

end E59D



/- COWBOY R7: GAP B2 CLOSED - δ is a homomorphism on ALL of E59(ℚ), ker δ = 2E, image ⊆ S (4),
hence |E59/2E59| ≤ 4, rank ≤ 1, rank = 1. -/
namespace E59D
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

theorem sq_five_ne : sq (59 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 59 (by norm_num) h
  exact five_not_square r hr.symm

/-- the product rule on explicit nonzero numerals -/
theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E59R.E.negY x 0 = 0 := by simp [E59R.E, Affine.negY]

/-- addition of two points with y = 0 and different x: the third 2-torsion point (x3 = -x1-x2). -/
theorem add_tors (x1 x2 : ℚ) (h1 : E59R.E.Nonsingular x1 0) (h2 : E59R.E.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-3481) else sq (-x1 - x2),
       if -x1 - x2 = 59 then sq 6962 else sq (-x1 - x2 - 59)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E59R.E.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E59R.E.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E59R.E.addX x1 x2 (E59R.E.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E59R.E]
  rw [hX]

end E59D


/- COWBOY R8: δ is a homomorphism on all of E59(ℚ); ker = 2E; image ⊆ S; GAP B2 CLOSED. -/
namespace E59D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E59R.E.Nonsingular x 0) : x = 0 ∨ x = 59 ∨ x = -59 := by
  have he := E59R.eqn h
  have : x * (x - 59) * (x + 59) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x059 (x y : ℚ) (h : E59R.E.Nonsingular x y) (hx : x = 0 ∨ x = 59) : y = 0 := by
  have he := E59R.eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E59R.E.Nonsingular x1 y1) (h2 : E59R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a59 : x1 ≠ 59) (b0 : x2 ≠ 0) (b59 : x2 ≠ 59) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E59R.eqn h1
    have e2 := E59R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E59R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a59).symm
      · exact δ_double x1 y2 h1 hy0 a0 a59
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E59R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E59R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a59
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a59 b0 b59

theorem δ_add_P_T59 (x y : ℚ) (h : E59R.E.Nonsingular x y) (h59 : E59R.E.Nonsingular 59 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a59 : x ≠ 59) :
    δfun (.some x y h + .some 59 0 h59) = δfun (.some x y h) + δfun (.some 59 0 h59) := by
  have he := E59R.eqn h
  have am59 : x ≠ -59 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d59 : x - 59 ≠ 0 := sub_ne_zero.2 a59
  have p59 : x + 59 ≠ 0 := by intro h'; apply am59; linarith
  have hxy : ¬(x = 59 ∧ y = E59R.E.negY 59 0) := fun h' => a59 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E59R.E.slope x 59 y 0 = (y - 0) / (x - 59) := Affine.slope_of_X_ne a59
  have hX : E59R.E.addX x 59 (E59R.E.slope x 59 y 0) = 59 * (x + 59) / (x - 59) := by
    rw [Affine.addX, hl]; simp [E59R.E]
    rw [div_pow, eq_div_iff d59]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 59) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 59)) * he
  rw [hX]
  have c0 : 59 * (x + 59) / (x - 59) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p59) d59
  have c59' : 59 * (x + 59) / (x - 59) - 59 = 6962 / (x - 59) := by field_simp; ring
  have c59 : 59 * (x + 59) / (x - 59) ≠ 59 := by
    intro hc; have : 6962 / (x - 59) = 0 := by rw [← c59', hc]; ring
    exact (div_ne_zero (by norm_num) d59) this
  rw [if_neg c0, if_neg c59, if_neg a0, if_neg a59, if_neg (by norm_num : (59 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c59']
  refine Prod.ext (sq_chord x 59 _ (59 * y / (x - 59)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 59) 6962 _ 6962 d59 (by norm_num) (div_ne_zero (by norm_num) d59) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-3481 * (x - 59)) * he
    | linear_combination (-3481) * he
  · field_simp

theorem δ_add_T0 (P : E59R.E.Point) (h0 : E59R.E.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x059 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx59 : x = 59
  · subst hx59
    have := y_of_x059 59 y h (Or.inr rfl); subst this
    rw [add_tors 59 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-59) = sq 59 + sq (-3481)
      rw [sqm 59 (-3481) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-59) _ 59 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-118) = sq 6962 + sq (-59)
      rw [sqm 6962 (-59) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-118) _ 59 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm59 : x = -59 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx59 | exact h'
    subst hm59
    rw [add_tors (-59) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq 59 = sq (-59) + sq (-3481)
      rw [sqm (-59) (-3481) (by norm_num) (by norm_num)]
      exact (sq_eq_of 59 _ 59 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 6962 = sq (-118) + sq (-59)
      rw [sqm (-118) (-59) (by norm_num) (by norm_num)]
      exact (sq_eq_of 6962 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx59

theorem δ_add_T59 (P : E59R.E.Point) (h59 : E59R.E.Nonsingular 59 0) :
    δfun (P + .some 59 0 h59) = δfun P + δfun (.some 59 0 h59) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x059 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 59 h h59 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-59) = sq (-3481) + sq 59
      rw [sqm (-3481) 59 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-59) _ 59 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-118) = sq (-59) + sq 6962
      rw [sqm (-59) 6962 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-118) _ 59 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx59 : x = 59
  · subst hx59
    have := y_of_x059 59 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 59).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm59 : x = -59 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx59 | exact h'
    subst hm59
    rw [add_tors (-59) 59 h h59 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-3481) = sq (-59) + sq 59
      rw [sqm (-59) 59 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-3481) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-59) = sq (-118) + sq 6962
      rw [sqm (-118) 6962 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-59) _ 118 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T59 x y h h59 hy hx0 hx59

theorem δ_add_all (P Q : E59R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x059 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b59 : x2 = 59
  · subst b59; have := y_of_x059 59 y2 h2 (Or.inr rfl); subst this; exact δ_add_T59 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x059 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a59 : x1 = 59
  · subst a59; have := y_of_x059 59 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T59, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a59 b0 b59

noncomputable def δh : E59R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E59R.E.Point) 2).range := by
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
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-3481) (by norm_num))
    by_cases hx59 : x = 59
    · rw [if_neg hx0, hx59] at h1; exact absurd h1 sq_five_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx59] at h2
    by_cases hy : y = 0
    · subst hy
      have hm59 : x = -59 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx59 | exact h'
      rw [hm59] at h1; exact absurd h1 (sq_neg_ne (-59) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 59) (sub_ne_zero.2 hx59) h2
    have he := E59R.eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 59 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := E59R.halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E59R.E.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]; norm_num; rw [sqm3481]; simp [S]
  by_cases hx59 : x = 59
  · rw [if_neg hx0, if_pos hx59, hx59, sq6962]; simp [S]
  rw [if_neg hx0, if_neg hx59]
  by_cases hy : y = 0
  · subst hy
    have hm59 : x = -59 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx59 | exact h'
    rw [hm59]; norm_num; simp [S]
  exact image_generic x y (by have := E59R.eqn h; linear_combination this) hy

end E59D

theorem E59_descent_bound4_E :
    Nat.card (E59R.E.Point ⧸ (zsmulAddGroupHom (α := E59R.E.Point) 2).range) ≤ 4 :=
  (card_quot_two_le_of_descent E59D.δh E59D.δh_ker E59D.S E59D.δh_img).trans E59D.S_card

/-- the goal, stated on the literal curve y^2 = x^3 - 3481x. -/
theorem E59_descent_bound4 :
    Nat.card ((⟨0,0,0,-3481,0⟩ : WeierstrassCurve ℚ).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (⟨0,0,0,-3481,0⟩ : WeierstrassCurve ℚ).toAffine.Point) 2).range) ≤ 4 :=
  E59_descent_bound4_E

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

/-- **RANK ZERO for y² = x³ − 3481x**: Mordell-Weil + four rational 2-torsion points + |E/2E| ≤ 4. -/
theorem E59_rank_zero : Module.finrank ℤ (⟨0, 0, 0, -3481, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 := by
  haveI : Module.Finite ℤ (⟨0, 0, 0, -3481, 0⟩ : WeierstrassCurve ℚ).toAffine.Point := mordell_weil_Q _
  obtain ⟨T2, hc, ht⟩ := En_two_torsion (⟨0, 0, 0, -3481, 0⟩ : WeierstrassCurve ℚ) 59 (by norm_num) (by norm_num)
  have h1 := B1.two_pow_finrank_mul_card_le _ T2 ht
  rw [hc] at h1
  have h2 := h1.trans E59_descent_bound4
  by_contra hr
  have : 2 ^ 1 ≤ 2 ^ Module.finrank ℤ (⟨0, 0, 0, -3481, 0⟩ : WeierstrassCurve ℚ).toAffine.Point :=
    Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr hr)
  omega

end R0F59

#print axioms R0F59.E59_rank_zero
