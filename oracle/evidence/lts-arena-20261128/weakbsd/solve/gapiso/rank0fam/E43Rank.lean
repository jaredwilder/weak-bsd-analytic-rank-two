import E13Base

namespace R0F43

open WeierstrassCurve

namespace E43R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -1849, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -1849, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := by unfold E; infer_instance

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 43 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E] at he
  linear_combination he

end E43R

namespace E43R
open WeierstrassCurve WeierstrassCurve.Affine

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 43) (h3 : r3 ^ 2 = r1 ^ 2 + 43)
    (hns : E.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
  have h12 : r1 + r2 ≠ 0 := by
    intro h; have : r2 = -r1 := by linarith
    rw [this] at h2; nlinarith
  have h43 : r1 + r3 ≠ 0 := by
    intro h; have : r3 = -r1 := by linarith
    rw [this] at h3; nlinarith
  have h23 : r2 + r3 ≠ 0 := by
    intro h; have : r3 = -r2 := by linarith
    rw [this] at h3; nlinarith
  set xQ := r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3 with hxQ
  set yQ := (r1 + r2) * (r1 + r3) * (r2 + r3) with hyQdef
  have hyQ : yQ ≠ 0 := mul_ne_zero (mul_ne_zero h12 h43) h23
  -- Q on the curve: yQ² = xQ³ − 1849 xQ
  have hcurve : yQ ^ 2 = xQ ^ 3 - 1849 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 43)) * h2 + (xQ * (xQ - 43) + xQ * (r2 ^ 2 - (r1 ^ 2 - 43))) * h3
  have heq : E.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E]; linear_combination hcurve
  have hQ : E.Nonsingular xQ yQ := (E.equation_iff_nonsingular).1 heq
  -- the tangent slope at Q is r1 + r2 + r3
  have hslope : (3 * xQ ^ 2 - 1849) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 43) * h2 + (-2 * xQ + 43 - (r2 ^ 2 - (r1 ^ 2 - 43))) * h3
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

/-- B2 kernel direction: x, x−43, x+43 squares ⇒ P ∈ 2E. -/
theorem halve (x y : ℚ) (h : E.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 43) (hr3 : r3 ^ 2 = x + 43) :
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

end E43R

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

namespace E43R
open WeierstrassCurve WeierstrassCurve.Affine

theorem double_squares (x y : ℚ) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 1849) / (2 * y)) ^ 2 ∧
      x3 - 43 = ((x ^ 2 - 86 * x - 1849) / (2 * y)) ^ 2 ∧
      x3 + 43 = ((x ^ 2 + 86 * x - 1849) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E.slope x x y y = (3 * x ^ 2 - 1849) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    congr 1 <;> ring
  have hX : E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 1849) / (2 * y)) ^ 2 - 2 * x := by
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
  · have := gen (3 * x ^ 2 - 1849) (x ^ 2 + 1849) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 1849) (x ^ 2 - 86 * x - 1849) (-43)
      (by linear_combination (-(8 * x + 172)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 1849) (x ^ 2 + 86 * x - 1849) 43
      (by linear_combination (-(8 * x - 172)) * he)
    linear_combination this

end E43R

namespace E43D
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E43R.E.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-1849) else sq x, if x = 43 then sq 3698 else sq (x - 43))
end E43D

namespace E43D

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

end E43D

namespace E43D
open WeierstrassCurve WeierstrassCurve.Affine

theorem five_not_square (r : ℚ) : r ^ 2 ≠ 43 := by
  intro h
  have : IsSquare (43 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  first
  | (rw [Rat.isSquare_iff]; decide)
  | (rw [Rat.isSquare_iff]; norm_num)
  | (intro hs
     have hirr := (show Nat.Prime 43 by norm_num).irrational_sqrt
     obtain ⟨q, hq⟩ := hs
     apply hirr
     refine ⟨|q|, ?_⟩
     rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
     congr 1
     have : ((43 : ℚ) : ℝ) = ((q * q : ℚ) : ℝ) := by rw [hq]
     push_cast at this ⊢; rw [this]; ring)


theorem δ_self (x y : ℚ) (h : E43R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx43 : x ≠ 43) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx43, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx43))

/-- doubling: δ(2P) = 0 = δP + δP (generic x). -/
theorem δ_double (x y : ℚ) (h : E43R.E.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx43 : x ≠ 43) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx43]
  obtain ⟨x3, y3, h3, hsum, e0, e43, -⟩ := E43R.double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n43 : x3 ≠ 43 := by
    intro h43; rw [e0] at h43; exact five_not_square _ h43
  have n43' : x3 - 43 ≠ 0 := sub_ne_zero.2 n43
  simp only [δfun, if_neg n0, if_neg n43]
  have z0 : (x ^ 2 + 1849) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z43 : (x ^ 2 - 86 * x - 1849) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e43; simp at e43; exact n43' e43
  rw [e43, e0, sq_pow_two _ z0, sq_pow_two _ z43]; rfl

/-- inverse pair: δ(P + (-P)) = δ 0 = 0 = δP + δ(-P) (generic x). -/
theorem δ_neg_pair (x y : ℚ) (h : E43R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx43 : x ≠ 43) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx43, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx43))).symm

end E43D

namespace E43D

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha43 : a ≠ 43) (hb43 : b ≠ 43)
    (hab : a * b = -1849) (ht : (a - 43) * (b - 43) * (-43) = t ^ 2) :
    ((sq (-1849), sq (-43)) : Q2 × Q2) = (sq a, sq (a - 43)) + (sq b, sq (b - 43)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-1849) 1849 ha hb (by norm_num) ?_) ?_
  · show a * b * (-1849) = 1849 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha43) (sub_ne_zero.2 hb43) (by norm_num) ht

end E43D



/- /solve#6 step 19 kbk r1: the (43,0) chord class identity (twin of δ_origin_classes):
(x1-43)(x2-43) = 3698 (n_chord_vieta, n = 43) ⇒ δ(43,0) = (sq 43, sq 3698) = δP1 + δP2. -/
namespace E43D

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha43 : a ≠ 43) (hb43 : b ≠ 43)
    (hab : (a - 43) * (b - 43) = 3698) (hs : a * b * 43 = s ^ 2) :
    ((sq 43, sq 3698) : Q2 × Q2) = (sq a, sq (a - 43)) + (sq b, sq (b - 43)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 43 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 3698 3698 (sub_ne_zero.2 ha43) (sub_ne_zero.2 hb43) (by norm_num)
    (by rw [hab]; norm_num)

end E43D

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


namespace E43D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δfun_some (x y : ℚ) (h : E43R.E.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-1849) else sq x, if x = 43 then sq 3698 else sq (x - 43)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E43R.E.Nonsingular x1 y1) (h2 : E43R.E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a43 : x1 ≠ 43) (b0 : x2 ≠ 0) (b43 : x2 ≠ 43) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E43R.E.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E43R.E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E43R.E.addX x1 x2 (E43R.E.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E43R.E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 43 x1 y1 x2 y2 hx (E43R.eqn h1) (E43R.eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a43, if_neg b0, if_neg b43, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c43 : x3 ≠ 43 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c43]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 43 x1 y1 x2 y2 hx a0 b0 (E43R.eqn h1) (E43R.eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 43 + (y1 - l * x1)) a0 b0 a43 b43 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c43 : x3 = 43
    · rw [if_neg c0, if_pos c43, c43]
      rw [c43] at A B
      have hν : l * 43 + (y1 - l * x1) = 0 := by
        have : (l * 43 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 43) = y2 * (x1 - 43) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 43 x1 y1 x2 y2 hx a43 b43 (E43R.eqn h1) (E43R.eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a43 b43 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c43]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a43) (sub_ne_zero.2 b43) (sub_ne_zero.2 c43) B)

end E43D



/- /solve#6 step 21 (/winner) push: δ_add with the 2-torsion point T0 = (0,0) as a summand
(P generic, y ≠ 0): P + T0 = (-1849/x, ·) and δ(P + T0) = δP + δT0. -/
namespace E43D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_origin (x y : ℚ) (h : E43R.E.Nonsingular x y) (h0 : E43R.E.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a43 : x ≠ 43) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := E43R.eqn h
  have am43 : x ≠ -43 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E43R.E.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E43R.E.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E43R.E.addX x 0 (E43R.E.slope x 0 y 0) = -1849 / x := by
    rw [Affine.addX, hl]; simp [E43R.E]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-1849 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c43 : (-1849 / x : ℚ) ≠ 43 := by
    intro hc; apply am43; field_simp at hc; linarith
  have c43' : (-1849 / x : ℚ) - 43 ≠ 0 := sub_ne_zero.2 c43
  rw [if_neg c0, if_neg c43, if_neg a0, if_neg a43, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 43),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-1849) _ 1849 a0 (by norm_num) c0 ?_) ?_
  · show x * (-1849) * (-1849 / x) = 1849 ^ 2
    field_simp
  · show sq (-1849 / x - 43) = sq (x - 43) + sq (0 - 43)
    rw [show (0 : ℚ) - 43 = -43 by norm_num]
    refine sq_chord (x - 43) (-43) _ (43 * y / x) (sub_ne_zero.2 a43) (by norm_num) c43' ?_
    field_simp
    linear_combination (-43) * he

end E43D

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

/-! rank0fam: the class cut for N = 43 = 3 mod 8. Both a^2 - 2b^2 = N c^2 and a^2 + b^2 = N c^2 have
only the zero rational solution (mod-N infinite descent: 2 and -1 are non-residues mod N). -/

set_option maxRecDepth 400000 in
theorem key2 : ∀ a b : ZMod 43, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide
set_option maxRecDepth 400000 in
theorem keym : ∀ a b : ZMod 43, a ^ 2 = -1 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem nt_int (k : ℤ) (key : ∀ a b : ZMod 43, a ^ 2 = (k : ZMod 43) * b ^ 2 → a = 0 ∧ b = 0) :
    ∀ (m : ℕ) (U V W : ℤ), U.natAbs + V.natAbs + W.natAbs = m → U ^ 2 - k * V ^ 2 = 43 * W ^ 2 →
      U = 0 ∧ V = 0 ∧ W = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U V W hm h
    have hz : ((U : ZMod 43)) ^ 2 = (k : ZMod 43) * ((V : ZMod 43)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 43)) h
      push_cast at this
      rw [show ((43 : ZMod 43)) = 0 from rfl] at this
      simpa [sub_eq_zero] using this
    obtain ⟨hU, hV⟩ := key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = 43 * (U1 ^ 2 - k * V1 ^ 2) := by
      have h' : (43 : ℤ) * W ^ 2 = 43 * (43 * (U1 ^ 2 - k * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have hNW : (43 : ℤ) ∣ W := by
      have : (43 : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := hNW
    have h3 : U1 ^ 2 - k * V1 ^ 2 = 43 * W1 ^ 2 := by
      have h' : (43 : ℤ) * (U1 ^ 2 - k * V1 ^ 2) = 43 * (43 * W1 ^ 2) := by linear_combination -h2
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

theorem nt_rat (k : ℤ) (key : ∀ a b : ZMod 43, a ^ 2 = (k : ZMod 43) * b ^ 2 → a = 0 ∧ b = 0)
    (a b c : ℚ) (h : a ^ 2 - k * b ^ 2 = 43 * c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 := by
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
      43 * ((c.num * (a.den * b.den) : ℤ) : ℚ) ^ 2 := by
    rw [← ha, ← hb, ← hc]; linear_combination (D : ℚ) ^ 2 * h
  have keyZ : (a.num * (b.den * c.den)) ^ 2 - k * (b.num * (a.den * c.den)) ^ 2 =
      43 * (c.num * (a.den * b.den)) ^ 2 := by exact_mod_cast key'
  obtain ⟨h1, h2, h3⟩ := nt_int k key _ _ _ _ rfl keyZ
  refine ⟨?_, ?_, ?_⟩
  · have : a * D = 0 := by rw [ha, h1]; simp
    exact (mul_eq_zero.1 this).resolve_right hD0
  · have : b * D = 0 := by rw [hb, h2]; simp
    exact (mul_eq_zero.1 this).resolve_right hD0
  · have : c * D = 0 := by rw [hc, h3]; simp
    exact (mul_eq_zero.1 this).resolve_right hD0

theorem NT2 (a b c : ℚ) (h : a ^ 2 - 2 * b ^ 2 = 43 * c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 :=
  nt_rat 2 (by exact_mod_cast key2) a b c (by exact_mod_cast h)

theorem NT1 (a b c : ℚ) (h : a ^ 2 + b ^ 2 = 43 * c ^ 2) : a = 0 ∧ b = 0 ∧ c = 0 :=
  nt_rat (-1) (by intro u v huv; exact keym u v (by simpa using huv)) a b c (by push_cast; linear_combination h)

/-- x + N carries the product class: x + N = c1 c2 r3^2 with r3 = y / (c1 c2 r1 r2). -/
theorem third_class (x y r1 r2 c1 c2 : ℚ) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = c1 * r1 ^ 2) (h2 : x - 43 = c2 * r2 ^ 2) :
    x + 43 = c1 * c2 * (y / (c1 * c2 * r1 * r2)) ^ 2 := by
  have hxx : x * (x - 43) = c1 * c2 * r1 ^ 2 * r2 ^ 2 := by rw [h2, h1]; ring
  have hy2 : y ^ 2 = (c1 * c2 * r1 ^ 2 * r2 ^ 2) * (x + 43) := by rw [← hxx]; linear_combination he
  have hD' : c1 * c2 * r1 * r2 ≠ 0 := by simp [hc1, hc2, hr1, hr2]
  rw [div_pow, mul_div_assoc', eq_comm, div_eq_iff (pow_ne_zero 2 hD')]
  linear_combination (c1 * c2) * hy2

theorem kill_1_2 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = 1 * r1 ^ 2) (h2 : x - 43 = 2 * r2 ^ 2) : False := by
  have hc : 1 * r1 ^ 2 - 2 * r2 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (r1) (r2) (1) (by linear_combination 1 * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_1_43 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = 1 * r1 ^ 2) (h2 : x - 43 = 43 * r2 ^ 2) : False := by
  have hc : 1 * r1 ^ 2 - 43 * r2 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (r2) (1) (r1 / 43) (by linear_combination (-1 / 43) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m1_m2 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = (-1) * r1 ^ 2) (h2 : x - 43 = (-2) * r2 ^ 2) : False := by
  have hc : (-1) * r1 ^ 2 - (-2) * r2 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (r1 + 2 * r2) (r1 + r2) (1) (by linear_combination 1 * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m1_m86 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = (-1) * r1 ^ 2) (h2 : x - 43 = (-86) * r2 ^ 2) : False := by
  have hc : (-1) * r1 ^ 2 - (-86) * r2 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (1 + 2 * r2) (1 + r2) (r1 / 43) (by linear_combination (1 / 43) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m43_m1 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = (-43) * r1 ^ 2) (h2 : x - 43 = (-1) * r2 ^ 2) : False := by
  have hc : (-43) * r1 ^ 2 - (-1) * r2 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (r1) (1) (r2 / 43) (by linear_combination (-1 / 43) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m43_m2 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = (-43) * r1 ^ 2) (h2 : x - 43 = (-2) * r2 ^ 2) : False := by
  have hc : (-43) * r1 ^ 2 - (-2) * r2 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (1 + r1) (1 - r1) (2 * r2 / 43) (by linear_combination (-2 / 43) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_1_86 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = 1 * r1 ^ 2) (h2 : x - 43 = 86 * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 1 86 hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / (1 * 86 * r1 * r2)
  have hc : 1 * 86 * r3 ^ 2 - 1 * r1 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (1 + 2 * r3) (1 + r3) (r1 / 43) (by linear_combination (1 / 43) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_43_1 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = 43 * r1 ^ 2) (h2 : x - 43 = 1 * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 43 1 hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / (43 * 1 * r1 * r2)
  have hc : 43 * 1 * r3 ^ 2 - 1 * r2 ^ 2 = 86 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (r3) (1) (r2 / 43) (by linear_combination (1 / 43) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_43_43 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = 43 * r1 ^ 2) (h2 : x - 43 = 43 * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 43 43 hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / (43 * 43 * r1 * r2)
  have hc : 43 * 43 * r3 ^ 2 - 43 * r1 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (r1) (1) (r3) (by linear_combination (-1 / 43) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_43_86 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = 43 * r1 ^ 2) (h2 : x - 43 = 86 * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 43 86 hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / (43 * 86 * r1 * r2)
  have hc : 43 * 86 * r3 ^ 2 - 43 * r1 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (1 + r1) (1 - r1) (2 * r3) (by linear_combination (-2 / 43) * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m1_m1 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = (-1) * r1 ^ 2) (h2 : x - 43 = (-1) * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 (-1) (-1) hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / ((-1) * (-1) * r1 * r2)
  have hc : (-1) * (-1) * r3 ^ 2 - (-1) * r1 ^ 2 = 43 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT1 (r3) (r1) (1) (by linear_combination 1 * hc)
  first | linarith | norm_num at ha hb hcz

theorem kill_m43_m43 (x y r1 r2 : ℚ) (hy : y ≠ 0) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (he : y ^ 2 = x ^ 3 - 1849 * x) (h1 : x = (-43) * r1 ^ 2) (h2 : x - 43 = (-43) * r2 ^ 2) : False := by
  have h3 := third_class x y r1 r2 (-43) (-43) hr1 hr2 (by norm_num) (by norm_num) he h1 h2
  set r3 := y / ((-43) * (-43) * r1 * r2)
  have hc : (-43) * (-43) * r3 ^ 2 - (-43) * r2 ^ 2 = 86 := by linarith
  obtain ⟨ha, hb, hcz⟩ := NT2 (r2 + 2) (r2 + 1) (r3) (by linear_combination (-1 / 43) * hc)
  first | linarith | norm_num at ha hb hcz


/- COWBOY R43 (GAP B2.3 on E43 itself): every affine point with y ≠ 0 has x = g·r² with g ∣ 1849 and
x − 43 = g'·r'² with g' ∣ 3698 (num/den clearing + den_is_square + square_class_of_mul). -/
namespace E43Img

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 1849 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 43 * x.den) * (x.num + 43 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 1849 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 1849 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 43 * x.den) * (x.num + 43 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 43 * x.den) * (x.num + 43 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem first_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 1849 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 1849 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 43 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - 43 * e) * (m + 43 * e))) Z 1849 hm0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 43 * e) * (m + 43 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 1849 * e ^ 2 := by
        have : 1849 * e ^ 2 = m * m - (m - 43 * e) * (m + 43 * e) := by ring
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

theorem second_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 1849 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 3698 ∧ ∃ r : ℚ, r ≠ 0 ∧ x - 43 = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 43 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  have hu0 : m - 43 * e ≠ 0 := by
    intro h0
    have hx43 : x = 43 := by
      rw [hxe]; have : (m : ℚ) = 43 * e := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    apply hy; have : y ^ 2 = 0 := by rw [h, hx43]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul (m - 43 * e) (e * (m * (m + 43 * e))) Z 3698 hu0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 43 * e) e := by
        rw [show m - 43 * e = m + (-43) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 43 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 3698 * e ^ 2 := by
        have : 3698 * e ^ 2 = m * (m + 43 * e) - (m - 43 * e) * (m + 86 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hu0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hx43e : x - 43 = ((m - 43 * e : ℤ) : ℚ) / e := by
    rw [hxe]; push_cast; field_simp
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx43e, h', hea]; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx43e, h', hea]; push_cast; field_simp

end E43Img

namespace E43D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

theorem sq1849 : sq (1849 : ℚ) = sq 1 := by
  rw [show (1849 : ℚ) = 1 * 43 ^ 2 by norm_num, sq_scale 1 43 one_ne_zero (by norm_num)]
theorem sqm1849 : sq (-1849 : ℚ) = sq (-1) := by
  rw [show (-1849 : ℚ) = -1 * 43 ^ 2 by norm_num, sq_scale (-1) 43 (by norm_num) (by norm_num)]
theorem sq3698 : sq (3698 : ℚ) = sq 2 := by
  rw [show (3698 : ℚ) = 2 * 43 ^ 2 by norm_num, sq_scale 2 43 (by norm_num) (by norm_num)]
theorem sqm3698 : sq (-3698 : ℚ) = sq (-2) := by
  rw [show (-3698 : ℚ) = -2 * 43 ^ 2 by norm_num, sq_scale (-2) 43 (by norm_num) (by norm_num)]

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 43, sq 2), (sq (-1), sq (-43)), (sq (-43), sq (-86))].toFinset

theorem S_card : S.card ≤ 4 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

set_option maxHeartbeats 40000000 in
theorem div1849 (g : ℤ) (hg : g ∣ 1849) : g = 1 ∨ g = -1 ∨ g = 43 ∨ g = -43 ∨ g = 1849 ∨ g = -1849 := by
  have hb : g.natAbs ≤ 1849 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -1849 ≤ g := by omega
  have h2 : g ≤ 1849 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 40000000 in
theorem div3698 (g : ℤ) (hg : g ∣ 3698) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 ∨ g = 43 ∨ g = -43 ∨ g = 86 ∨
    g = -86 ∨ g = 1849 ∨ g = -1849 ∨ g = 3698 ∨ g = -3698 := by
  have hb : g.natAbs ≤ 3698 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -3698 ≤ g := by omega
  have h2 : g ≤ 3698 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 16000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 1849 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 43)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx43 : x ≠ 43 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hprod : 0 ≤ x * (x - 43) * (x + 43) := by nlinarith [sq_nonneg y]
  have hA : 0 < x → 0 < x - 43 := by
    intro hx; by_contra hc; push_neg at hc
    have : x - 43 < 0 := lt_of_le_of_ne hc (sub_ne_zero.2 hx43)
    have h1 : x * (x - 43) < 0 := mul_neg_of_pos_of_neg hx this
    have h2 : x * (x - 43) * (x + 43) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  have hB : 0 < x - 43 → 0 < x := by intro h; linarith
  obtain ⟨g1, hg1, r1, hr1, hx1⟩ := E43Img.first_coord x y he hy
  obtain ⟨g2, hg2, r2, hr2, hx2⟩ := E43Img.second_coord x y he hy
  have p1 : 0 < r1 ^ 2 := by positivity
  have p2 : 0 < r2 ^ 2 := by positivity
  have g10 : (g1 : ℚ) ≠ 0 := by
    have : g1 ≠ 0 := by rintro rfl; norm_num at hg1
    exact_mod_cast this
  have g20 : (g2 : ℚ) ≠ 0 := by
    have : g2 ≠ 0 := by rintro rfl; norm_num at hg2
    exact_mod_cast this
  rw [hx2, hx1, sq_scale _ _ g10 hr1, sq_scale _ _ g20 hr2]
  rcases div1849 g1 hg1 with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases div3698 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; simp only [sq1849, sqm1849, sq3698, sqm3698, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_2 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_43 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_86 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq1849, sqm1849, sq3698, sqm3698, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_2 x y (1 * r1) (43 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
  · rcases div3698 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m1 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m2 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq1849, sqm1849, sq3698, sqm3698, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m86 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m1 x y (1 * r1) (43 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m2 x y (1 * r1) (43 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
  · rcases div3698 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; exact (kill_43_1 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq1849, sqm1849, sq3698, sqm3698, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_43_43 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_43_86 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_43_1 x y (1 * r1) (43 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq1849, sqm1849, sq3698, sqm3698, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
  · rcases div3698 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m43_m1 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m43_m2 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m43_m43 x y (1 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq1849, sqm1849, sq3698, sqm3698, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m43_m1 x y (1 * r1) (43 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m43_m2 x y (1 * r1) (43 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
  · rcases div3698 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; simp only [sq1849, sqm1849, sq3698, sqm3698, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_2 x y (43 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_43 x y (43 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_86 x y (43 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq1849, sqm1849, sq3698, sqm3698, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_1_2 x y (43 * r1) (43 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith
  · rcases div3698 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m1 x y (43 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m2 x y (43 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; simp only [sq1849, sqm1849, sq3698, sqm3698, S]; simp
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m86 x y (43 * r1) (1 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m1 x y (43 * r1) (43 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim
    · push_cast at hx1 hx2 ⊢; exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith
    · push_cast at hx1 hx2 ⊢; exact (kill_m1_m2 x y (43 * r1) (43 * r2) hy (mul_ne_zero (by norm_num) hr1) (mul_ne_zero (by norm_num) hr2) he (by rw [hx1]; ring) (by rw [hx2]; ring)).elim

end E43D



/- COWBOY R7: GAP B2 CLOSED - δ is a homomorphism on ALL of E43(ℚ), ker δ = 2E, image ⊆ S (4),
hence |E43/2E43| ≤ 4, rank ≤ 1, rank = 1. -/
namespace E43D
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

theorem sq_five_ne : sq (43 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 43 (by norm_num) h
  exact five_not_square r hr.symm

/-- the product rule on explicit nonzero numerals -/
theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E43R.E.negY x 0 = 0 := by simp [E43R.E, Affine.negY]

/-- addition of two points with y = 0 and different x: the third 2-torsion point (x3 = -x1-x2). -/
theorem add_tors (x1 x2 : ℚ) (h1 : E43R.E.Nonsingular x1 0) (h2 : E43R.E.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-1849) else sq (-x1 - x2),
       if -x1 - x2 = 43 then sq 3698 else sq (-x1 - x2 - 43)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E43R.E.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E43R.E.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E43R.E.addX x1 x2 (E43R.E.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E43R.E]
  rw [hX]

end E43D


/- COWBOY R8: δ is a homomorphism on all of E43(ℚ); ker = 2E; image ⊆ S; GAP B2 CLOSED. -/
namespace E43D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E43R.E.Nonsingular x 0) : x = 0 ∨ x = 43 ∨ x = -43 := by
  have he := E43R.eqn h
  have : x * (x - 43) * (x + 43) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x043 (x y : ℚ) (h : E43R.E.Nonsingular x y) (hx : x = 0 ∨ x = 43) : y = 0 := by
  have he := E43R.eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E43R.E.Nonsingular x1 y1) (h2 : E43R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a43 : x1 ≠ 43) (b0 : x2 ≠ 0) (b43 : x2 ≠ 43) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E43R.eqn h1
    have e2 := E43R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E43R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a43).symm
      · exact δ_double x1 y2 h1 hy0 a0 a43
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E43R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E43R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a43
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a43 b0 b43

theorem δ_add_P_T43 (x y : ℚ) (h : E43R.E.Nonsingular x y) (h43 : E43R.E.Nonsingular 43 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a43 : x ≠ 43) :
    δfun (.some x y h + .some 43 0 h43) = δfun (.some x y h) + δfun (.some 43 0 h43) := by
  have he := E43R.eqn h
  have am43 : x ≠ -43 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d43 : x - 43 ≠ 0 := sub_ne_zero.2 a43
  have p43 : x + 43 ≠ 0 := by intro h'; apply am43; linarith
  have hxy : ¬(x = 43 ∧ y = E43R.E.negY 43 0) := fun h' => a43 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E43R.E.slope x 43 y 0 = (y - 0) / (x - 43) := Affine.slope_of_X_ne a43
  have hX : E43R.E.addX x 43 (E43R.E.slope x 43 y 0) = 43 * (x + 43) / (x - 43) := by
    rw [Affine.addX, hl]; simp [E43R.E]
    rw [div_pow, eq_div_iff d43]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 43) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 43)) * he
  rw [hX]
  have c0 : 43 * (x + 43) / (x - 43) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p43) d43
  have c43' : 43 * (x + 43) / (x - 43) - 43 = 3698 / (x - 43) := by field_simp; ring
  have c43 : 43 * (x + 43) / (x - 43) ≠ 43 := by
    intro hc; have : 3698 / (x - 43) = 0 := by rw [← c43', hc]; ring
    exact (div_ne_zero (by norm_num) d43) this
  rw [if_neg c0, if_neg c43, if_neg a0, if_neg a43, if_neg (by norm_num : (43 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c43']
  refine Prod.ext (sq_chord x 43 _ (43 * y / (x - 43)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 43) 3698 _ 3698 d43 (by norm_num) (div_ne_zero (by norm_num) d43) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-1849 * (x - 43)) * he
    | linear_combination (-1849) * he
  · field_simp

theorem δ_add_T0 (P : E43R.E.Point) (h0 : E43R.E.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x043 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx43 : x = 43
  · subst hx43
    have := y_of_x043 43 y h (Or.inr rfl); subst this
    rw [add_tors 43 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-43) = sq 43 + sq (-1849)
      rw [sqm 43 (-1849) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-43) _ 43 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-86) = sq 3698 + sq (-43)
      rw [sqm 3698 (-43) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-86) _ 43 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm43 : x = -43 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx43 | exact h'
    subst hm43
    rw [add_tors (-43) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq 43 = sq (-43) + sq (-1849)
      rw [sqm (-43) (-1849) (by norm_num) (by norm_num)]
      exact (sq_eq_of 43 _ 43 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 3698 = sq (-86) + sq (-43)
      rw [sqm (-86) (-43) (by norm_num) (by norm_num)]
      exact (sq_eq_of 3698 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx43

theorem δ_add_T43 (P : E43R.E.Point) (h43 : E43R.E.Nonsingular 43 0) :
    δfun (P + .some 43 0 h43) = δfun P + δfun (.some 43 0 h43) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x043 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 43 h h43 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-43) = sq (-1849) + sq 43
      rw [sqm (-1849) 43 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-43) _ 43 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-86) = sq (-43) + sq 3698
      rw [sqm (-43) 3698 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-86) _ 43 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx43 : x = 43
  · subst hx43
    have := y_of_x043 43 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 43).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm43 : x = -43 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx43 | exact h'
    subst hm43
    rw [add_tors (-43) 43 h h43 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-1849) = sq (-43) + sq 43
      rw [sqm (-43) 43 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-1849) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-43) = sq (-86) + sq 3698
      rw [sqm (-86) 3698 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-43) _ 86 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T43 x y h h43 hy hx0 hx43

theorem δ_add_all (P Q : E43R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x043 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b43 : x2 = 43
  · subst b43; have := y_of_x043 43 y2 h2 (Or.inr rfl); subst this; exact δ_add_T43 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x043 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a43 : x1 = 43
  · subst a43; have := y_of_x043 43 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T43, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a43 b0 b43

noncomputable def δh : E43R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E43R.E.Point) 2).range := by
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
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-1849) (by norm_num))
    by_cases hx43 : x = 43
    · rw [if_neg hx0, hx43] at h1; exact absurd h1 sq_five_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx43] at h2
    by_cases hy : y = 0
    · subst hy
      have hm43 : x = -43 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx43 | exact h'
      rw [hm43] at h1; exact absurd h1 (sq_neg_ne (-43) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 43) (sub_ne_zero.2 hx43) h2
    have he := E43R.eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 43 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := E43R.halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E43R.E.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]; norm_num; rw [sqm1849]; simp [S]
  by_cases hx43 : x = 43
  · rw [if_neg hx0, if_pos hx43, hx43, sq3698]; simp [S]
  rw [if_neg hx0, if_neg hx43]
  by_cases hy : y = 0
  · subst hy
    have hm43 : x = -43 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx43 | exact h'
    rw [hm43]; norm_num; simp [S]
  exact image_generic x y (by have := E43R.eqn h; linear_combination this) hy

end E43D

theorem E43_descent_bound4_E :
    Nat.card (E43R.E.Point ⧸ (zsmulAddGroupHom (α := E43R.E.Point) 2).range) ≤ 4 :=
  (card_quot_two_le_of_descent E43D.δh E43D.δh_ker E43D.S E43D.δh_img).trans E43D.S_card

/-- the goal, stated on the literal curve y^2 = x^3 - 1849x. -/
theorem E43_descent_bound4 :
    Nat.card ((⟨0,0,0,-1849,0⟩ : WeierstrassCurve ℚ).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (⟨0,0,0,-1849,0⟩ : WeierstrassCurve ℚ).toAffine.Point) 2).range) ≤ 4 :=
  E43_descent_bound4_E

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

/-- **RANK ZERO for y² = x³ − 1849x**: Mordell-Weil + four rational 2-torsion points + |E/2E| ≤ 4. -/
theorem E43_rank_zero : Module.finrank ℤ (⟨0, 0, 0, -1849, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 := by
  haveI : Module.Finite ℤ (⟨0, 0, 0, -1849, 0⟩ : WeierstrassCurve ℚ).toAffine.Point := mordell_weil_Q _
  obtain ⟨T2, hc, ht⟩ := En_two_torsion (⟨0, 0, 0, -1849, 0⟩ : WeierstrassCurve ℚ) 43 (by norm_num) (by norm_num)
  have h1 := B1.two_pow_finrank_mul_card_le _ T2 ht
  rw [hc] at h1
  have h2 := h1.trans E43_descent_bound4
  by_contra hr
  have : 2 ^ 1 ≤ 2 ^ Module.finrank ℤ (⟨0, 0, 0, -1849, 0⟩ : WeierstrassCurve ℚ).toAffine.Point :=
    Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr hr)
  omega

end R0F43

#print axioms R0F43.E43_rank_zero
