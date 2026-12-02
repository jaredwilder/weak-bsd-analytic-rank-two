import Mathlib

/-!
# 2-descent bound for E353 : y² = x³ − 353²x :  |E(ℚ)/2E(ℚ)| ≤ 16.
Port of e13d.lean (y² = x³ − 13²x, bound 15) to n = 353 (prime, 353 = 1 mod 8). Mathlib only.
The image cut is 2-adic: the 16 excluded sign-compatible classes (2 | d1) are killed mod 16
(checked first by descent41/cut.py).
-/

open WeierstrassCurve

namespace R2D353
open WeierstrassCurve WeierstrassCurve.Affine

def E353 : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -(353 : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -(353 : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E353.IsElliptic := by unfold E353; infer_instance

theorem E353_eq : E353 =(⟨0, 0, 0, -124609, 0⟩ : WeierstrassCurve ℚ).toAffine := by
  unfold E353; norm_num

theorem eqn {x y : ℚ} (h : E353.Nonsingular x y) : y ^ 2 = x ^ 3 - 353 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E353] at he
  linear_combination he

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 353) (h3 : r3 ^ 2 = r1 ^ 2 + 353)
    (hns : E353.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E353.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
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
  have hcurve : yQ ^ 2 = xQ ^ 3 - 124609 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 353)) * h2 + (xQ * (xQ - 353) + xQ * (r2 ^ 2 - (r1 ^ 2 - 353))) * h3
  have heq : E353.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E353]; linear_combination hcurve
  have hQ : E353.Nonsingular xQ yQ := (E353.equation_iff_nonsingular).1 heq
  have hslope : (3 * xQ ^ 2 - 124609) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 353) * h2 + (-2 * xQ + 353 - (r2 ^ 2 - (r1 ^ 2 - 353))) * h3
  have hny : yQ ≠ E353.negY xQ yQ := by
    simp only [E353, Affine.negY]; intro h; apply hyQ; linarith
  refine ⟨Point.some xQ yQ hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hny]
  have hl : E353.slope xQ xQ yQ yQ = r1 + r2 + r3 := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E353, Affine.negY]
    rw [div_eq_iff (by intro h; apply hyQ; linarith)]
    linear_combination hslope
  congr 1
  · rw [Affine.addX, hl]; simp only [E353, hxQ]
    first | linear_combination h2 + h3 | linear_combination -h2 - h3
  · rw [Affine.addY, Affine.negAddY, Affine.addX, hl]; simp only [E353, Affine.negY, hxQ, hyQdef]
    first | linear_combination (-(r1 + r2 + r3)) * h2 + (-(r1 + r2 + r3)) * h3 | linear_combination (r1 + r2 + r3) * h2 + (r1 + r2 + r3) * h3

theorem halve (x y : ℚ) (h : E353.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 353) (hr3 : r3 ^ 2 = x + 353) :
    ∃ Q : E353.Point, Q + Q = Point.some x y h := by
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

theorem chord_vieta (n x1 y1 x2 y2 : ℚ) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2) :
    let l := (y1 - y2) / (x1 - x2)
    let ν := y1 - l * x1
    let x3 := l ^ 2 - x1 - x2
    x1 * x2 * x3 = ν ^ 2 ∧ (x1 - n) * (x2 - n) * (x3 - n) = (l * n + ν) ^ 2 := by
  intro l ν x3
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hy2 : y2 = l * x2 + ν := by simp only [ν, l]; field_simp; ring
  have key : ∀ t : ℚ, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 = (t - x1) * (t - x2) * (t - x3) := by
    intro t
    have e1 : x1 ^ 3 - n ^ 2 * x1 - (l * x1 + ν) ^ 2 = 0 := by
      have : l * x1 + ν = y1 := by simp only [ν]; ring
      rw [this, ← h1]; ring
    have e2 : x2 ^ 3 - n ^ 2 * x2 - (l * x2 + ν) ^ 2 = 0 := by rw [← hy2, ← h2]; ring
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
  have e := QuotientAddGroup.quotientKerEquivRange δ
  rw [Nat.card_congr e.toEquiv]
  have hsub : (δ.range : Set H) ⊆ (S : Set H) := by
    rintro _ ⟨g, rfl⟩; exact himg g
  calc Nat.card δ.range = Nat.card (δ.range : Set H) := rfl
    _ ≤ Nat.card (S : Set H) := Nat.card_mono (S.finite_toSet) hsub
    _ = S.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

theorem double_squares (x y : ℚ) (h : E353.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E353.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 124609) / (2 * y)) ^ 2 ∧
      x3 - 353 = ((x ^ 2 - 706 * x - 124609) / (2 * y)) ^ 2 ∧
      x3 + 353 = ((x ^ 2 + 706 * x - 124609) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E353.negY x y := by
    simp only [E353, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E353.slope x x y y = (3 * x ^ 2 - 124609) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E353, Affine.negY]
    congr 1 <;> ring
  have hX : E353.addX x x (E353.slope x x y y) = ((3 * x ^ 2 - 124609) / (2 * y)) ^ 2 - 2 * x := by
    rw [Affine.addX, hl]; simp [E353]; ring
  rw [hX]
  have h2y : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  have gen : ∀ a b c : ℚ, a ^ 2 - 8 * x * y ^ 2 + 4 * c * y ^ 2 = b ^ 2 →
      (a / (2 * y)) ^ 2 - 2 * x + c = (b / (2 * y)) ^ 2 := by
    intro a b c hab
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 h2y)]
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    linear_combination hab
  refine ⟨?_, ?_, ?_⟩
  · have := gen (3 * x ^ 2 - 124609) (x ^ 2 + 124609) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 124609) (x ^ 2 - 706 * x - 124609) (-353)
      (by linear_combination (-(8 * x + 1412)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 124609) (x ^ 2 + 706 * x - 124609) 353
      (by linear_combination (-(8 * x - 1412)) * he)
    linear_combination this

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E353.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-124609) else sq x, if x = 353 then sq 249218 else sq (x - 353))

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

theorem not_sq41 (r : ℚ) : r ^ 2 ≠ 353 := by
  intro h
  have : IsSquare (353 : ℚ) := ⟨r, by rw [← h]; ring⟩
  rw [Rat.isSquare_iff] at this
  have h1 : (353 : ℚ).num = 353 := rfl
  rw [h1] at this
  obtain ⟨z, hz⟩ := this.1
  have b1 : z ≤ 18 := by nlinarith
  have b2 : -18 ≤ z := by nlinarith
  interval_cases z <;> omega

theorem δ_self (x y : ℚ) (h : E353.Nonsingular x y) (hx0 : x ≠ 0) (hx13 : x ≠ 353) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx13, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx13))

theorem δ_double (x y : ℚ) (h : E353.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx13 : x ≠ 353) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx13]
  obtain ⟨x3, y3, h3, hsum, e0, e13, -⟩ := double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n13 : x3 ≠ 353 := by
    intro h13; rw [e0] at h13; exact not_sq41 _ h13
  have n13' : x3 - 353 ≠ 0 := sub_ne_zero.2 n13
  simp only [δfun, if_neg n0, if_neg n13]
  have z0 : (x ^ 2 + 124609) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z13 : (x ^ 2 - 706 * x - 124609) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e13; simp at e13; exact n13' e13
  rw [e13, e0, sq_pow_two _ z0, sq_pow_two _ z13]; rfl

theorem δ_neg_pair (x y : ℚ) (h : E353.Nonsingular x y) (hx0 : x ≠ 0) (hx13 : x ≠ 353) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx13, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx13))).symm

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha13 : a ≠ 353) (hb13 : b ≠ 353)
    (hab : a * b = -124609) (ht : (a - 353) * (b - 353) * (-353) = t ^ 2) :
    ((sq (-124609), sq (-353)) : Q2 × Q2) = (sq a, sq (a - 353)) + (sq b, sq (b - 353)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-124609) 124609 ha hb (by norm_num) ?_) ?_
  · show a * b * (-124609) = 124609 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha13) (sub_ne_zero.2 hb13) (by norm_num) ht

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha13 : a ≠ 353) (hb13 : b ≠ 353)
    (hab : (a - 353) * (b - 353) = 249218) (hs : a * b * 353 = s ^ 2) :
    ((sq 353, sq 249218) : Q2 × Q2) = (sq a, sq (a - 353)) + (sq b, sq (b - 353)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 353 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 249218 249218 (sub_ne_zero.2 ha13) (sub_ne_zero.2 hb13) (by norm_num)
    (by rw [hab]; norm_num)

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

theorem δfun_some (x y : ℚ) (h : E353.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-124609) else sq x, if x = 353 then sq 249218 else sq (x - 353)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E353.Nonsingular x1 y1) (h2 : E353.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a13 : x1 ≠ 353) (b0 : x2 ≠ 0) (b13 : x2 ≠ 353) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E353.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E353.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E353.addX x1 x2 (E353.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E353]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 353 x1 y1 x2 y2 hx (eqn h1) (eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a13, if_neg b0, if_neg b13, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c13 : x3 ≠ 353 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c13]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 353 x1 y1 x2 y2 hx a0 b0 (eqn h1) (eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 353 + (y1 - l * x1)) a0 b0 a13 b13 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c13 : x3 = 353
    · rw [if_neg c0, if_pos c13, c13]
      rw [c13] at A B
      have hν : l * 353 + (y1 - l * x1) = 0 := by
        have : (l * 353 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 353) = y2 * (x1 - 353) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 353 x1 y1 x2 y2 hx a13 b13 (eqn h1) (eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a13 b13 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c13]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a13) (sub_ne_zero.2 b13) (sub_ne_zero.2 c13) B)

theorem δ_add_origin (x y : ℚ) (h : E353.Nonsingular x y) (h0 : E353.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a13 : x ≠ 353) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := eqn h
  have am13 : x ≠ -353 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E353.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E353.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E353.addX x 0 (E353.slope x 0 y 0) = -124609 / x := by
    rw [Affine.addX, hl]; simp [E353]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-124609 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c13 : (-124609 / x : ℚ) ≠ 353 := by
    intro hc; apply am13; field_simp at hc; linarith
  have c13' : (-124609 / x : ℚ) - 353 ≠ 0 := sub_ne_zero.2 c13
  rw [if_neg c0, if_neg c13, if_neg a0, if_neg a13, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 353),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-124609) _ 124609 a0 (by norm_num) c0 ?_) ?_
  · show x * (-124609) * (-124609 / x) = 124609 ^ 2
    field_simp
  · show sq (-124609 / x - 353) = sq (x - 353) + sq (0 - 353)
    rw [show (0 : ℚ) - 353 = -353 by norm_num]
    refine sq_chord (x - 353) (-353) _ (353 * y / x) (sub_ne_zero.2 a13) (by norm_num) c13' ?_
    field_simp
    linear_combination (-353) * he

/-! ### integer model of x and the square classes -/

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

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 124609 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 353 * x.den) * (x.num + 353 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 124609 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 124609 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 353 * x.den) * (x.num + 353 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 353 * x.den) * (x.num + 353 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem int_model (x y : ℚ) (h : y ^ 2 = x ^ 3 - 124609 * x) (hy : y ≠ 0) :
    ∃ m a Z : ℤ, a ≠ 0 ∧ IsCoprime (a ^ 2) m ∧ x = (m : ℚ) / (a : ℚ) ^ 2 ∧
      Z ^ 2 = a ^ 2 * (m * ((m - 353 * a ^ 2) * (m + 353 * a ^ 2))) := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  obtain ⟨a, ha⟩ := den_is_square x.num (x.den : ℤ) 353 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  refine ⟨x.num, a, Z, ha0, by rw [← ha]; exact hco, ?_, by rw [← ha]; exact hZ⟩
  have hea : ((x.den : ℤ) : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  rw [← hea]; push_cast; exact (Rat.num_div_den x).symm

theorem first_int (m e Z : ℤ) (hm0 : m ≠ 0) (hco : IsCoprime e m)
    (hZ : Z ^ 2 = e * (m * ((m - 353 * e) * (m + 353 * e)))) :
    ∃ g s : ℤ, g ∣ 124609 ∧ (m = g * s ^ 2 ∨ m = -(g * s ^ 2)) :=
  square_class_of_mul m (e * ((m - 353 * e) * (m + 353 * e))) Z 124609 hm0 (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 353 * e) * (m + 353 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 124609 * e ^ 2 := by
        have : 124609 * e ^ 2 = m * m - (m - 353 * e) * (m + 353 * e) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 m) h3
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)

theorem second_int (m e Z : ℤ) (hu0 : m - 353 * e ≠ 0) (hco : IsCoprime e m)
    (hZ : Z ^ 2 = e * (m * ((m - 353 * e) * (m + 353 * e)))) :
    ∃ g s : ℤ, g ∣ 249218 ∧ (m - 353 * e = g * s ^ 2 ∨ m - 353 * e = -(g * s ^ 2)) :=
  square_class_of_mul (m - 353 * e) (e * (m * (m + 353 * e))) Z 249218 hu0 (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 353 * e) e := by
        rw [show m - 353 * e = m + (-353) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 353 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 249218 * e ^ 2 := by
        have : 249218 * e ^ 2 = m * (m + 353 * e) - (m - 353 * e) * (m + 706 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)

def D8 : List ℤ := [1, -1, 2, -2, 353, -353, 706, -706]

theorem D8_neg : ∀ d ∈ D8, -d ∈ D8 := by decide

theorem nat_red (n : ℕ) (hn : n ∣ 249218) : ∃ d t : ℤ, d ∈ D8 ∧ (n : ℤ) = d * t ^ 2 := by
  have hn' : n ∣ 2 * 353 ^ 2 := by norm_num; exact hn
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hn'
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 353)).1 hv
  rcases (Nat.dvd_prime Nat.prime_two).1 hu with rfl | rfl <;> interval_cases k
  · exact ⟨1, 1, by simp [D8], by norm_num⟩
  · exact ⟨353, 1, by simp [D8], by norm_num⟩
  · exact ⟨1, 353, by simp [D8], by norm_num⟩
  · exact ⟨2, 1, by simp [D8], by norm_num⟩
  · exact ⟨706, 1, by simp [D8], by norm_num⟩
  · exact ⟨2, 353, by simp [D8], by norm_num⟩

theorem gred (g : ℤ) (hg : g ∣ 249218) : ∃ d t : ℤ, d ∈ D8 ∧ g = d * t ^ 2 := by
  have hn : g.natAbs ∣ 249218 := by
    have := Int.natAbs_dvd_natAbs.2 hg; simpa using this
  obtain ⟨d, t, hd, hdt⟩ := nat_red _ hn
  rcases Int.natAbs_eq g with h | h
  · exact ⟨d, t, hd, by rw [h, hdt]⟩
  · exact ⟨-d, t, D8_neg d hd, by rw [h, hdt]; ring⟩

theorem mred (u g s : ℤ) (hg : g ∣ 249218) (h : u = g * s ^ 2 ∨ u = -(g * s ^ 2)) :
    ∃ d A : ℤ, d ∈ D8 ∧ u = d * A ^ 2 := by
  obtain ⟨d, t, hd, rfl⟩ := gred g hg
  rcases h with h | h
  · exact ⟨d, t * s, hd, by rw [h]; ring⟩
  · exact ⟨-d, t * s, D8_neg d hd, by rw [h]; ring⟩

/-! ### the 2-adic cut (mod 16) -/

def key16 (d1 d2 : ZMod 16) : Prop :=
  ∀ a ∈ ([0, 1, 4, 9] : List (ZMod 16)), ∀ b ∈ ([0, 1, 4, 9] : List (ZMod 16)),
  ∀ c ∈ ([0, 1, 4, 9] : List (ZMod 16)), ∀ k ∈ ([0, 1, 4, 9] : List (ZMod 16)),
    (a ∈ ([1, 9] : List (ZMod 16)) ∨ c ∈ ([1, 9] : List (ZMod 16))) →
    d1 * a - d2 * b = 353 * c → d1 * d2 * (d1 * a + 353 * c) = k → False

instance (d1 d2 : ZMod 16) : Decidable (key16 d1 d2) := by unfold key16; infer_instance

theorem sq16 : ∀ x : ZMod 16, x ^ 2 ∈ ([0, 1, 4, 9] : List (ZMod 16)) := by decide
theorem odd16 : ∀ t : ZMod 16, (2 * t + 1) ^ 2 ∈ ([1, 9] : List (ZMod 16)) := by decide

theorem two_adic (d1 d2 : ℤ) (hk : key16 (d1 : ZMod 16) (d2 : ZMod 16)) (A B a K : ℤ)
    (hp : Odd a ∨ Odd A) (h2 : d1 * A ^ 2 - d2 * B ^ 2 = 353 * a ^ 2)
    (h3 : d1 * d2 * (d1 * A ^ 2 + 353 * a ^ 2) = K ^ 2) : False := by
  have c2 := congrArg (fun z : ℤ => (z : ZMod 16)) h2
  have c3 := congrArg (fun z : ℤ => (z : ZMod 16)) h3
  push_cast at c2 c3
  refine hk _ (sq16 _) _ (sq16 _) _ (sq16 _) _ (sq16 _) ?_ c2 c3
  rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · right; push_cast; exact odd16 _
  · left; push_cast; exact odd16 _

theorem sign1 (m a Z : ℤ) (ha : a ≠ 0) (hZ : Z ^ 2 = a ^ 2 * (m * ((m - 353 * a ^ 2) * (m + 353 * a ^ 2))))
    (h1 : 0 < m) (h2 : m - 353 * a ^ 2 < 0) : False := by
  have p : 0 < a ^ 2 := by positivity
  have h3 : 0 < m + 353 * a ^ 2 := by linarith
  have : m * ((m - 353 * a ^ 2) * (m + 353 * a ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg h1 (mul_neg_of_neg_of_pos h2 h3)
  have := mul_neg_of_pos_of_neg p this
  rw [← hZ] at this
  nlinarith [sq_nonneg Z]

theorem sign2 (m a : ℤ) (h1 : m < 0) (h2 : 0 < m - 353 * a ^ 2) : False := by
  nlinarith [sq_nonneg a]

/-! ### the image set -/

open Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 1, sq 2), (sq 1, sq 353), (sq 1, sq 706), (sq 353, sq 1), (sq 353, sq 2),
   (sq 353, sq 353), (sq 353, sq 706), (sq (-1), sq (-1)), (sq (-1), sq (-2)), (sq (-1), sq (-353)),
   (sq (-1), sq (-706)), (sq (-353), sq (-1)), (sq (-353), sq (-2)), (sq (-353), sq (-353)),
   (sq (-353), sq (-706))].toFinset

theorem S_card : S.card ≤ 16 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

set_option maxHeartbeats 4000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 124609 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 353)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx34 : x ≠ 353 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  obtain ⟨m, a, Z, ha, hco, hxm, hZ⟩ := int_model x y he hy
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hm0 : m ≠ 0 := by rintro rfl; apply hx0; rw [hxm]; simp
  have hm34 : m - 353 * a ^ 2 ≠ 0 := by
    intro h0; apply hx34; rw [hxm]
    have : (m : ℚ) = 353 * (a : ℚ) ^ 2 := by exact_mod_cast (sub_eq_zero.1 h0)
    rw [this]; field_simp
  obtain ⟨g1, s1, hg1, hs1⟩ := first_int m (a ^ 2) Z hm0 hco hZ
  obtain ⟨g2, s2, hg2, hs2⟩ := second_int m (a ^ 2) Z hm34 hco hZ
  obtain ⟨d1, A, hd1, hm⟩ := mred m g1 s1 (dvd_trans hg1 (by norm_num)) hs1
  obtain ⟨d2, B, hd2, hm2⟩ := mred (m - 353 * a ^ 2) g2 s2 hg2 hs2
  subst hm
  have hA : A ≠ 0 := by rintro rfl; apply hm0; ring
  have hB : B ≠ 0 := by rintro rfl; apply hm34; rw [hm2]; ring
  have hd1z : d1 ≠ 0 := by rintro rfl; apply hm0; ring
  have hd2z : d2 ≠ 0 := by rintro rfl; apply hm34; rw [hm2]; ring
  have pA : 0 < A ^ 2 := by positivity
  have pB : 0 < B ^ 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K ^ 2 = d1 * d2 * (d1 * A ^ 2 + 353 * a ^ 2) := by
    have hZ' : Z ^ 2 = (a * A * B) ^ 2 * (d1 * d2 * (d1 * A ^ 2 + 353 * a ^ 2)) := by
      rw [hZ, hm2]; ring
    have hne : a * A * B ≠ 0 := mul_ne_zero (mul_ne_zero ha hA) hB
    have hdvd : a * A * B ∣ Z := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hZ'⟩
    obtain ⟨K, hK⟩ := hdvd
    refine ⟨K, ?_⟩
    have : (a * A * B) ^ 2 * K ^ 2 = (a * A * B) ^ 2 * (d1 * d2 * (d1 * A ^ 2 + 353 * a ^ 2)) := by
      rw [← hZ', hK]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hne) this
  have hp : Odd a ∨ Odd A := by
    by_contra hc
    push_neg at hc
    rw [Int.not_odd_iff_even, Int.not_odd_iff_even] at hc
    obtain ⟨⟨r, hr⟩, ⟨t, ht⟩⟩ := hc
    have h2a : (2 : ℤ) ∣ a ^ 2 := ⟨2 * r ^ 2, by rw [hr]; ring⟩
    have h2m : (2 : ℤ) ∣ d1 * A ^ 2 := ⟨2 * d1 * t ^ 2, by rw [ht]; ring⟩
    have := hco.isUnit_of_dvd' h2a h2m
    rw [Int.isUnit_iff] at this; omega
  have h2 : d1 * A ^ 2 - d2 * B ^ 2 = 353 * a ^ 2 := by linear_combination hm2
  have h3 : d1 * d2 * (d1 * A ^ 2 + 353 * a ^ 2) = K ^ 2 := hK.symm
  have q2 : (d1 : ℚ) * (A : ℚ) ^ 2 - 353 * (a : ℚ) ^ 2 = (d2 : ℚ) * (B : ℚ) ^ 2 := by
    exact_mod_cast hm2
  have ex1 : x = (d1 : ℚ) * ((A : ℚ) / a) ^ 2 := by
    rw [hxm]; push_cast; field_simp
  have ex2 : x - 353 = (d2 : ℚ) * ((B : ℚ) / a) ^ 2 := by
    rw [hxm]; push_cast; field_simp
    first | linear_combination q2 | linear_combination -q2 | linear_combination (a : ℚ) ^ 2 * q2
  have hAa : (A : ℚ) / a ≠ 0 := div_ne_zero (by exact_mod_cast hA) haq
  have hBa : (B : ℚ) / a ≠ 0 := div_ne_zero (by exact_mod_cast hB) haq
  rw [ex2, ex1, sq_scale _ _ (by exact_mod_cast hd1z) hAa, sq_scale _ _ (by exact_mod_cast hd2z) hBa]
  simp only [D8, List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
  rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (simp [S]; done)
  | (exfalso; exact sign1 _ a Z ha hZ (by linarith) (by rw [hm2]; linarith))
  | (exfalso; exact sign2 _ a (by linarith) (by rw [hm2]; linarith))
  | (exfalso; exact two_adic _ _ (by decide) A B a K hp h2 h3)

/-! ### δ is a homomorphism; kernel; image -/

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

theorem sq_41_ne : sq (353 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 353 (by norm_num) h
  exact not_sq41 r hr.symm

theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E353.negY x 0 = 0 := by simp [E353, Affine.negY]

theorem add_tors (x1 x2 : ℚ) (h1 : E353.Nonsingular x1 0) (h2 : E353.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-124609) else sq (-x1 - x2),
       if -x1 - x2 = 353 then sq 249218 else sq (-x1 - x2 - 353)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E353.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E353.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E353.addX x1 x2 (E353.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E353]
  rw [hX]

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E353.Nonsingular x 0) : x = 0 ∨ x = 353 ∨ x = -353 := by
  have he := eqn h
  have : x * (x - 353) * (x + 353) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x013 (x y : ℚ) (h : E353.Nonsingular x y) (hx : x = 0 ∨ x = 353) : y = 0 := by
  have he := eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E353.Nonsingular x1 y1) (h2 : E353.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a13 : x1 ≠ 353) (b0 : x2 ≠ 0) (b13 : x2 ≠ 353) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := eqn h1
    have e2 := eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E353, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a13).symm
      · exact δ_double x1 y2 h1 hy0 a0 a13
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E353.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E353, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a13
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a13 b0 b13

theorem δ_add_P_T13 (x y : ℚ) (h : E353.Nonsingular x y) (h13 : E353.Nonsingular 353 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a13 : x ≠ 353) :
    δfun (.some x y h + .some 353 0 h13) = δfun (.some x y h) + δfun (.some 353 0 h13) := by
  have he := eqn h
  have am13 : x ≠ -353 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d13 : x - 353 ≠ 0 := sub_ne_zero.2 a13
  have p13 : x + 353 ≠ 0 := by intro h'; apply am13; linarith
  have hxy : ¬(x = 353 ∧ y = E353.negY 353 0) := fun h' => a13 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E353.slope x 353 y 0 = (y - 0) / (x - 353) := Affine.slope_of_X_ne a13
  have hX : E353.addX x 353 (E353.slope x 353 y 0) = 353 * (x + 353) / (x - 353) := by
    rw [Affine.addX, hl]; simp [E353]
    rw [div_pow, eq_div_iff d13]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 353) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 353)) * he
  rw [hX]
  have c0 : 353 * (x + 353) / (x - 353) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p13) d13
  have c13' : 353 * (x + 353) / (x - 353) - 353 = 249218 / (x - 353) := by field_simp; ring
  have c13 : 353 * (x + 353) / (x - 353) ≠ 353 := by
    intro hc; have : 249218 / (x - 353) = 0 := by rw [← c13', hc]; ring
    exact (div_ne_zero (by norm_num) d13) this
  rw [if_neg c0, if_neg c13, if_neg a0, if_neg a13, if_neg (by norm_num : (353 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c13']
  refine Prod.ext (sq_chord x 353 _ (353 * y / (x - 353)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 353) 249218 _ 249218 d13 (by norm_num) (div_ne_zero (by norm_num) d13) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-124609 * (x - 353)) * he
    | linear_combination (-124609) * he
  · field_simp

theorem δ_add_T0 (P : E353.Point) (h0 : E353.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x013 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx13 : x = 353
  · subst hx13
    have := y_of_x013 353 y h (Or.inr rfl); subst this
    rw [add_tors 353 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    refine ⟨?_, ?_⟩
    · show sq (-353) = sq 353 + sq (-124609)
      rw [sqm 353 (-124609) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-353) _ 353 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-706) = sq 249218 + sq (-353)
      rw [sqm 249218 (-353) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-706) _ 353 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -353 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    subst hm13
    rw [add_tors (-353) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    refine ⟨?_, ?_⟩
    · show sq 353 = sq (-353) + sq (-124609)
      rw [sqm (-353) (-124609) (by norm_num) (by norm_num)]
      exact (sq_eq_of 353 _ 353 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 249218 = sq (-706) + sq (-353)
      rw [sqm (-706) (-353) (by norm_num) (by norm_num)]
      exact (sq_eq_of 249218 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx13

theorem δ_add_T13 (P : E353.Point) (h13 : E353.Nonsingular 353 0) :
    δfun (P + .some 353 0 h13) = δfun P + δfun (.some 353 0 h13) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x013 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 353 h h13 (by norm_num), δfun_some, δfun_some]
    norm_num
    refine ⟨?_, ?_⟩
    · show sq (-353) = sq (-124609) + sq 353
      rw [sqm (-124609) 353 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-353) _ 353 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-706) = sq (-353) + sq 249218
      rw [sqm (-353) 249218 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-706) _ 353 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx13 : x = 353
  · subst hx13
    have := y_of_x013 353 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 353).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -353 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    subst hm13
    rw [add_tors (-353) 353 h h13 (by norm_num), δfun_some, δfun_some]
    norm_num
    refine ⟨?_, ?_⟩
    · show sq (-124609) = sq (-353) + sq 353
      rw [sqm (-353) 353 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-124609) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-353) = sq (-706) + sq 249218
      rw [sqm (-706) 249218 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-353) _ 706 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T13 x y h h13 hy hx0 hx13

theorem δ_add_all (P Q : E353.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x013 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b13 : x2 = 353
  · subst b13; have := y_of_x013 353 y2 h2 (Or.inr rfl); subst this; exact δ_add_T13 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x013 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a13 : x1 = 353
  · subst a13; have := y_of_x013 353 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T13, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a13 b0 b13

noncomputable def δh : E353.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E353.Point) 2).range := by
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
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-124609) (by norm_num))
    by_cases hx13 : x = 353
    · rw [if_neg hx0, hx13] at h1; exact absurd h1 sq_41_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx13] at h2
    by_cases hy : y = 0
    · subst hy
      have hm13 : x = -353 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
      rw [hm13] at h1; exact absurd h1 (sq_neg_ne (-353) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 353) (sub_ne_zero.2 hx13) h2
    have he := eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 353 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E353.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]
    rw [show (-124609 : ℚ) = -1 * 353 ^ 2 by norm_num, sq_scale (-1) 353 (by norm_num) (by norm_num)]
    norm_num; simp [S]
  by_cases hx13 : x = 353
  · rw [if_neg hx0, if_pos hx13, hx13]
    rw [show (249218 : ℚ) = 2 * 353 ^ 2 by norm_num, sq_scale 2 353 (by norm_num) (by norm_num)]
    simp [S]
  rw [if_neg hx0, if_neg hx13]
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -353 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    rw [hm13, show (-353 : ℚ) - 353 = -706 by norm_num]
    simp [S]
  exact image_generic x y (by have := eqn h; linear_combination this) hy

theorem descent_bound :
    Nat.card (E353.Point ⧸ (zsmulAddGroupHom (α := E353.Point) 2).range) ≤ 16 :=
  (card_quot_two_le_of_descent δh δh_ker S δh_img).trans S_card

end R2D353

#print axioms R2D353.descent_bound
