import Mathlib
import EDSPR

/-!
# ZS1: port of Mathlib PR #41197 (bump of #13782): bridge, universal curve, omega polynomials.
All additions live in namespace `PR41197`. The EDS machinery comes from `EDSPR` (namespace
`PR13782`); the box Mathlib's `WeierstrassCurve.ψ` is bridged to `PR13782.normEDS`.
-/

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace PR41197

/-! ## Bridge between the box Mathlib's `normEDS` and `PR13782.normEDS` -/

section Bridge

variable {R : Type*} [CommRing R] (b c d : R)

lemma preNormEDS'_eq (n : ℕ) : PR13782.preNormEDS' b c d n = _root_.preNormEDS' b c d n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · rcases Nat.lt_or_ge m 3 with hm | hm
      · interval_cases m <;> simp
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        rw [PR13782.preNormEDS'_even, _root_.preNormEDS'_even, ih (k + 2) (by omega),
          ih (k + 3) (by omega), ih (k + 5) (by omega), ih (k + 1) (by omega),
          ih (k + 4) (by omega)]
    · rcases Nat.lt_or_ge m 2 with hm | hm
      · interval_cases m <;> simp
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        rw [PR13782.preNormEDS'_odd, _root_.preNormEDS'_odd, ih (k + 4) (by omega),
          ih (k + 2) (by omega), ih (k + 1) (by omega), ih (k + 3) (by omega)]

lemma normEDS_eq : PR13782.normEDS b c d = _root_.normEDS b c d := by
  funext n
  rw [PR13782.normEDS, _root_.normEDS, PR13782.preNormEDS, _root_.preNormEDS, preNormEDS'_eq]

end Bridge

namespace WeierstrassCurve

open _root_.WeierstrassCurve

variable {R : Type*} [CommRing R] (W : _root_.WeierstrassCurve R)

lemma ψ_eq : W.ψ = PR13782.normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) := by
  rw [normEDS_eq]; funext n; rfl

end WeierstrassCurve

/-! ## Point.lean additions -/

lemma some_eq_some_iff {R : Type*} [CommRing R] {W' : _root_.WeierstrassCurve.Affine R}
    {x₁ x₂ y₁ y₂ : R} (h₁ : W'.Nonsingular x₁ y₁) (h₂ : W'.Nonsingular x₂ y₂) :
    _root_.WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
      _root_.WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by rintro (_ | _); trivial, by rintro ⟨rfl, rfl⟩; rfl⟩

/-! ## The universal elliptic curve -/

namespace WeierstrassCurve

open _root_.WeierstrassCurve

variable {R : Type*} [CommRing R]

/-- The five coefficients `a₁`, `a₂`, `a₃`, `a₄` and `a₆`. -/
inductive Coeff : Type | A₁ : Coeff | A₂ : Coeff | A₃ : Coeff | A₄ : Coeff | A₆ : Coeff

/-- Evaluation used to show the universal discriminant is nonzero. -/
def coeffEval : Coeff → ℤ
  | .A₆ => 1
  | _ => 0

namespace Universal

open Coeff

/-- The universal Weierstrass curve over `ℤ[A₁,A₂,A₃,A₄,A₆]`. -/
def curve : _root_.WeierstrassCurve (MvPolynomial Coeff ℤ) :=
  { a₁ := MvPolynomial.X A₁, a₂ := MvPolynomial.X A₂, a₃ := MvPolynomial.X A₃,
    a₄ := MvPolynomial.X A₄, a₆ := MvPolynomial.X A₆ }

lemma Δ_curve_ne_zero : curve.Δ ≠ 0 := fun h ↦ by
  have := congrArg (MvPolynomial.eval coeffEval) h
  simp [curve, Δ, b₂, b₄, b₆, b₈, coeffEval] at this

/-- `ℤ[A₁,A₂,A₃,A₄,A₆][X][Y]`. -/
abbrev Poly : Type := (MvPolynomial Coeff ℤ)[X][Y]
/-- The universal ring for pointed Weierstrass curves. -/
protected abbrev Ring : Type := curve.toAffine.CoordinateRing
/-- The universal field. -/
protected abbrev Field : Type := FractionRing Universal.Ring

instance : CommRing Poly := Polynomial.commRing

lemma Poly.two_ne_zero : (2 : Poly) ≠ 0 :=
  Polynomial.C_ne_zero.mpr <| Polynomial.C_ne_zero.mpr fun h ↦ two_ne_zero' (α := ℤ) <|
    MvPolynomial.C_injective _ _ <| by rwa [← MvPolynomial.C_0] at h

/-- The obvious ring homomorphism from the polynomial ring in 7 variables to the universal field. -/
def polyToField : Poly →+* Universal.Field :=
  (algebraMap Universal.Ring _).comp <| AdjoinRoot.mk _

lemma polyToField_apply (p : Poly) :
    polyToField p = algebraMap Universal.Ring _ (AdjoinRoot.mk _ p) := rfl

lemma algebraMap_field_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Universal.Field = polyToField.comp (algebraMap _ _) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial Coeff ℤ) Universal.Ring Universal.Field]; rfl

lemma algebraMap_ring_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Universal.Ring = (AdjoinRoot.mk _).comp (algebraMap _ _) :=
  rfl

@[simp] lemma polyToField_polynomial : polyToField curve.toAffine.polynomial = 0 := by
  rw [polyToField_apply, AdjoinRoot.mk_self, map_zero]

lemma algebraMap_field_injective :
    Function.Injective (algebraMap (MvPolynomial Coeff ℤ) Universal.Field) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial Coeff ℤ) Universal.Ring Universal.Field]
  exact (IsFractionRing.injective Universal.Ring Universal.Field).comp
    (FaithfulSMul.algebraMap_injective _ _)

/-- The universal pointed Weierstrass curve. -/
abbrev pointedCurve : _root_.WeierstrassCurve Universal.Field := curve.baseChange Universal.Field

instance : pointedCurve.IsElliptic where
  isUnit := by
    rw [show pointedCurve.Δ = _ from map_Δ curve (algebraMap _ Universal.Field)]
    exact ((map_ne_zero_iff _ algebraMap_field_injective).mpr Δ_curve_ne_zero).isUnit

lemma equation_point :
    pointedCurve.toAffine.Equation (polyToField (C X)) (polyToField Y) := by
  change evalEval (polyToField (C X)) (polyToField Y)
    ((curve.map (algebraMap _ Universal.Field)).toAffine.polynomial) = 0
  have h : (evalEvalRingHom (polyToField (C X)) (polyToField Y)).comp
      (mapRingHom <| mapRingHom (algebraMap _ Universal.Field)) = polyToField := by
    ext <;> simp [polyToField, algebraMap_field_eq_comp]
  have : ∀ p, evalEval (polyToField (C X)) (polyToField Y)
      (p.map (mapRingHom (algebraMap _ Universal.Field))) = polyToField p :=
    fun p ↦ congr($h p)
  rw [Affine.map_polynomial, this, polyToField_polynomial]

/-- The distinguished point on the universal pointed Weierstrass curve. -/
def Affine.point : (curve.baseChange Universal.Field).toAffine.Point :=
  .mk equation_point

/-- The distinguished point on the universal curve in Jacobian coordinates. -/
def Jacobian.point : Jacobian.Point (curve.baseChange Universal.Field) :=
  Jacobian.Point.fromAffine Affine.point

@[simp] lemma pointedCurve_a₁ : pointedCurve.a₁ = polyToField (CC curve.a₁) := rfl
@[simp] lemma pointedCurve_a₂ : pointedCurve.a₂ = polyToField (CC curve.a₂) := rfl
@[simp] lemma pointedCurve_a₃ : pointedCurve.a₃ = polyToField (CC curve.a₃) := rfl
@[simp] lemma pointedCurve_a₄ : pointedCurve.a₄ = polyToField (CC curve.a₄) := rfl
@[simp] lemma pointedCurve_a₆ : pointedCurve.a₆ = polyToField (CC curve.a₆) := rfl

abbrev curvePoly : _root_.WeierstrassCurve Poly := curve.baseChange Poly
abbrev curveRing : _root_.WeierstrassCurve Universal.Ring := curve.baseChange Universal.Ring
abbrev curveField : _root_.WeierstrassCurve Universal.Field := curve.baseChange Universal.Field

lemma curveField_eq : curveField = pointedCurve := rfl

end Universal

/-- The cusp curve `Y² = X³`. -/
def cusp (R : Type*) [CommRing R] : _root_.WeierstrassCurve R :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 0 }

lemma cusp_equation_one_one : (cusp ℤ).toAffine.Equation 1 1 := by
  simp [Affine.Equation, Affine.polynomial, cusp, Polynomial.evalEval]

open Universal

/-- Coefficient assignment of a curve. -/
def coeffMap (W : _root_.WeierstrassCurve R) : Coeff → R
  | .A₁ => W.a₁
  | .A₂ => W.a₂
  | .A₃ => W.a₃
  | .A₄ => W.a₄
  | .A₆ => W.a₆

/-- The specialization homomorphism from `ℤ[A₁, ⋯, A₆]`. -/
def specialize (W : _root_.WeierstrassCurve R) : MvPolynomial Coeff ℤ →+* R :=
  (MvPolynomial.aeval (coeffMap W)).toRingHom

lemma map_specialize (W : _root_.WeierstrassCurve R) : Universal.curve.map (specialize W) = W := by
  cases W; simp [specialize, curve, _root_.WeierstrassCurve.map, coeffMap]

namespace Universal

variable (W : _root_.WeierstrassCurve R) (x y : R)

/-- Evaluation `ℤ[A₁, ⋯, A₆, X, Y] → R` at a point. -/
def polyEval : Poly →+* R := eval₂RingHom (eval₂RingHom (specialize W) x) y

lemma polyEval_apply (p : Poly) :
    polyEval W x y p = (p.map <| mapRingHom (specialize W)).evalEval x y :=
  eval₂_eval₂RingHom_apply _ _ _ _

/-- A point on a Weierstrass curve induces a homomorphism from the universal ring. -/
def ringEval {W : _root_.WeierstrassCurve R} {x y : R} (eqn : W.toAffine.Equation x y) :
    Universal.Ring →+* R :=
  AdjoinRoot.lift (eval₂RingHom (specialize W) x) y <| by
    simp_rw [← coe_eval₂RingHom, eval₂RingHom_eval₂RingHom, RingHom.comp_apply, coe_mapRingHom]
    rw [← Affine.map_polynomial]; rw [show curve.toAffine.map (specialize W) = W.toAffine from map_specialize W]; exact eqn

variable {W x y} (eqn : W.toAffine.Equation x y)

lemma ringEval_mk (p : Poly) : ringEval eqn (AdjoinRoot.mk _ p) = polyEval W x y p :=
  AdjoinRoot.lift_mk _ p

lemma ringEval_comp_mk : (ringEval eqn).comp (AdjoinRoot.mk _) = polyEval W x y :=
  RingHom.ext (ringEval_mk eqn)

lemma polyEval_comp_eq_specialize :
    (polyEval W x y).comp (algebraMap _ _) = specialize W := by
  ext <;> simp [polyEval]

lemma ringEval_comp_eq_specialize : (ringEval eqn).comp (algebraMap _ _) = specialize W := by
  rw [algebraMap_ring_eq_comp, ← RingHom.comp_assoc, ringEval_comp_mk, polyEval_comp_eq_specialize]

protected lemma Field.two_ne_zero : (2 : Universal.Field) ≠ 0 := by
  rw [← map_ofNat (algebraMap Universal.Ring _), map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h; replace h := congr(ringEval cusp_equation_one_one $h)
  rw [map_ofNat, map_zero] at h; cases h

lemma curveRing_map_ringEval : curveRing.map (ringEval eqn) = W := by
  rw [curveRing, baseChange, _root_.WeierstrassCurve.map_map, ringEval_comp_eq_specialize, map_specialize]

end Universal

/-! ## Omega -/

local macro "C_simp" : tactic =>
  `(tactic| simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow])

open _root_.WeierstrassCurve.Affine (polynomial polynomialX polynomialY negPolynomial)
open PR13782.EllSequence
open _root_.WeierstrassCurve (ψ₂ ψ φ)

variable {S : Type*} [CommRing S] (W : _root_.WeierstrassCurve R)

/-- The "invariant". -/
def invar : R[X] := 6 * X ^ 2 + C W.b₂ * X + C W.b₄

/-- The complement of ψ(n) in ψ(2n). -/
def ψc : ℤ → R[X][Y] := PR13782.compl₂EDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄)

lemma isEllSequence_ψ : PR13782.EllSequence.IsEllSequence W.ψ := by rw [ψ_eq]; exact PR13782.IsEllSequence.normEDS

lemma C_Ψ₃_eq :
    C W.Ψ₃ = (3 * C X + CC W.a₂) * C W.Ψ₂Sq - polynomialX W ^ 2
      + CC W.a₁ * W.ψ₂ * polynomialX W - CC W.a₁ ^ 2 * polynomial W := by
  simp_rw [Ψ₃, Ψ₂Sq, polynomial, polynomialX, ψ₂, polynomialY, b₂, b₄, b₆, b₈, CC]; C_simp; ring

lemma preΨ₄_add_Ψ₂Sq_sq : W.preΨ₄ + W.Ψ₂Sq ^ 2 = invar W * W.Ψ₃ := by
  rw [preΨ₄, Ψ₂Sq, invar, Ψ₃]
  linear_combination (norm := (C_simp; ring_nf)) congr(C $W.b_relation) * (@X R _) ^ 2

lemma preΨ₄_add_ψ₂_pow_four : C W.preΨ₄ + W.ψ₂ ^ 4 =
    C (invar W * W.Ψ₃) + 8 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq) := by
  simp_rw [show 4 = 2 * 2 by rfl, pow_mul, ψ₂_sq, add_sq,
    ← add_assoc, ← C_pow, ← C_add, preΨ₄_add_Ψ₂Sq_sq]; C_simp; ring

lemma φ_mul_ψ (n : ℤ) : W.φ n * W.ψ n = C X * W.ψ n ^ 3 - invarDenom W.ψ 1 n := by
  rw [φ, invarDenom]; ring

/-- The `ω` family of division polynomials. -/
def ω (n : ℤ) : R[X][Y] :=
  redInvarDenom W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n *
    ((CC W.a₁ * polynomialY W - polynomialX W) * C W.Ψ₃
      + 4 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq))
  - PR13782.compl₂EDSAux W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n + negPolynomial W * W.ψ n ^ 3

lemma ω_spec (n : ℤ) :
    2 * ω W n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 = ψc W n := by
  rw [ψc, compl₂EDS_eq_redInvarNum_sub, PR13782.redInvar_normEDS, preΨ₄_add_ψ₂_pow_four,
    mul_assoc (C _), φ_mul_ψ, ψ_eq, invarDenom_eq_redInvarDenom_mul, ω, ← ψ_eq, invar, b₂, b₄,
    ψ₂, polynomialY, polynomialX, negPolynomial]
  C_simp; ring

lemma two_mul_ω (n : ℤ) :
    2 * ω W n = ψc W n - CC W.a₁ * W.φ n * W.ψ n - CC W.a₃ * W.ψ n ^ 3 := by
  rw [← ω_spec]; abel

lemma ψc_spec (n : ℤ) : W.ψ n * ψc W n = W.ψ (2 * n) := by
  rw [ψ_eq]; exact PR13782.normEDS_mul_compl₂EDS _ _ _ _

@[simp] lemma ω_zero : ω W 0 = 1 := by simp [ω]
@[simp] lemma ω_one : ω W 1 = Y := by
  simp [ω, ψ₂, ← Affine.Y_sub_polynomialY]
@[simp] lemma ψc_neg (n : ℤ) : ψc W (-n) = ψc W n := by simp [ψc]

variable (f : R →+* S)

lemma map_ω (n : ℤ) : ω (W.map f) n = (ω W n).map (mapRingHom f) := by
  simp_rw [ω, ← coe_mapRingHom, map_add, map_sub, map_mul, map_redInvarDenom,
    map_compl₂EDSAux, Affine.map_polynomial, Affine.map_polynomialX,
    Affine.map_polynomialY, Affine.map_negPolynomial, map_ψ₂, map_Ψ₃, map_preΨ₄, map_Ψ₂Sq, map_ψ]
  simp

private lemma universal_ω_neg (n : ℤ) :
    ω curve (-n) = ω curve n + CC curve.a₁ * curve.φ n * curve.ψ n
      + CC curve.a₃ * curve.ψ n ^ 3 := by
  rw [← mul_cancel_left_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero Universal.Poly.two_ne_zero)]
  simp_rw [left_distrib, two_mul_ω, ψc_neg, ψ_neg, φ_neg]; ring

lemma ω_neg (n : ℤ) :
    ω W (-n) = ω W n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 := by
  rw [← map_specialize W, map_ω, universal_ω_neg, map_φ, map_ω, map_ψ]; simp

end WeierstrassCurve

end PR41197
