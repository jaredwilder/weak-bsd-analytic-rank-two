import Mathlib
import EDSPR
import ZS1
import ZS2

/-!
# ZSMUL: port of Mathlib PR #41197 (bump of #13782) `ZSMul.lean`, Jacobian part and the
headline formula `n • P = (φₙ(x,y) : ωₙ(x,y) : ψₙ(x,y))` (Jacobian coordinates) for a
nonsingular point `P = (x, y)` on a Weierstrass curve over a field.
-/

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace PR41197

namespace WeierstrassCurve

open _root_.WeierstrassCurve

variable {R : Type*} [CommRing R] (W : _root_.WeierstrassCurve R)

variable {x y : R}

namespace Universal

variable {m n : ℤ}

namespace Jacobian

attribute [local instance] Classical.propDecidable

open _root_.WeierstrassCurve.Jacobian

open Point in
lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Jacobian.point ≠ 0 := by
  rw [Jacobian.point, ← toAffineAddEquiv_symm_apply, ← map_zsmul (toAffineAddEquiv _).symm,
    Ne, map_eq_zero_iff _ (toAffineAddEquiv _).symm.injective]
  exact Affine.zsmul_point_ne_zero h0

lemma zsmul_point_ne (h : m ≠ n) : m • Jacobian.point ≠ n • Jacobian.point := by
  rw [← sub_ne_zero, sub_eq_add_neg, ← sub_zsmul]
  exact zsmul_point_ne_zero (sub_ne_zero.mpr h)

lemma point_point : Jacobian.point.point = ⟦![polyToField (C X), polyToField Y, 1]⟧ := rfl

/-- The three families of universal division polynomials as a 3-tuple. -/
abbrev smulPoly (n : ℤ) : Fin 3 → Poly := ![curve.φ n, ω curve n, curve.ψ n]
/-- The three families of division polynomials as elements in the universal ring. -/
abbrev smulRing (n : ℤ) : Fin 3 → Universal.Ring := AdjoinRoot.mk _ ∘ smulPoly n
/-- The three families of division polynomials as elements in the universal field. -/
abbrev smulField (n : ℤ) : Fin 3 → Universal.Field := polyToField ∘ smulPoly n

lemma algebraMap_comp_smulRing (n : ℤ) : algebraMap _ _ ∘ smulRing n = smulField n := by
  ext i; fin_cases i <;> rfl

/-- The Jacobian coordinates of `n • Universal.Jacobian.point` is given by `smulField n`. -/
theorem zsmul_point_eq_smulField : (n • Jacobian.point).point = ⟦smulField n⟧ := by
  rw [← fin3_def (smulField n), smulField, smulPoly]
  simp_rw [Function.comp, fin3_def_ext]
  obtain rfl | hn := eq_or_ne n 0
  · simp_rw [zero_zsmul, φ_zero, ω_zero, ψ_zero, map_zero, map_one]; rfl
  obtain ⟨ns, eq⟩ := Affine.zsmul_point_eq_smulX_smulY hn
  change (n • (Point.toAffineAddEquiv _).symm Affine.point).point = _
  rw [← map_zsmul, eq]
  have := ψᵤ_ne_zero hn
  refine Quotient.sound ⟨.mk0 _ (inv_ne_zero this), ?_⟩
  simp_rw [Units.smul_def, Jacobian.smul_fin3]
  ext i; fin_cases i <;> simp [Affine.smulX, Affine.smulY, this, inv_mul_eq_div]

lemma dblZ_smulPoly : dblZ curvePoly (smulPoly n) = curve.ψ (2 * n) := by
  unfold dblZ smulPoly _root_.WeierstrassCurve.Jacobian.negY curvePoly
    _root_.WeierstrassCurve.baseChange
  simp_rw [fin3_def_ext, _root_.WeierstrassCurve.map]
  rw [← ψc_spec _ n]; congr; convert ω_spec curve n using 1
  simp_rw [show ∀ x, CC x = (algebraMap _ Poly) x from fun _ ↦ rfl]
  norm_num; ring

lemma nonsingular_smulField : Nonsingular curveField (smulField n) := by
  rw [← nonsingularLift_iff]
  simpa only [zsmul_point_eq_smulField] using (n • Jacobian.point).nonsingular

private lemma two_zsmul_point_eq_dblXYZ {P : Point curveField}
    {v : Fin 3 → Universal.Field} (hv : P.point = ⟦v⟧) :
    ((2 : ℤ) • P).point = ⟦dblXYZ curveField v⟧ := by
  rw [two_zsmul, Point.add_point, hv, addMap_eq, add_self]

private lemma add_point_of_ne_eq_addXYZ {P Q : Point curveField}
    {v w : Fin 3 → Universal.Field} (hv : P.point = ⟦v⟧) (hw : Q.point = ⟦w⟧) (hne : P ≠ Q) :
    (P + Q).point = ⟦addXYZ curveField v w⟧ := by
  rw [Point.add_point, hv, hw, addMap_eq, add_of_not_equiv]
  intro h; exact hne (Point.ext_iff.mpr (hv ▸ hw ▸ Quotient.eq.mpr h))

lemma dblXYZ_smulField : dblXYZ curveField (smulField n) = smulField (2 * n) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp only [mul_zero, smulField, smulPoly, comp_fin3]
    simp only [dblXYZ, dblX, dblY, dblZ, dblU_eq, negY, negDblY, curveField, fin3_def_ext]
    ext i; fin_cases i <;> simp [fin3_def_ext] <;> norm_num
  refine (equiv_iff_eq_of_Z_eq ?_ (ψᵤ_ne_zero <| mul_ne_zero two_ne_zero hn)).mp
    (Quotient.exact ?_)
  · simp only [smulField, smulPoly, fin3_def_ext, Function.comp, ← dblZ_smulPoly, ← map_dblZ]; rfl
  · exact (two_zsmul_point_eq_dblXYZ zsmul_point_eq_smulField).symm.trans <|
      (congrArg Point.point (mul_zsmul _ 2 n).symm).trans zsmul_point_eq_smulField

lemma dblXYZ_smulRing : dblXYZ curveRing (smulRing n) = smulRing (2 * n) :=
  (IsFractionRing.injective _ Universal.Field).comp_left <| by
    simp_rw [← map_dblXYZ]; exact dblXYZ_smulField

lemma addZ_smulPoly : addZ (smulPoly m) (smulPoly n) = curve.ψ (n + m) * curve.ψ (n - m) := by
  simp_rw [addZ, smulPoly, _root_.WeierstrassCurve.φ]
  convert (isEllSequence_ψ curve n m 1).symm using 1
  · simp only [fin3_def_ext]; ring
  · rw [ψ_one]; ring

lemma ω_neg_eq_neg_negY : ω curve (-n) = -negY curvePoly (smulPoly n) := by
  unfold smulPoly _root_.WeierstrassCurve.Jacobian.negY curvePoly
    _root_.WeierstrassCurve.baseChange
  simp_rw [ω_neg, fin3_def_ext, _root_.WeierstrassCurve.map,
    show ∀ x, CC x = (algebraMap _ Poly) x from fun _ ↦ rfl]
  norm_num; ring

lemma smulPoly_neg : smulPoly (-n) = (-1 : Poly) • neg curvePoly (smulPoly n) := by
  simp [smulPoly, ω_neg_eq_neg_negY, neg, smul_fin3, (show Odd 3 by decide).neg_pow]

lemma smulRing_neg : smulRing (-n) = (-1 : Universal.Ring) • neg curveRing (smulRing n) := by
  simp_rw [smulRing, smulPoly_neg, Jacobian.comp_smul, ← Jacobian.map_neg, map_neg, map_one]; rfl

lemma smulField_neg :
    smulField (-n) = (-1 : Universal.Field) • neg curveField (smulField n) := by
  simp_rw [smulField, smulPoly_neg, Jacobian.comp_smul, ← Jacobian.map_neg, map_neg, map_one]; rfl

lemma smulPoly_zero : smulPoly 0 = ![1, 1, 0] := by simp [smulPoly]
lemma smulField_zero : smulField 0 = ![1, 1, 0] := by simp [smulField, smulPoly_zero, comp_fin3]

lemma addXYZ_smulField :
    addXYZ curveField (smulField m) (smulField n) =
      polyToField (curve.ψ (n - m)) • smulField (n + m) := by
  obtain rfl | h := eq_or_ne m n
  · rw [sub_self, ψ_zero, map_zero, smul_fin3,
      addXYZ_self nonsingular_smulField.1, zero_pow two_ne_zero, zero_pow (by decide)]
    simp_rw [zero_mul]
  obtain rfl | ne_neg := eq_or_ne n (-m)
  · have jac_one_smul : ∀ (P : Fin 3 → Universal.Field), (1 : Universal.Field) • P = P :=
      fun _ ↦ by simp only [smul_fin3, one_pow, one_mul, fin3_def]
    rw [← jac_one_smul (smulField m), smulField_neg, neg_add_cancel,
      addXYZ_smul, one_mul, neg_one_sq (R := Universal.Field), addXYZ_neg nonsingular_smulField.1,
      jac_one_smul, show (-m - m : ℤ) = -(2 * m) by ring,
      ψ_neg, map_neg, ← dblZ_smulPoly, ← map_dblZ, smulField_zero]
    rfl
  refine (equiv_iff_eq_of_Z_eq ?_ ?_).mp (Quotient.exact ?_)
  · conv_rhs => rw [smulField, comp_fin3, smul_fin3, (fin3_def_ext _ _ _).2.2, mul_comm]
    simp_rw [addXYZ, fin3_def_ext, ← map_mul, ← addZ_smulPoly, ← map_addZ]
  · simp only [smul_fin3, fin3_def_ext]
    apply mul_ne_zero <;> apply ψᵤ_ne_zero <;> omega
  · rw [smul_eq _ (ψᵤ_ne_zero <| sub_ne_zero_of_ne h.symm).isUnit,
      ← zsmul_point_eq_smulField, add_comm, add_zsmul,
      add_point_of_ne_eq_addXYZ zsmul_point_eq_smulField zsmul_point_eq_smulField
        (zsmul_point_ne h)]

lemma addXYZ_smulRing :
    addXYZ curveRing (smulRing m) (smulRing n) =
      AdjoinRoot.mk curve.toAffine.polynomial (curve.ψ (n - m)) • smulRing (n + m) :=
  (IsFractionRing.injective Universal.Ring Universal.Field).comp_left <| by
    simp_rw [← map_addXYZ, Jacobian.comp_smul]; exact addXYZ_smulField

lemma addXYZ_smulField₁ :
    addXYZ curveField (smulField n) (smulField (n + 1)) = smulField (2 * n + 1) := by
  rw [addXYZ_smulField, add_sub_cancel_left, ψ_one, map_one,
    show (1 : Universal.Field) • smulField (n + 1 + n) = smulField (n + 1 + n) by
      simp only [smul_fin3, one_pow, one_mul, fin3_def]]
  congr 1; omega

lemma addXYZ_smulRing₁ :
    addXYZ curveRing (smulRing n) (smulRing (n + 1)) = smulRing (2 * n + 1) := by
  rw [addXYZ_smulRing, add_sub_cancel_left, ψ_one, map_one,
    show (1 : Universal.Ring) • smulRing (n + 1 + n) = smulRing (n + 1 + n) by
      simp only [smul_fin3, one_pow, one_mul, fin3_def]]
  congr 1; omega

end Jacobian

end Universal

variable (x y) in
/-- The evaluation of the division polynomials at a point `(x,y)`, equal to the
Jacobian coordinates of `n • (x,y)`. -/
abbrev smulEval (n : ℤ) : Fin 3 → R := evalEval x y ∘ ![W.φ n, ω W n, W.ψ n]

variable {W} (eqn : W.toAffine.Equation x y)

open Universal Universal.Jacobian _root_.WeierstrassCurve.Jacobian

lemma ringEval_comp_smulRing (n : ℤ) : ringEval eqn ∘ smulRing n = smulEval W x y n := by
  conv_rhs => rw [smulEval, ← map_specialize W, map_φ, map_ω, map_ψ, ← coe_mapRingHom,
    ← Jacobian.comp_fin3, ← Function.comp_assoc, ← smulPoly, ← coe_evalEvalRingHom,
    ← RingHom.coe_comp, ← eval₂RingHom_eval₂RingHom]
  rw [smulRing, ← Function.comp_assoc, ← RingHom.coe_comp, ringEval_comp_mk, polyEval]

lemma ringEval_ψ (n : ℤ) :
    ringEval eqn (AdjoinRoot.mk _ <| curve.ψ n) = evalEval x y (W.ψ n) :=
  congr_fun (ringEval_comp_smulRing eqn n) 2

include eqn in
lemma dblXYZ_smulEval (n : ℤ) : dblXYZ W (smulEval W x y n) = smulEval W x y (2 * n) := by
  simp_rw [← ringEval_comp_smulRing eqn, ← dblXYZ_smulRing, ← map_dblXYZ, curveRing_map_ringEval]

include eqn in
lemma addXYZ_smulEval (m n : ℤ) :
    addXYZ W (smulEval W x y m) (smulEval W x y n) =
      evalEval x y (W.ψ (n - m)) • smulEval W x y (n + m) := by
  simp_rw [← ringEval_comp_smulRing eqn, ← ringEval_ψ eqn]
  rw [← Jacobian.comp_smul, ← addXYZ_smulRing, ← map_addXYZ]
  simp_rw [curveRing_map_ringEval]

include eqn in
lemma addXYZ_smulEval₁ (n : ℤ) :
    addXYZ W (smulEval W x y n) (smulEval W x y (n + 1)) = smulEval W x y (2 * n + 1) := by
  simp_rw [← ringEval_comp_smulRing eqn, ← addXYZ_smulRing₁, ← map_addXYZ,
    curveRing_map_ringEval]

variable {F : Type*} [Field F] (W : _root_.WeierstrassCurve F)

/-- **PR #13782 / #41197 headline (`zsmul_eq_smulEval`)**: the integer multiples of a
nonsingular rational point `(x,y)` on a Weierstrass curve over a field are given in Jacobian
coordinates by the division polynomials: `n • (x,y) = ⟦(φₙ(x,y), ωₙ(x,y), ψₙ(x,y))⟧`. -/
theorem zsmul_eq_smulEval {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℤ) :
    (n • Point.fromAffine (_root_.WeierstrassCurve.Affine.Point.some _ _ h)).point =
      ⟦smulEval W x y n⟧ := by
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih ↦ ?_
    obtain _|_|n := n
    · rw [Nat.cast_zero, zero_smul, smulEval, comp_fin3]; congrm(⟦?_⟧); simp [evalEval]
    · rw [Nat.cast_one, one_smul, smulEval, comp_fin3]; congrm(⟦?_⟧); simp [evalEval]
    obtain ⟨n, rfl|rfl⟩ := n.even_or_odd'
    · rw [show (2 * n + 1 + 1 : ℕ) = 2 * (n + 1) by omega]
      rw [Nat.cast_mul, mul_smul, natCast_zsmul, two_nsmul,
        Point.add_point, ih _ (by omega), addMap_eq, add_self,
        dblXYZ_smulEval h.1]; rfl
    · rw [show 2 * n + 1 + 1 + 1 = (n + 1) + (n + 1 + 1) by omega, Nat.cast_add, add_smul]
      have hne : (↑(n + 1) : ℤ) • Point.fromAffine
            (_root_.WeierstrassCurve.Affine.Point.some _ _ h) ≠
          (↑(n + 1 + 1) : ℤ) • Point.fromAffine
            (_root_.WeierstrassCurve.Affine.Point.some _ _ h) := by
        rw [ne_comm, ← sub_ne_zero, ← sub_smul]
        push_cast
        simp only [add_sub_cancel_left, one_smul]
        exact Point.fromAffine_some_ne_zero h
      have h1 := ih (n + 1) (by omega)
      have h2 := ih (n + 1 + 1) (by omega)
      have hneq : ¬ (smulEval W x y ↑(n + 1) ≈ smulEval W x y ↑(n + 1 + 1)) := by
        intro hequiv
        apply hne
        rw [Point.ext_iff, h1, h2]
        exact Quotient.sound hequiv
      rw [Point.add_point, h1, h2, addMap_eq, add_of_not_equiv hneq]
      have : (↑(n + 1 + 1) : ℤ) = ↑(n + 1) + 1 := by push_cast; omega
      rw [this, addXYZ_smulEval₁ h.1]
      congrm(⟦smulEval W x y ↑(?_)⟧); omega
  | neg ih n =>
    simp_rw [_root_.neg_smul, Point.neg_point, ih n, eq_comm]
    refine Quotient.sound ⟨-1, ?_⟩
    simp_rw [← ringEval_comp_smulRing h.1, smulRing_neg, Jacobian.comp_smul, ← Jacobian.map_neg,
      curveRing_map_ringEval, map_neg, map_one]
    rfl

end WeierstrassCurve

end PR41197

#print axioms PR41197.WeierstrassCurve.zsmul_eq_smulEval
#print axioms PR41197.WeierstrassCurve.Universal.Affine.zsmul_point_eq_smulX_smulY
