import Mathlib
import EDSPR
import ZS1

/-!
# ZS2: port of Mathlib PR #41197 `ZSMul.lean`, universal affine part:
`n • (X, Y) = (φₙ/ψₙ², ωₙ/ψₙ³)` on the universal pointed curve.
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

lemma evalEval_ψ₂ : W.ψ₂.evalEval x y = polyEval W x y curve.ψ₂ := by
  simp_rw [polyEval_apply, ← map_ψ₂, map_specialize]

lemma evalEval_Ψ₃ : (C W.Ψ₃).evalEval x y = polyEval W x y (C curve.Ψ₃) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_Ψ₃, map_specialize]

lemma evalEval_preΨ₄ : (C W.preΨ₄).evalEval x y = polyEval W x y (C curve.preΨ₄) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_preΨ₄, map_specialize]

variable {m n : ℤ}

lemma evalEval_ψ : (W.ψ n).evalEval x y = polyEval W x y (curve.ψ n) := by
  simp_rw [polyEval_apply, ← map_ψ, map_specialize]

lemma evalEval_φ : (W.φ n).evalEval x y = polyEval W x y (curve.φ n) := by
  simp_rw [polyEval_apply, ← map_φ, map_specialize]

lemma evalEval_ω : (ω W n).evalEval x y = polyEval W x y (ω curve n) := by
  simp_rw [polyEval_apply, ← map_ω, map_specialize]

lemma cusp_ψ₂ : (cusp ℤ).ψ₂ = 2 * Y := by simp [cusp, ψ₂, Affine.polynomialY, C_ofNat]
lemma cusp_Ψ₃ : (cusp ℤ).Ψ₃ = 3 * X ^ 4 := by simp [cusp, Ψ₃, b₂, b₄, b₆, b₈]
lemma cusp_preΨ₄ : (cusp ℤ).preΨ₄ = 2 * X ^ 6 := by simp [cusp, preΨ₄, b₂, b₄, b₆, b₈]

lemma polyEval_cusp_ψ : polyEval (cusp ℤ) 1 1 (curve.ψ n) = n := by
  rw [ψ_eq, PR13782.map_normEDS, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄, cusp_ψ₂,
    cusp_Ψ₃, cusp_preΨ₄]
  simp [evalEval, PR13782.normEDS_two_three_two]

lemma polyEval_cusp_φ : polyEval (cusp ℤ) 1 1 (curve.φ n) = 1 := by
  rw [_root_.WeierstrassCurve.φ, map_sub, map_mul, map_mul, map_pow, polyEval_cusp_ψ,
    polyEval_cusp_ψ, polyEval_cusp_ψ]
  simp [polyEval]; ring

lemma polyEval_cusp_ψc : polyEval (cusp ℤ) 1 1 (ψc curve n) = 2 := by
  rw [ψc, PR13782.map_compl₂EDS, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄]
  simp [cusp_ψ₂, cusp_Ψ₃, cusp_preΨ₄, evalEval, PR13782.compl₂EDS_two_three_two]

/-- The `ψ` family of division polynomials as elements in the universal field. -/
abbrev ψᵤ (n : ℤ) : Universal.Field := polyToField (curve.ψ n)

lemma ψᵤ_eq_normEDS :
    ψᵤ = PR13782.normEDS
      (polyToField curve.ψ₂) (polyToField <| C curve.Ψ₃) (polyToField <| C curve.preΨ₄) := by
  ext n; rw [ψᵤ, ψ_eq, PR13782.map_normEDS]

lemma isEllSequence_ψᵤ : PR13782.EllSequence.IsEllSequence ψᵤ := by
  rw [ψᵤ_eq_normEDS]; exact PR13782.IsEllSequence.normEDS
lemma net_ψᵤ (p q r s) : PR13782.EllSequence.net ψᵤ p q r s = 0 := by
  rw [ψᵤ_eq_normEDS]; apply PR13782.net_normEDS

lemma ψᵤ_ne_zero (h0 : n ≠ 0) : ψᵤ n ≠ 0 := fun h ↦ by
  rw [ψᵤ, polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval cusp_equation_one_one $h)
  rw [ringEval_mk, polyEval_cusp_ψ, map_zero] at h
  exact h0 h

lemma polyToField_φ_ne_zero : polyToField (curve.φ n) ≠ 0 := fun h ↦ by
  rw [polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval cusp_equation_one_one $h)
  rw [ringEval_mk, polyEval_cusp_φ, map_zero] at h
  exact one_ne_zero h

lemma polyToField_ψ₂Sq : polyToField (C curve.Ψ₂Sq) = ψᵤ 2 ^ 2 := by
  rw [← map_pow, ψ_two, ψ₂_sq, map_add, map_mul, polyToField_polynomial, mul_zero, add_zero]

namespace Affine

attribute [local instance] Classical.propDecidable

variable (n)
/-- The rational function φₙ/ψₙ². -/
def smulX : Universal.Field := polyToField (curve.φ n) / (ψᵤ n) ^ 2

/-- The rational function ωₙ/ψₙ³. -/
def smulY : Universal.Field := polyToField (ω curve n) / (ψᵤ n) ^ 3
variable {n}

@[simp] lemma smulX_zero : smulX 0 = 0 := by simp [smulX, ψᵤ]
@[simp] lemma smulY_zero : smulY 0 = 0 := by simp [smulY, ψᵤ]
@[simp] lemma smulX_one : smulX 1 = polyToField (C X) := by simp [smulX, ψᵤ]
@[simp] lemma smulY_one : smulY 1 = polyToField Y := by simp [smulY, ψᵤ]

lemma smulX_eq (hn : n ≠ 0) :
    smulX n = smulX 1 - ψᵤ (n + 1) * ψᵤ (n - 1) / (ψᵤ n) ^ 2 := by
  have h := pow_ne_zero 2 (ψᵤ_ne_zero hn)
  rw [smulX, smulX_one, _root_.WeierstrassCurve.φ, map_sub, map_mul, map_mul, map_pow, sub_div,
    mul_div_cancel_right₀ _ h]

lemma smulX_two : smulX 2 = smulX 1 - ψᵤ 3 / (ψᵤ 2) ^ 2 := by
  simp [smulX_eq two_ne_zero, ψᵤ]

lemma smulX_sub_smulX (hm : m ≠ 0) (hn : n ≠ 0) :
    smulX m - smulX n = (ψᵤ (n + m) * ψᵤ (n - m)) / (ψᵤ n * ψᵤ m) ^ 2 := by
  rw [smulX_eq hm, smulX_eq hn,
    show ∀ (c a b : Universal.Field), c - a - (c - b) = b - a from fun c a b ↦ by ring,
    div_sub_div]
  · rw [mul_pow]; congr; convert (isEllSequence_ψᵤ n m 1).symm using 1
    · ring
    · simp [ψᵤ]
  all_goals exact pow_ne_zero _ (ψᵤ_ne_zero <| by assumption)

lemma smulX_sub_sub_smulX_add (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulX (n - m) - smulX (n + m) =
      (ψᵤ (2 * n) * ψᵤ (2 * m)) / (ψᵤ (n + m) * ψᵤ (n - m)) ^ 2 := by
  rw [smulX_sub_smulX sub_ne add_ne]
  simp only [show n + m + (n - m) = 2 * n by ring, show n + m - (n - m) = 2 * m by ring]

lemma smulX_neg : smulX (-n) = smulX n := by
  simp only [smulX, φ_neg, ψᵤ, ψ_neg, map_neg, neg_sq]

lemma smulX_ne_zero (h0 : n ≠ 0) : smulX n ≠ 0 :=
  div_ne_zero polyToField_φ_ne_zero (pow_ne_zero _ <| ψᵤ_ne_zero h0)

lemma smulX_ne_smulX (ne : m ≠ n) (ne_neg : m ≠ -n) : smulX m ≠ smulX n := by
  obtain rfl | hm := eq_or_ne m 0
  · rw [smulX_zero]; exact (smulX_ne_zero ne.symm).symm
  obtain rfl | hn := eq_or_ne n 0
  · rw [smulX_zero]; exact smulX_ne_zero ne
  rw [← sub_ne_zero, smulX_sub_smulX hm hn]
  rw [ne_comm, ← sub_ne_zero] at ne
  rw [Ne, ← add_eq_zero_iff_eq_neg, add_comm] at ne_neg
  refine div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ <| mul_ne_zero ?_ ?_) <;>
    apply ψᵤ_ne_zero <;> assumption

private lemma smulY_sub_negY_aux {F} [Field F] {a₁ a₃ x y z : F} (h0 : z ≠ 0) :
    y / z ^ 3 - (-(y / z ^ 3) - a₁ * (x / z ^ 2) - a₃) =
      z * (2 * y + a₁ * x * z + a₃ * z ^ 3) / z ^ 4 := by
  field_simp; ring

lemma smulY_sub_negY (h0 : n ≠ 0) :
    smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n) = ψᵤ (2 * n) / (ψᵤ n) ^ 4 := by
  simp_rw [_root_.WeierstrassCurve.Affine.negY, pointedCurve_a₁, pointedCurve_a₃, smulX, smulY,
    ψᵤ, ← ψc_spec, ← ω_spec, map_mul, map_add, map_mul, map_pow, map_ofNat]
  exact smulY_sub_negY_aux (ψᵤ_ne_zero h0)

lemma smulY_one_sub_negY :
    smulY 1 - pointedCurve.toAffine.negY (smulX 1) (smulY 1) = ψᵤ 2 := by
  rw [smulY_sub_negY one_ne_zero, mul_one, ψᵤ, ψᵤ, ψ_one, map_one, one_pow, div_one]

lemma smulY_one_ne_negY : smulY 1 ≠ pointedCurve.toAffine.negY (smulX 1) (smulY 1) := by
  rw [← sub_ne_zero, smulY_one_sub_negY]; exact ψᵤ_ne_zero two_ne_zero

/-- The slope of the tangent line at the point (X,Y) on the universal curve. -/
def slopeOne : Universal.Field :=
  pointedCurve.toAffine.slope (smulX 1) (smulX 1) (smulY 1) (smulY 1)

lemma slopeOne_eq_neg_div : slopeOne = -polyToField curve.toAffine.polynomialX / ψᵤ 2 := by
  have hψ₂ : ψᵤ 2 ≠ 0 := ψᵤ_ne_zero two_ne_zero
  rw [slopeOne, _root_.WeierstrassCurve.Affine.slope_of_Y_ne rfl smulY_one_ne_negY,
    smulY_one_sub_negY, _root_.WeierstrassCurve.Affine.polynomialX]
  simp only [smulX_one, smulY_one, pointedCurve_a₁, pointedCurve_a₂, pointedCurve_a₄,
    map_sub, map_mul, map_pow, map_ofNat, map_add]
  rw [eq_comm, ← sub_eq_zero]; field_simp
  ring

private lemma addX_smul_ring_identity {F} [Field F] {X' ψ a₁ a₂ cx : F} :
    X' * (X' + -(ψ * a₁)) - ψ ^ 2 * a₂ - ψ ^ 2 * cx - ψ ^ 2 * cx =
    ψ ^ 2 * cx - (ψ ^ 2 * (cx * 3 + a₂) - X' ^ 2 + X' * ψ * a₁ - a₁ ^ 2 * 0) := by ring

lemma addX_smul_one_smul_one :
    pointedCurve.toAffine.addX (smulX 1) (smulX 1) slopeOne = smulX 2 := by
  have hψ₂ : polyToField (ψ₂ curve) ≠ (0 : Universal.Field) :=
    ψ_two curve ▸ ψᵤ_ne_zero two_ne_zero
  rw [_root_.WeierstrassCurve.Affine.addX, slopeOne_eq_neg_div, smulX_two, smulX_one]
  simp only [pointedCurve_a₁, pointedCurve_a₂, ψᵤ, ψ_two, ψ_three, C_Ψ₃_eq,
    polyToField_ψ₂Sq, map_sub, map_add, map_mul, map_pow, map_ofNat, polyToField_polynomial]
  field_simp [hψ₂]
  ring

private lemma addY_smul_one_smul_one_aux {F} [Field F] {a₁ a₃ dx dy x y ψ₃ t : F}
    (h0 : dy ≠ 0) :
    ((a₁ * dy - dx) * ψ₃ + 0 * t + (-y - (a₁ * x + a₃)) * dy ^ 3) / dy ^ 3 =
      -(-dx / dy * (x - ψ₃ / dy ^ 2 - x) + y) - a₁ * (x - ψ₃ / dy ^ 2) - a₃ := by
  field_simp; ring

open PR13782.EllSequence in
lemma addY_smul_one_smul_one :
    pointedCurve.toAffine.addY (smulX 1) (smulX 1) (smulY 1) slopeOne = smulY 2 := .symm <| by
  rw [smulY, ω, redInvarDenom_two, one_mul, PR13782.compl₂EDSAux_two, sub_zero,
    _root_.WeierstrassCurve.Affine.addY, _root_.WeierstrassCurve.Affine.negAddY,
    addX_smul_one_smul_one, smulX_two, _root_.WeierstrassCurve.Affine.negY,
    _root_.WeierstrassCurve.Affine.negPolynomial,
    slopeOne_eq_neg_div, ← ψ₂, ← ψ_two, smulX_one, smulY_one, ψᵤ, ψᵤ, ψ_three]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, polyToField_polynomial, mul_zero,
    pointedCurve_a₁, pointedCurve_a₃]
  exact addY_smul_one_smul_one_aux (ψᵤ_ne_zero two_ne_zero)

private lemma smulY_neg_aux {F} [Field F] {a₁ a₃ x y z : F} (hz : z ≠ 0) :
    (y + a₁ * x * z + a₃ * z ^ 3) / (-z) ^ 3 = -(y / z ^ 3) - a₁ * (x / z ^ 2) - a₃ := by
  rw [neg_pow]; field_simp; ring

lemma smulY_neg (h0 : n ≠ 0) :
    smulY (-n) = pointedCurve.toAffine.negY (smulX n) (smulY n) := by
  simp only [_root_.WeierstrassCurve.Affine.negY, smulX, smulY, ψ_neg, ω_neg, map_add, map_neg,
    map_mul, map_pow, ψᵤ]
  exact smulY_neg_aux (ψᵤ_ne_zero h0)

private lemma smulX_add_aux {F} [Field F] {m n m₂ n₂ a s : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    n₂ / n ^ 4 * (m₂ / m ^ 4) / (a * s / (n * m) ^ 2) ^ 2 = n₂ * m₂ / (a * s) ^ 2 := by
  field_simp

lemma smulX_add (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    let ψ₂ x y := y - pointedCurve.toAffine.negY x y
    smulX (n + m) = smulX (n - m) -
      ψ₂ (smulX n) (smulY n) * ψ₂ (smulX m) (smulY m) / (smulX m - smulX n) ^ 2 := by
  change smulX (n + m) = smulX (n - m) -
    (smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n)) *
    (smulY m - pointedCurve.toAffine.negY (smulX m) (smulY m)) / (smulX m - smulX n) ^ 2
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  calc _ = ψᵤ (2 * n) / ψᵤ n ^ 4 * (ψᵤ (2 * m) / ψᵤ m ^ 4) /
      (ψᵤ (n + m) * ψᵤ (n - m) / (ψᵤ n * ψᵤ m) ^ 2) ^ 2 := by
        rw [smulY_sub_negY hm, smulY_sub_negY hn, smulX_sub_smulX hm hn]
      _ = ψᵤ (2 * n) * ψᵤ (2 * m) / (ψᵤ (n + m) * ψᵤ (n - m)) ^ 2 :=
        smulX_add_aux (ψᵤ_ne_zero hm) (ψᵤ_ne_zero hn)
          (ψᵤ_ne_zero add_ne) (ψᵤ_ne_zero sub_ne)
      _ = smulX (n - m) - smulX (n + m) :=
        (smulX_sub_sub_smulX_add add_ne sub_ne).symm

private lemma smulY_add_sub_negY_aux {F} [Field F] {m n m₂ n₂ a s am an : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    (m₂ / m ^ 4 * (an * m / (a * n) ^ 2) - n₂ / n ^ 4 * (am * n / (a * m) ^ 2))
      / (a * s / (n * m) ^ 2)
      = (an * m₂ * n - am * n₂ * m) * a / (s * n * m) / a ^ 4 := by
  field_simp

lemma smulY_add_sub_negY (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    let ψ₂ x y := y - pointedCurve.toAffine.negY x y
    ψ₂ (smulX (n + m)) (smulY (n + m)) =
      (ψ₂ (smulX m) (smulY m) * (smulX n - smulX (n + m))
        - ψ₂ (smulX n) (smulY n) * (smulX m - smulX (n + m))) / (smulX m - smulX n) := by
  simp_rw [smulY_sub_negY add_ne, smulY_sub_negY hm, smulY_sub_negY hn,
    smulX_sub_smulX hn add_ne, smulX_sub_smulX hm add_ne, smulX_sub_smulX hm hn,
    add_sub_cancel_left, add_sub_cancel_right]
  rw [smulY_add_sub_negY_aux (ψᵤ_ne_zero hm) (ψᵤ_ne_zero hn) (ψᵤ_ne_zero add_ne)
    (ψᵤ_ne_zero sub_ne)]
  congr; rw [eq_div_iff]
  · have := (PR13782.EllSequence.net_add_sub_iff _ n m).mp (net_ψᵤ _ _ _ _)
    linear_combination (norm := ring_nf) this
  apply_rules [mul_ne_zero, ψᵤ_ne_zero]

open _root_.WeierstrassCurve.Affine.Point

instance : AddGroup ((curve.baseChange Universal.Field).toAffine.Point) := inferInstance

/-- The affine coordinates of `n • Universal.Affine.point` is given by `(smulX n, smulY n)`. -/
theorem zsmul_point_eq_smulX_smulY : n ≠ 0 →
    ∃ h : _root_.WeierstrassCurve.Affine.Nonsingular pointedCurve (smulX n) (smulY n),
      n • Affine.point = .some _ _ h := by
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih h0 ↦ ?_
    obtain _|_|_|n := n
    · exact (h0 rfl).elim
    · simp_rw [zero_add, Nat.cast_one, one_zsmul, smulX_one, smulY_one]
      exact ⟨_root_.WeierstrassCurve.Affine.equation_iff_nonsingular.mp equation_point, rfl⟩
    all_goals obtain ⟨ns, eq⟩ := ih 1 (by omega) one_ne_zero
    · erw [← addX_smul_one_smul_one, ← addY_smul_one_smul_one, zero_add, add_zsmul _ 1 1, eq]
      exact ⟨_root_.WeierstrassCurve.Affine.nonsingular_add ns ns
        fun h ↦ smulY_one_ne_negY h.2, add_self_of_Y_ne smulY_one_ne_negY⟩
    set n2 := n + 1 + 1
    obtain ⟨ns1, eq1⟩ := ih (n + 1) (by omega) (by omega)
    obtain ⟨ns2, eq2⟩ := ih n2 (by omega) (by omega)
    have ne : smulX n2 ≠ smulX 1 := smulX_ne_smulX (by omega) (by omega)
    simp_rw [show (n + 1 : ℕ) = n2 + (-1 : ℤ) by omega, add_zsmul, neg_smul] at eq1
    let _U := pointedCurve.toAffine
    erw [eq2, eq, add_of_X_ne ne, some_eq_some_iff] at eq1
    let L := _U.slope (smulX n2) (smulX 1) (smulY n2) (smulY 1)
    have X_eq : smulX (n2 + 1 : ℕ) = _U.addX (smulX n2) (smulX 1) L := by
      rw [Nat.cast_add, Nat.cast_one, smulX_add one_ne_zero (by omega) (by omega) (by omega),
        _root_.WeierstrassCurve.Affine.addX_eq_addX_negY_sub _ _ ne, sub_eq_add_neg (n2 : ℤ),
        ← eq1.1]; rfl
    have Y_eq : smulY (n2 + 1 : ℕ) = _U.addY (smulX n2) (smulX 1) (smulY n2) L := by
      have X_eq' : smulX ((n2 : ℤ) + 1) = _U.addX (smulX n2) (smulX 1) L := by
        exact_mod_cast X_eq
      have key := smulY_add_sub_negY (n := (n2 : ℤ)) (m := 1) one_ne_zero (by omega)
        (by omega) (by omega)
      have key2 := _U.addY_sub_negY_addY (smulY n2) (smulY 1) ne
      simp only [] at key key2
      rw [X_eq'] at key
      rw [← key] at key2
      simp only [_root_.WeierstrassCurve.Affine.negY] at key2
      rw [show ((n2 + 1 : ℕ) : ℤ) = (n2 : ℤ) + 1 by push_cast; ring]
      apply mul_left_cancel₀ Universal.Field.two_ne_zero
      linear_combination -key2
    rw [X_eq, Y_eq, n2.cast_add, add_zsmul, eq, eq2]
    exact ⟨_root_.WeierstrassCurve.Affine.nonsingular_add ns2 ns (fun h ↦ ne h.1),
      add_of_X_ne ne⟩
  | neg ih n =>
    rw [neg_ne_zero]; intro h0
    obtain ⟨ns, eq⟩ := ih n h0
    simp_rw [smulX_neg, smulY_neg h0, neg_smul, eq, neg_some]
    exact ⟨(_root_.WeierstrassCurve.Affine.nonsingular_neg ..).mpr ns, trivial⟩

lemma nonsingular_smulX_smulY (hn : n ≠ 0) :
    _root_.WeierstrassCurve.Affine.Nonsingular curveField (smulX n) (smulY n) :=
  (zsmul_point_eq_smulX_smulY hn).1

/-- The distinguished point `(X,Y)` on the universal curve is not torsion. -/
lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Affine.point ≠ 0 := by
  obtain ⟨ns, eq⟩ := zsmul_point_eq_smulX_smulY h0
  rw [eq]; exact _root_.WeierstrassCurve.Affine.Point.some_ne_zero ns

end Affine

end Universal

end WeierstrassCurve

end PR41197
