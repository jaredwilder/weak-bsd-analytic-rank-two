import NormalizedNeronTateHeegnerHeight
/-! TRUE canonical Néron–Tate pairing on the ACTUAL imaginary
quadratic Heegner field K31=Q(sqrt(-31)), on E2605, over the *real*
number-field points, with the exact standard 1/2 x-height convention.
This is the actual arithmetic field underlying the auxiliary E80755
nonzero L-value in peer GZK program, not a toy finite matrix. -/
namespace FullBSDGZHeight
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
noncomputable section
set_option maxHeartbeats 1500000
abbrev RealK31 := QuadraticAlgebra ℚ (-31) 0
local instance : Fact (∀ r:ℚ, r^2≠(-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : NumberField RealK31 := NumberField.of_module_finite ℚ _
local instance : DecidableEq RealK31 := Classical.decEq _

abbrev E2605K31 := (curve (6786025:RealK31)).toAffine.Point

noncomputable def actualK31HeegnerNeronTateHeight (P:E2605K31) : ℝ :=
  standardNTHeight (6786025:RealK31) (by norm_num) P

noncomputable def actualK31HeegnerNeronTatePairing (P Q:E2605K31) : ℝ :=
  standardNTPairing (6786025:RealK31) (by norm_num) P Q

theorem actual_K31_E2605_NeronTate_height_positive_iff_infinite_order
 (P:E2605K31) :
  0<actualK31HeegnerNeronTateHeight P ↔
    ¬∃ k:ℤ, k≠0 ∧ k • P=0 :=
  standardNTHeight_positive_iff_nontorsion (6786025:RealK31)
    (by norm_num) P

theorem actual_K31_E2605_NeronTate_pairing_is_symmetric
 (P Q:E2605K31) :
  actualK31HeegnerNeronTatePairing P Q=
    actualK31HeegnerNeronTatePairing Q P :=
  standardNTPairing_symmetric (6786025:RealK31) (by norm_num) P Q

theorem actual_K31_E2605_NeronTate_pairing_add_left
 (P Q R:E2605K31) :
  actualK31HeegnerNeronTatePairing (P+Q) R=
     actualK31HeegnerNeronTatePairing P R+
        actualK31HeegnerNeronTatePairing Q R :=
  standardNTPairing_add_left (6786025:RealK31) (by norm_num) P Q R

theorem actual_K31_E2605_NeronTate_pairing_diagonal
 (P:E2605K31) :
  actualK31HeegnerNeronTatePairing P P=actualK31HeegnerNeronTateHeight P :=
  standardNTPairing_diagonal (6786025:RealK31) (by norm_num) P

#print axioms actual_K31_E2605_NeronTate_height_positive_iff_infinite_order
#print axioms actual_K31_E2605_NeronTate_pairing_is_symmetric
#print axioms actual_K31_E2605_NeronTate_pairing_add_left
#print axioms actual_K31_E2605_NeronTate_pairing_diagonal
end
end FullBSDGZHeight
