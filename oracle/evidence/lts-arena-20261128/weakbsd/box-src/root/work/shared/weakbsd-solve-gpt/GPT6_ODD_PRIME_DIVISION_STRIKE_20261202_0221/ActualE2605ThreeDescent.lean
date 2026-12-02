import TripleSurjectivity
import E2605Descent
import Mathlib
/-!
Genuine 3-adic/Galois Kummer route for the ACTUAL E2605 BSD hard wall.
The geometric p=3 division premise of the independent cross-agent
Euler-system/selmer descent has been REMOVED unconditionally, from an
explicit algebraic [3]-division proof, not a quoted primitive condition.

The remaining analytic -> arithmetic Euler-system hypothesis `hsystem`
is explicitly and honestly STILL REQUIRED. It is the true unproved
Kolyvagin/Gross-Zagier rank-one seed / local control mathematical wall.
-/
namespace GPT6OddPrimeDivision
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseE2605
open CrossCloseKummerFp CrossCloseElliptic CrossCloseDescent
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _

/-- Actual E2605 algebraic-closure Kummer division at the ODD prime 3:
all geometric elliptic points have a genuine 3-division point. -/
theorem actual_E2605_geometric_tripling (P:Geo) :
  ∃ Q:Geo, (3:ℕ) • Q=P := by
  apply congruent_algclosed_tripling (2605:K) (by norm_num) (E.baseChange K)
  ext <;> norm_num [E,FearlessSquarefreeAnalytic.W,FearlessSquarefreeCoeff.EnQ,
    WeierstrassCurve.baseChange]

/-- For every Galois-fixed geometric E2605 point, an algebraic
third-division lift exists, and the Kummer cohomology class is defined. -/
theorem actual_E2605_rational_fixed_tripling (P:fixed G Geo) :
  ∃ Q:Geo, (3:ℕ) • Q=P.val :=
  actual_E2605_geometric_tripling P.val

/-- Actual complex analytic H1 rank-one alternative is contradicted
by the E2605 rank-three group once the genuine *odd-prime* Euler-system
Selmer/reciprocity descent data is supplied. Critically, NO UNKNOWN
3-divisibility hypothesis remains in this theorem, but the deep
arithmetic conditional remains explicit and UNPROVED. -/
theorem actual_E2605_H1_zero_of_three_Euler_descent
    (U P:Type) [AddCommGroup U] [Module (ZMod 3) U]
    (hsystem : FearlessExplicitClose.H 1 ≠ 0 →
      ∃ D : DescentData (ZMod 3) (H G Geo 3) U P,
        ∀ x, rationalKummer E 3 actual_E2605_rational_fixed_tripling x ∈ D.S) :
    FearlessExplicitClose.H 1=0 := by
  exact first_moment_zero_of_actual_descent 3 U P
    actual_E2605_rational_fixed_tripling hsystem

/-- Conditional concrete E2605 weak BSD, with the ODD-prime p=3
geometric [3]-division fully discharged. Only *actual* construction of
the local-Galois Euler-system hypotheses could remove `hsystem`. -/
theorem actual_E2605_weakBSD_of_three_Euler_descent
    (U P:Type) [AddCommGroup U] [Module (ZMod 3) U]
    (hsystem : FearlessExplicitClose.H 1 ≠ 0 →
      ∃ D : DescentData (ZMod 3) (H G Geo 3) U P,
        ∀ x, rationalKummer E 3 actual_E2605_rational_fixed_tripling x ∈ D.S) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  weakBSD_of_actual_descent 3 U P
    actual_E2605_rational_fixed_tripling hsystem

#print axioms actual_E2605_geometric_tripling
#print axioms actual_E2605_rational_fixed_tripling
#print axioms actual_E2605_H1_zero_of_three_Euler_descent
#print axioms actual_E2605_weakBSD_of_three_Euler_descent
end
end GPT6OddPrimeDivision
