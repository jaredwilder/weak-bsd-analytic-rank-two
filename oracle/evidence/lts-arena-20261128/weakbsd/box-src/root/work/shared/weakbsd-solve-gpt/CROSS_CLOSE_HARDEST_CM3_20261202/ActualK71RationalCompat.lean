import ActualH71FixedPointDescent
/-! Genuine transitivity of actual original rational E2605 points
Q -> K71 -> algebraic closure, after identifying independent E2605
Weierstrass models. No quotient or Galois class abstraction. -/
namespace CrossCloseCM3
open GPT62Morning CrossCloseHardParity CrossCloseElliptic
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actual_E2605_K71_curve_eq :
    EQ71.baseChange K71 = EK71.baseChange K71 := by
  rw [←actual_rational_curve_equals_old]
  exact CrossCloseMorning.E0_base_eq

def rationalPointK71 : RP71 →+ (EK71.baseChange K71).Point :=
  (actual_E2605_K71_curve_eq ▸ CrossCloseMorning.emb71 EQ71)

theorem rationalPointK71_compat (P:RP71) :
    pointEquiv71 (actualRationalPoint P) =
      (rationalFixedHom (K:=L71) EK71 (rationalPointK71 P)).val := by
  cases P with
  | zero =>
      change (0:AQ71)=(0:AQ71)
      rfl
  | some x y h =>
      change pointEquiv71 (Point.baseChange ℚ L71 (Point.some x y h)) =
        Point.baseChange K71 L71
          (rationalPointK71 (Point.some x y h))
      unfold rationalPointK71
      simp only [CrossCloseMorning.emb71,Point.map_some,
        pointEquiv71,pointChange]
      rfl

#print axioms actual_E2605_K71_curve_eq
#print axioms rationalPointK71_compat
end
end CrossCloseCM3
