import ActualH71DivisionDescends
/-! Genuine rational E2605(Q)/3 -> H^1(H71,E2605[3]) map.
Uses actual 3-divisibility of E2605(Qbar), Galois fixed rational
points, Mathlib H1, and the certified quadratic trace descent. -/
namespace CrossCloseCM3
open GPT62Morning CrossCloseHardParity CrossCloseElliptic
open CrossCloseKummerFp CrossCloseSah groupCohomology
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

theorem actual_H71_geo_three_division (P:AQ71) :
    ∃ Q:AQ71,3 • Q=P := by
  obtain ⟨Q,hQ⟩:=CrossCloseMorning.geo71_divisible (pointEquiv71 P)
  refine ⟨pointEquiv71.symm Q,?_⟩
  apply pointEquiv71.injective
  rw [map_nsmul,pointEquiv71.apply_symm_apply]
  exact hQ

theorem actual_H71_fixed_three_division (P:fixed H71 AQ71) :
    ∃ Q:AQ71,3 • Q=P.val :=
  actual_H71_geo_three_division P.val

def actualRationalFixedH : RP71 →+ fixed H71 AQ71 where
  toFun P:=⟨actualRationalPoint P,fun g =>
    actualRationalPoint_fixed P g.val⟩
  map_zero' := by
    apply Subtype.ext
    change (rationalFixedHom (K:=L71) EQ71 (0:RP71)).val=0
    rw [map_zero]
    rfl
  map_add' P Q := by
    apply Subtype.ext
    change (rationalFixedHom (K:=L71) EQ71 (P+Q)).val =
      (rationalFixedHom (K:=L71) EQ71 P).val +
      (rationalFixedHom (K:=L71) EQ71 Q).val
    rw [map_add]
    rfl

def actualH71FixedModThree :
    CrossCloseMorning.mod3 RP71 →+
      CrossCloseMorning.mod3 (fixed H71 AQ71) :=
  QuotientAddGroup.map _ _ actualRationalFixedH (by
    intro x h
    obtain ⟨y,hy⟩ := h
    refine ⟨actualRationalFixedH y,?_⟩
    rw [←hy]
    exact (map_nsmul actualRationalFixedH 3 y).symm)

def actualH71Kummer :
    CrossCloseMorning.mod3 RP71 →+ H1 (Rep.ofDistribMulAction (ZMod 3) H71 VQ71) :=
  (kummer H71 AQ71 3 actual_H71_fixed_three_division).comp actualH71FixedModThree

#print axioms actual_H71_geo_three_division
#print axioms actual_H71_fixed_three_division
#print axioms actualRationalFixedH
#print axioms actualH71FixedModThree
#print axioms actualH71Kummer
end
end CrossCloseCM3
