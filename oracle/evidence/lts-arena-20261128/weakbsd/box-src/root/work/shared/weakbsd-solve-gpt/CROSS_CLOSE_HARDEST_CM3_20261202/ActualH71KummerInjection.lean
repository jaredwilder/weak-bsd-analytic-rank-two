import ActualH71RationalKummer
/-! Genuine unconditional injection of actual E2605 rational
Mordell-Weil classes mod 3 into cohomology H^1(H71,E2605[3]).
No abstract hlocal injection; uses actual quadratic trace descent. -/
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

theorem actualRationalPoint_sub (P Q:RP71) :
    actualRationalPoint (P-Q)=actualRationalPoint P-actualRationalPoint Q := by
  exact congrArg Subtype.val (map_sub
    (rationalFixedHom (K:=L71) EQ71) P Q)

theorem actualH71FixedModThree_injective :
    Function.Injective actualH71FixedModThree := by
  intro x y he
  obtain ⟨P,rfl⟩:=QuotientAddGroup.mk_surjective x
  obtain ⟨Q,rfl⟩:=QuotientAddGroup.mk_surjective y
  change actualH71FixedModThree (QuotientAddGroup.mk P) =
    actualH71FixedModThree (QuotientAddGroup.mk Q) at he
  unfold actualH71FixedModThree at he
  rw [QuotientAddGroup.map_mk,QuotientAddGroup.map_mk,
      QuotientAddGroup.eq_iff_sub_mem] at he
  rw [←map_sub] at he
  obtain ⟨W,hW⟩:=he
  have h3 : 3 • W.val = actualRationalPoint (P-Q) := by
    have hh := congrArg Subtype.val hW
    change 3 • W.val=actualRationalPoint (P-Q) at hh
    exact hh
  obtain ⟨R,hR⟩:=actual_H71_three_division_descends_to_Q
      (P-Q) W.val W.property h3
  exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨R,hR⟩

theorem actualH71Kummer_injective :
    Function.Injective actualH71Kummer :=
  (kummer_injective H71 AQ71 3 actual_H71_fixed_three_division).comp
    actualH71FixedModThree_injective

#print axioms actualRationalPoint_sub
#print axioms actualH71FixedModThree_injective
#print axioms actualH71Kummer_injective
end
end CrossCloseCM3
