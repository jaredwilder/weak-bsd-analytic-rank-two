import ActualK71RationalCompat
/-! Genuine arithmetic descent of a 3-division relation from a
H71-Galois-fixed algebraic point all the way to rational points E2605(Q).
Key injection needed to prove ACTUAL canonical rational Kummer classes
independent in H^1 over H71, instead of assuming independence. -/
namespace CrossCloseCM3
open GPT62Morning CrossCloseHardParity CrossCloseElliptic
open CrossCloseKummerFp CrossCloseSah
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

theorem actual_H71_three_division_descends_to_Q
    (P:RP71) (U:AQ71)
    (hfix:∀g:H71,g • U=U)
    (h3:3 • U=actualRationalPoint P) :
    ∃ R:RP71,3 • R=P := by
  obtain ⟨V,hV⟩:=actual_H71_fixed_point_descent U hfix
  have he : 3 • V = rationalPointK71 P := by
    apply (rationalFixed_injective (K:=L71) EK71)
    apply Subtype.ext
    calc
      (rationalFixedHom (K:=L71) EK71 (3 • V)).val =
          3 • (rationalFixedHom (K:=L71) EK71 V).val := by
            rw [map_nsmul]; rfl
      _ = 3 • pointEquiv71 U := by rw [hV]
      _ = pointEquiv71 (3 • U) := (map_nsmul pointEquiv71 3 U).symm
      _ = pointEquiv71 (actualRationalPoint P) := by rw [h3]
      _ = (rationalFixedHom (K:=L71) EK71 (rationalPointK71 P)).val :=
          rationalPointK71_compat P
  have hcurve := actual_E2605_K71_curve_eq
  let V' : (EQ71.baseChange K71).Point :=
    cast (congrArg (fun E : Affine K71 => E.Point) hcurve.symm) V
  have he' : 3 • V' = CrossCloseMorning.emb71 EQ71 P := by
    change 3 • (cast (congrArg (fun E : Affine K71 => E.Point) hcurve.symm) V) =
      CrossCloseMorning.emb71 EQ71 P
    unfold rationalPointK71 at he
    cases hcurve
    exact he
  exact CrossCloseMorning.rational_three_division_descends EQ71 P V' he'

#print axioms actual_H71_three_division_descends_to_Q
end
end CrossCloseCM3
