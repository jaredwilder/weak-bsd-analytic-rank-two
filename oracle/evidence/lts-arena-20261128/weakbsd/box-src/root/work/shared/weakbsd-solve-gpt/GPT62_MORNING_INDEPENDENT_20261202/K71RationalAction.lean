import K71RationalSubgroup
/-! Transport the actual rational Galois action to the same geometric
point group used by the alternate Heegner field. -/
namespace GPT62Morning
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp CrossCloseOdd
noncomputable section
local instance : Fact (∀ r:ℚ,r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev EQ71 := (curve (6786025:ℚ)).toAffine
abbrev EK71 := (curve B71).toAffine
abbrev AQ71 := (EQ71.baseChange L71).Point
abbrev AK71 := (EK71.baseChange L71).Point
abbrev VQ71 := torsion AQ71 3
theorem curve_eq71 : EQ71.baseChange L71=EK71.baseChange L71 := by
  ext <;> norm_num [EQ71,EK71,B71,curve,WeierstrassCurve.baseChange]
  exact (map_ofNat _ _).symm
def pointChange {A B:Affine L71} (h:A=B) : A.Point ≃+ B.Point := h ▸ AddEquiv.refl A.Point
def pointEquiv71 : AQ71 ≃+ AK71 := pointChange curve_eq71
theorem pointChange_zero {A B:Affine L71} (h:A=B) :
    pointChange h 0=0 := map_zero _
theorem pointChange_some {A B:Affine L71} (h:A=B) (x y:L71) (hn:A.Nonsingular x y) :
    pointChange h (.some x y hn) = .some x y (h ▸ hn) := by
  subst B
  rfl
def torsionEquiv71 : VQ71 ≃+ T71 where
  toFun P := ⟨pointEquiv71 P.val,by
    change 3 • pointEquiv71 P.val=0
    rw [←map_nsmul,show 3 • P.val=0 from P.property,map_zero]⟩
  invFun P := ⟨pointEquiv71.symm P.val,by
    change 3 • pointEquiv71.symm P.val=0
    rw [←map_nsmul,show 3 • P.val=0 from P.property,map_zero]⟩
  left_inv P := Subtype.ext (pointEquiv71.symm_apply_apply _)
  right_inv P := Subtype.ext (pointEquiv71.apply_symm_apply _)
  map_add' P Q := Subtype.ext (map_add pointEquiv71 _ _)

theorem action_point_compat (g:G71) (P:AQ71) :
    pointEquiv71 (restrictQ71 g • P)=g • pointEquiv71 P := by
  cases P with
  | zero => change pointEquiv71 (restrictQ71 g • (0:AQ71)) = g • pointEquiv71 (0:AQ71)
            simp
  | some x y h =>
    simp only [pointEquiv71,galois_smul_eq,Point.map_some,pointChange_some,Point.some.injEq]
    exact ⟨rfl,rfl⟩
theorem action_torsion_compat (g:G71) (P:VQ71) :
    torsionEquiv71 (restrictQ71 g • P)=g • torsionEquiv71 P :=
  Subtype.ext (action_point_compat g P.val)

#print axioms curve_eq71
#print axioms torsionEquiv71
#print axioms action_torsion_compat
end
end GPT62Morning
