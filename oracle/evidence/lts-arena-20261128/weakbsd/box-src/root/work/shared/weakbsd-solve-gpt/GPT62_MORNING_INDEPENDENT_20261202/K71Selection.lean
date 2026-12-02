import ActualHeegnerSelection
/-! Specialization to the alternate quadratic Heegner field. -/
namespace GPT62Morning
open groupCohomology CrossCloseSah CrossCloseOdd CrossCloseHeegner31
open CrossCloseKummerFp CrossCloseElliptic GPT62NullHeegner CrossCloseKrull
noncomputable section
abbrev K71 := QuadraticAlgebra ℚ (-71) 0
local instance : Fact (∀ r:ℚ,r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
theorem K71_three_nonsquare : ¬ IsSquare (3:K71) := by
  rintro ⟨z,hz⟩
  have hre := congrArg QuadraticAlgebra.re hz
  have him := congrArg QuadraticAlgebra.im hz
  change (3:ℚ)=z.re*z.re+(-71)*z.im*z.im at hre
  change (0:ℚ)=z.re*z.im+z.im*z.re+0*z.im*z.im at him
  have hz0:z.re*z.im=0 := by linarith
  rcases mul_eq_zero.mp hz0 with h|h
  · rw [h] at hre
    nlinarith [sq_nonneg z.im]
  · rw [h] at hre
    apply rational_three_nonsquare
    exact ⟨z.re,by linarith⟩
abbrev L71 := AlgebraicClosure K71
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev G71 := L71 ≃ₐ[K71] L71
abbrev B71 : K71 := 6786025
abbrev T71 := T3 (L:=L71) B71
abbrev C71 := C (G:=G71) (M:=T71)

theorem K71_independent_seed_test_selection
    (c d:C71)
    (hc:H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _))
    (hd:H1π _ d≠0)
    (hcc:LocallyConstantMap _ _ (evalFun c)) (hdd:LocallyConstantMap _ _ (evalFun d))
    (l:T71→ₗ[ZMod 3] ZMod 3) (hl:l≠0) (g:G71) :
    ∃ E:IntermediateField K71 L71,FiniteDimensional K71 E ∧ Normal K71 E ∧
      ∃ n∈actionKernel G71 T71,∀ q∈E.fixingSubgroup,
        n*q∈actionKernel G71 T71 ∧
        l (evalFun c (g*(n*q)))=1 ∧ l (evalFun d (g*(n*q)))=0 :=
  independent_pair_actual_finite B71 (by norm_num) K71_three_nonsquare c d hc hd hcc hdd l hl g 1 0
end
#print axioms K71_three_nonsquare
#print axioms K71_independent_seed_test_selection
end GPT62Morning
