import ActualRestriction
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
/-! Specialize the actual scalar and simultaneous global detection
theorems to the genuine Heegner quadratic field Q(sqrt(-31)).
The Frobenius/Chebotarev and local Tate conditions are not assumed. -/
namespace CrossCloseHeegner31
open CrossCloseOdd CrossCloseSah groupCohomology
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp
abbrev K31 := QuadraticAlgebra ℚ (-31) 0
local instance : Fact (∀ r : ℚ, r^2≠(-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
theorem rational_three_nonsquare : ¬ IsSquare (3:ℚ) := by
  rw [Rat.isSquare_iff]
  norm_num

theorem heegner_three_nonsquare : ¬ IsSquare (3:K31) := by
  rintro ⟨z,hz⟩
  have hre := congrArg QuadraticAlgebra.re hz
  have him := congrArg QuadraticAlgebra.im hz
  change (3:ℚ)=z.re*z.re+(-31)*z.im*z.im at hre
  change (0:ℚ)=z.re*z.im+z.im*z.re+0*z.im*z.im at him
  have hz0 : z.re*z.im=0 := by linarith
  rcases mul_eq_zero.mp hz0 with h|h
  · rw [h] at hre
    nlinarith [sq_nonneg z.im]
  · rw [h] at hre
    apply rational_three_nonsquare
    exact ⟨z.re,by linarith⟩

noncomputable section
abbrev L31 := AlgebraicClosure K31
local instance (priority := 2000) : Algebra K31 L31 := AlgebraicClosure.instAlgebra K31
local instance : DecidableEq K31 := Classical.decEq _
local instance : DecidableEq L31 := Classical.decEq _
local instance : IsGalois K31 L31 := IsAlgClosure.isGalois _ _
abbrev G31 := L31 ≃ₐ[K31] L31
abbrev B : K31 := 6786025
abbrev T := T3 (L:=L31) B
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem heegner_residual_scalar : ∃ g : G31, ∀ t : T, g • t= -t :=
  actual_scalar_minus_one B (by norm_num) heegner_three_nonsquare

theorem heegner_residual_card : Nat.card T=9 :=
  base_torsion_card B (by norm_num)

theorem heegner_simultaneous_detection
    (c d : cocycles₁ (Rep.ofDistribMulAction (ZMod 3) G31 T))
    (hc : H1π _ c≠0) (hd : H1π _ d≠0) :
    ∃ n ∈ actionKernel G31 T, (c : G31 → T) n≠0 ∧ (d : G31 → T) n≠0 :=
  true_three_torsion_simultaneous B (by norm_num) heegner_three_nonsquare c d hc hd

#print axioms rational_three_nonsquare
#print axioms heegner_three_nonsquare
#print axioms heegner_residual_scalar
#print axioms heegner_residual_card
#print axioms heegner_simultaneous_detection
end
end CrossCloseHeegner31
