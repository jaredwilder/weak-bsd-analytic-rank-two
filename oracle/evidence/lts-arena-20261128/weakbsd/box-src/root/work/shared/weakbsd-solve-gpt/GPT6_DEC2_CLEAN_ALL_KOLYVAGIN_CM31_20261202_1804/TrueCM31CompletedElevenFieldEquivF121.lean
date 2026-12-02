import TrueCM31LocalPolynomialExactNorm
import TrueCM31Residue11
import TrueF121PointGroup
import Mathlib
/-!
Direct actual completed residue FIELD (p=11) ↔ independent finite
F121 model where the real E2605 finite point group is kernel-counted
144. The explicit matrix (a,b) ↦ (a+6b,6b) is a ring isomorphism
between the distinct quadratic F11 field constructions.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain GPT6CM31AllInert GPT6CM31TrueResidue11 GPT6CM31TrueF121
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (∀ r:ZMod 11,r^2≠(-8:ZMod 11)+1*r) := ⟨by decide⟩
local instance : Fact (∀ r:ZMod 11,r^2≠(2:ZMod 11)+0*r) := ⟨by decide⟩

abbrev C11 := CM31modp 11

/-- The explicit basis change ω=(1+√(-31))/2 -> 6+6u, u²=2 mod11. -/
def evalC11 : C11 →+* F121 where
  toFun z := ⟨z.re+6*z.im,6*z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> norm_num
  map_one' := by apply QuadraticAlgebra.ext <;>
    norm_num [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    all_goals ring
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    · have hnum : (108:ZMod 11)=(-2:ZMod 11) := by decide
      ring_nf
      rw [hnum]
      ring
    · have hnum : (72:ZMod 11)=(6:ZMod 11) := by decide
      ring_nf
      rw [hnum]

/-- Explicit inverse at the additive coordinate level, uses 2*6=1 in ZMod11. -/
private def evalC11Inverse (z:F121) : C11 := ⟨z.re-z.im,2*z.im⟩

private theorem inverse_right (z:F121) :
  evalC11 (evalC11Inverse z)=z := by
  apply QuadraticAlgebra.ext
  · change (z.re-z.im)+(6:ZMod 11)*(2*z.im)=z.re
    have h:(12:ZMod 11)=1 := by decide
    calc
      z.re-z.im+6*(2*z.im)=z.re-z.im+(12:ZMod 11)*z.im := by ring
      _ = z.re := by rw [h]; ring
  · change (6:ZMod 11)*(2*z.im)=z.im
    have h:(12:ZMod 11)=1 := by decide
    calc
      6*(2*z.im)=(12:ZMod 11)*z.im := by ring
      _=z.im := by rw [h];ring

private theorem inverse_left (z:C11) :
  evalC11Inverse (evalC11 z)=z := by
  apply QuadraticAlgebra.ext
  · change (z.re+6*z.im)-(6*z.im)=z.re
    ring
  · change 2*(6*z.im)=z.im
    have h:(12:ZMod 11)=1 := by decide
    calc
      2*(6*z.im)=(12:ZMod 11)*z.im := by ring
      _=z.im := by rw [h];ring

theorem evalC11_surjective : Function.Surjective evalC11 := by
  intro z
  exact ⟨evalC11Inverse z,inverse_right z⟩

theorem evalC11_injective : Function.Injective evalC11 := by
  intro x y he
  have hh := congrArg evalC11Inverse he
  simpa only [inverse_left] using hh

/-- Actual p11 completed local residue field matches independently
kernel-enumerated F121 with 144 true E2605 points. -/
noncomputable def true_CM31_COMPLETE_local_residue11_EQUIV_F121 :
  IsLocalRing.ResidueField (Rv (true_E2605_Kolyvagin_height_one_prime 11
      (by decide) (by decide))) ≃+* F121 :=
  (true_CM31_Fp2_EQUIV_actual_completed_residue 11
     (by decide) (by decide)).symm.trans
       (RingEquiv.ofBijective evalC11 ⟨evalC11_injective,evalC11_surjective⟩)

theorem true_CM31_COMPLETED_LOCAL_11_FIELD_HAS_CARD121_AND_EGROUP144 :
  Nat.card (IsLocalRing.ResidueField
    (Rv (true_E2605_Kolyvagin_height_one_prime 11 (by decide) (by decide)))) = 121 ∧
  Nat.card AE11.Point = 144 := by
  constructor
  · have hh := true_CM31_ACTUAL_completed_residue_field_card_EXACT_p_squared
      11 (by decide) (by decide)
    norm_num at hh
    exact hh
  · exact true_E2605_reduction_over_F121_group_cardinality

#print axioms evalC11_surjective
#print axioms evalC11_injective
#print axioms true_CM31_COMPLETED_LOCAL_11_FIELD_HAS_CARD121_AND_EGROUP144
end GPT6CM31TrueMaximalOrderBridge
