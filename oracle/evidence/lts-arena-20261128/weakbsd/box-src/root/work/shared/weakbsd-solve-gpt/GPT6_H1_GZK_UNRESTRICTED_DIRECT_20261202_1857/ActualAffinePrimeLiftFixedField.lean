import ActualKummerFrobeniusCosetRigidity
import K71TrueAffineField
/-! Lift-independence across the ACTUAL E2605 rational affine-Kummer
fixed number field. If two absolute Galois elements give the same
finite arithmetic Frobenius, their Kummer-square evaluations coincide.
This supplies a true field-to-cohomology interface, not a local Tate
reciprocity theorem and not an assumed prime. -/
namespace GPT6HardGZKEigenspace
open GPT62GeneralFrob GPT62Morning CrossCloseKrull CrossCloseSah groupCohomology
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (c d:CH71) (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
  (hdd:LocallyConstantMap H71 VQ71 (evalFun d))
include hcc hdd

private theorem actual_affine_field_normal : Normal ℚ (K71AffineField c d) :=
  (K71AffineField_galois c d hcc hdd).to_normal

/-- The selected normal core is EXACTLY the equivalence relation of
having the same action on the actual finite Galois number field. -/
theorem true_E2605_K71_same_restriction_implies_affine_core
   (g k:GQ71)
   (hrest : ∀ x:K71AffineField c d, (k (x:L71))=(g (x:L71))) :
   k*g⁻¹ ∈ rationalAffineCore H71 c d := by
  let N := rationalAffineCore H71 c d
  letI : N.Normal := rationalAffineCore_normal H71 c d
  haveI : Normal ℚ (K71AffineField c d) :=
    (K71AffineField_galois c d hcc hdd).to_normal
  letI : Normal ℚ (IntermediateField.fixedField N) := by
    change Normal ℚ (K71AffineField c d)
    infer_instance
  have he : (AlgEquiv.restrictNormalHom (K71AffineField c d)) k =
      (AlgEquiv.restrictNormalHom (K71AffineField c d)) g := by
    change (AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) k =
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) g
    ext x
    have hk : (((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) k) x:L71) = k (x:L71) :=
      AlgEquiv.restrictNormalHom_apply (IntermediateField.fixedField N) k x
    have hg : (((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) g) x:L71) = g (x:L71) :=
      AlgEquiv.restrictNormalHom_apply (IntermediateField.fixedField N) g x
    rw [hk,hg]
    exact hrest x
  have hz : (AlgEquiv.restrictNormalHom (K71AffineField c d)) (k*g⁻¹)=1 := by
    rw [map_mul,map_inv,he,mul_inv_cancel]
  rw [←K71AffineField_fixes_exactly c d hcc hdd]
  apply (IntermediateField.mem_fixingSubgroup_iff (K71AffineField c d) _).mpr
  intro x hx
  let t:K71AffineField c d := ⟨x,hx⟩
  have hh := congrArg (fun f : (K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d) => (f t)) hz
  have hc : ((AlgEquiv.restrictNormalHom (K71AffineField c d) (k*g⁻¹)) t:L71)=(t:L71) := by
    simpa using congrArg Subtype.val hh
  have happly : (((AlgEquiv.restrictNormalHom (K71AffineField c d)) (k*g⁻¹)) t:L71) =
      (k*g⁻¹) (t:L71) := by
    change (((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) (k*g⁻¹)) t:L71) =
      (k*g⁻¹) (t:L71)
    exact AlgEquiv.restrictNormalHom_apply (IntermediateField.fixedField N) (k*g⁻¹) t
  rw [happly] at hc
  simpa only [t] using hc

/-- Canonical source-level all-lifts square-evaluation result over the
actual finite Kummer number field: the same restriction forces equal
true E2605 mod3 Kummer cocycles and residual-kernel membership. -/
theorem true_E2605_actual_arithmetic_Frobenius_all_lifts_square_evals
   (g k:GQ71) (hg2:g^2∈H71)
   (hgker:(⟨g^2,hg2⟩:H71) ∈ actionKernel H71 VQ71)
   (hrest : ∀ x:K71AffineField c d, (k (x:L71))=(g (x:L71))) :
   ∃ (hk2:k^2∈H71),
     (⟨k^2,hk2⟩:H71) ∈ actionKernel H71 VQ71 ∧
       evalFun c ⟨k^2,hk2⟩=evalFun c ⟨g^2,hg2⟩ ∧
       evalFun d ⟨k^2,hk2⟩=evalFun d ⟨g^2,hg2⟩ :=
   affine_coset_exact_square_Kummer_evaluations H71 c d g k hg2 hgker
     (true_E2605_K71_same_restriction_implies_affine_core c d hcc hdd g k hrest)

#print axioms true_E2605_K71_same_restriction_implies_affine_core
#print axioms true_E2605_actual_arithmetic_Frobenius_all_lifts_square_evals
end
end GPT6HardGZKEigenspace
