import AffineCoreSquareCoset
import K71TrueAffineField
/-! Essential hard local-to-global Kummer connector:
ANY lift of an actual finite Galois Frobenius to Gal(Qbar/Q) has
identical square-Kummer cocycle evaluations to the selected lift,
provided it restricts to the SAME automorphism on the actual finite
Kummer field. This genuinely discharges arbitrary-lift ambiguity. -/
namespace GPT6HardDescent
open GPT62Morning GPT62GeneralFrob CrossCloseKrull CrossCloseSah groupCohomology
open NumberField IntermediateField
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actual_K71_all_Frobenius_lifts_preserve_square_Kummer
    (c d:CH71)
    (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hdd:LocallyConstantMap H71 VQ71 (evalFun d))
    (g h:GQ71)
    (hg2:g^2∈H71)
    (hker:(⟨g^2,hg2⟩:H71)∈actionKernel H71 VQ71)
    (hres:∀ x:K71AffineField c d, h (x:L71)=g (x:L71)) :
    ∃ hh2:h^2∈H71,
      (⟨h^2,hh2⟩:H71)∈actionKernel H71 VQ71 ∧
      evalFun c ⟨h^2,hh2⟩=evalFun c ⟨g^2,hg2⟩ ∧
      evalFun d ⟨h^2,hh2⟩=evalFun d ⟨g^2,hg2⟩ := by
  let N := rationalAffineCore H71 c d
  have hn : g⁻¹*h∈N := by
    change g⁻¹*h∈rationalAffineCore H71 c d
    rw [←K71AffineField_fixes_exactly c d hcc hdd]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    change g⁻¹ (h x) = x
    rw [hres ⟨x,hx⟩]
    simp
  have hresult :=
    affine_core_square_coset_invariance H71 c d g (g⁻¹*h) hg2 hker hn
  have he : g*(g⁻¹*h)=h := by group
  simpa only [he] using hresult

#print axioms actual_K71_all_Frobenius_lifts_preserve_square_Kummer
end
end GPT6HardDescent
