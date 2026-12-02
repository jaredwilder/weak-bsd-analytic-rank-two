import K71AllLiftsKeepSeed
import FrobeniusInverseDetection
/-! True arithmetic Frobenius selected prime values are invariant under
ALL absolute Galois lifts, both the forward and inverse classes.
This is the actual Kummer local-prime selection needed for finite/singular
comparisons, not merely an order-of-Frobenius theorem. -/
namespace GPT6HardDescent
open GPT62Morning GPT62GeneralFrob CrossCloseKrull CrossCloseSah groupCohomology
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

theorem true_K71_all_frobenius_forward_inverse_lifts_detect
    (c d:CH71)
    (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hdd:LocallyConstantMap H71 VQ71 (evalFun d))
    (l:VQ71→ₗ[ZMod 3] ZMod 3)
    (g:GQ71) (hg2:g^2∈H71)
    (hker:(⟨g^2,hg2⟩:H71)∈actionKernel H71 VQ71)
    (hc:l (evalFun c ⟨g^2,hg2⟩)=1)
    (hd:l (evalFun d ⟨g^2,hg2⟩)=0)
    (σ:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d))
    (hσ:∀ x:K71AffineField c d, ((σ x:K71AffineField c d):L71)=g (x:L71))
    (h:GQ71)
    (hres : (∀ x:K71AffineField c d, h (x:L71)=(σ x:L71)) ∨
            (∀ x:K71AffineField c d, h (x:L71)=(σ⁻¹ x:L71))) :
    ∃ hh2:h^2∈H71,
      (⟨h^2,hh2⟩:H71)∈actionKernel H71 VQ71 ∧
      l (evalFun c ⟨h^2,hh2⟩)≠0 ∧
      l (evalFun d ⟨h^2,hh2⟩)=0 := by
  rcases hres with hpos | hneg
  · have hgh : ∀ x:K71AffineField c d, h (x:L71)=g (x:L71) := by
      intro x
      rw [hpos x,hσ x]
    obtain ⟨hh2,hkerh,hch,hdh⟩ :=
      actual_K71_all_Frobenius_lifts_preserve_square_Kummer
        c d hcc hdd g h hg2 hker hgh
    refine ⟨hh2,hkerh,?_,?_⟩
    · rw [hch,hc]
      decide
    · rw [hdh,hd]
  · have hginv : ∀ x:K71AffineField c d,
        ((σ⁻¹ x:K71AffineField c d):L71)=g⁻¹ (x:L71) := by
      intro x
      have he := hσ (σ⁻¹ x)
      have he' : g (((σ⁻¹ x:K71AffineField c d):L71)) = (x:L71) := by
        simpa using he.symm
      apply g.injective
      simpa using he'
    have hgh : ∀ x:K71AffineField c d, h (x:L71)=g⁻¹ (x:L71) := by
      intro x
      rw [hneg x,hginv x]
    have hcne : l (evalFun c ⟨g^2,hg2⟩)≠0 := by rw [hc]; decide
    obtain ⟨hgi,hkeri,hci,hdi⟩ :=
      inverse_square_preserves_detection H71 c d l g hg2 hker hcne hd
    obtain ⟨hh2,hkerh,hch,hdh⟩ :=
      actual_K71_all_Frobenius_lifts_preserve_square_Kummer
        c d hcc hdd g⁻¹ h hgi hkeri hgh
    refine ⟨hh2,hkerh,?_,?_⟩
    · rw [hch]; exact hci
    · rw [hdh]; exact hdi

#print axioms true_K71_all_frobenius_forward_inverse_lifts_detect
end
end GPT6HardDescent
