import AbsolutePrime
import ActualUnconditionalBothFrobSigns
/-! Genuine arithmetic Frobenius elements in the absolute rational Galois group
at actual extended primes detect the original E2605 mod-3 rational Kummer classes. -/
namespace BSDAbsolute
open GPT62Morning GPT62GeneralFrob GPT6HardDescent CrossCloseHardParity
open CrossCloseKrull CrossCloseSah groupCohomology NumberField
open scoped NumberField Pointwise Topology
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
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

theorem E2605_absolute_local_Kummer_detection :
  ∃ (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R),
    let c:=trueCanonical P Q hQ
    let d:=trueCanonical R W hW
    ∃ (l:VQ71→ₗ[ZMod 3] ZMod 3),
      ∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (𝓞 L71)) (k:GQ71),
        p.Prime ∧ B<p ∧ I.IsPrime ∧ I.under ℤ=Ideal.span {(p:ℤ)} ∧
        IsArithFrobAt ℤ k I ∧ k ∈ MulAction.stabilizer GQ71 I ∧
        ∃ (hk2:k^2∈H71),
          (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
          l (evalFun c ⟨k^2,hk2⟩) ≠ 0 ∧
          l (evalFun d ⟨k^2,hk2⟩) = 0 := by
  obtain ⟨P,R,Q,W,hQ,hW,l,g,hg2,σ,hσ,hp,hpos,hneg⟩ :=
    GPT6HardGZKEigenspace.true_E2605_unconditional_arithmetic_prime_BOTH_frobenius_lift_signs
  let c := trueCanonical P Q hQ
  let d := trueCanonical R W hW
  let M := K71AffineField c d
  have hc := trueCanonical_continuous P Q hQ
  have hd := trueCanonical_continuous R W hW
  letI : FiniteDimensional ℚ ↥M := K71AffineField_finite c d hc hd
  letI : IsGalois ℚ ↥M := K71AffineField_galois c d hc hd
  have hnorm : Normal ℚ ↥M := (K71AffineField_galois c d hc hd).to_normal
  refine ⟨P,R,Q,W,hQ,hW,l,fun B => ?_⟩
  obtain ⟨p,I,J,k,hp',hB,hI,hJ,hIu,hJu,hJz,hf,hs,hr⟩ :=
    @absolute_order_six_primes L71 _ _ _ M (K71AffineField_finite c d hc hd) (K71AffineField_galois c d hc hd) σ hσ B
  refine ⟨p,J,k,hp',hB,hJ,hJz,hf,hs,?_⟩
  rcases hr with hr | hr
  · have he : ∀ x:M, k (x:L71) = (σ x:L71) := by
      intro x
      calc
        k (x:L71) = (((AlgEquiv.restrictNormalHom M k) x : M):L71) :=
          (@AlgEquiv.restrictNormalHom_apply ℚ _ L71 _ _ M hnorm k x).symm
        _ = _ := congrArg (fun τ : M ≃ₐ[ℚ] M => (τ x:L71)) hr
    obtain ⟨hk2,hker,hseed,htest⟩ := hpos k he
    exact ⟨hk2,hker,by rw [hseed]; decide,htest⟩
  · have he : ∀ x:M, k (x:L71) = (σ⁻¹ x:L71) := by
      intro x
      calc
        k (x:L71) = (((AlgEquiv.restrictNormalHom M k) x : M):L71) :=
          (@AlgEquiv.restrictNormalHom_apply ℚ _ L71 _ _ M hnorm k x).symm
        _ = _ := congrArg (fun τ : M ≃ₐ[ℚ] M => (τ x:L71)) hr
    obtain ⟨hk2,hker,hseed,htest⟩ := hneg k he
    exact ⟨hk2,hker,by rw [hseed]; decide,htest⟩

#print axioms E2605_absolute_local_Kummer_detection
end
end BSDAbsolute
