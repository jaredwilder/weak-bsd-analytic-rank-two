import E2605Inert
import E2605LocalNonspan
/-! Genuine arithmetic Frobenius elements in the absolute rational Galois group
at actual extended primes detect the original E2605 mod-3 rational Kummer classes. -/
namespace BSDAbsolute
open GPT6HardGZKEigenspace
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

theorem E2605_inert_absolute_local_nonspan :
  ∃ (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R),
    let c:=trueCanonical P Q hQ
    let d:=trueCanonical R W hW
    ∃ (l:VQ71→ₗ[ZMod 3] ZMod 3),
      ∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (𝓞 L71)) (k:GQ71),
        p.Prime ∧ B<p ∧ 2605<p ∧ ¬ IsSquare (-71:ZMod p) ∧
        I.IsPrime ∧ I.under ℤ=Ideal.span {(p:ℤ)} ∧
        IsArithFrobAt ℤ k I ∧ k ∈ MulAction.stabilizer GQ71 I ∧ k∉H71 ∧
        (∃ (hk2:k^2∈H71),
          (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
          l (evalFun c ⟨k^2,hk2⟩) ≠ 0 ∧
          l (evalFun d ⟨k^2,hk2⟩) = 0) ∧
        (∀ (a:ZMod 3) (v:VQ71), ∃ n:H71,
          n.val ∈ MulAction.stabilizer GQ71 I ∧
          evalFun c n ≠ a • evalFun d n + (n • v - v)) := by
  obtain ⟨P,R,Q,W,hQ,hW,l,g,hg2,σ,hout,hker,hseed,htest,hrestrict,hσ,hp⟩ :=
    GPT6HardDescent.actual_E2605_unconditional_rational_prime_Kummer_SEED_TEST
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
    @absolute_order_six_primes L71 _ _ _ M (K71AffineField_finite c d hc hd) (K71AffineField_galois c d hc hd) σ hσ (max B 2605)
  have hlarge := (le_max_right B 2605).trans_lt hB
  have hpB := (le_max_left B 2605).trans_lt hB
  letI : Fact p.Prime := ⟨hp'⟩
  letI : J.IsPrime := hJ
  have he : k∉H71 ∧ ∃ (hk2:k^2∈H71),
      (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
      l (evalFun c ⟨k^2,hk2⟩) ≠ 0 ∧ l (evalFun d ⟨k^2,hk2⟩) = 0 := by
    rcases hr with hr | hr
    · have hkr : ∀ x:M, k (x:L71) = (σ x:L71) := by
        intro x
        calc
          k (x:L71) = (((AlgEquiv.restrictNormalHom M k) x : M):L71) :=
            (@AlgEquiv.restrictNormalHom_apply ℚ _ L71 _ _ M hnorm k x).symm
          _ = _ := congrArg (fun τ : M ≃ₐ[ℚ] M => (τ x:L71)) hr
      have hkout : k∉H71 := same_restriction_outside c d hc hd g k hout
        (fun x => (hkr x).trans (hrestrict x))
      obtain ⟨hk2,hker',hseed',htest'⟩ := true_E2605_selected_prime_all_lifts_detect
        P R Q W hQ hW l g hg2 σ hker hseed htest hrestrict k hkr
      exact ⟨hkout,hk2,hker',by rw [hseed']; decide,htest'⟩
    · have hkr : ∀ x:M, k (x:L71) = (σ⁻¹ x:L71) := by
        intro x
        calc
          k (x:L71) = (((AlgEquiv.restrictNormalHom M k) x : M):L71) :=
            (@AlgEquiv.restrictNormalHom_apply ℚ _ L71 _ _ M hnorm k x).symm
          _ = _ := congrArg (fun τ : M ≃ₐ[ℚ] M => (τ x:L71)) hr
      have hgi : ∀ x:M, ((σ⁻¹ x:M):L71) = g⁻¹ (x:L71) := by
        intro x
        apply g.injective
        have h := hrestrict (σ⁻¹ x)
        simpa using h.symm
      have hkout : k∉H71 := same_restriction_outside c d hc hd g⁻¹ k
        (fun h => hout (by simpa using H71.inv_mem h))
        (fun x => (hkr x).trans (hgi x))
      obtain ⟨hk2,hker',hseed',htest'⟩ := true_E2605_selected_inverse_prime_all_lifts_detect
        P R Q W hQ hW l g hg2 σ hker hseed htest hrestrict k hkr
      exact ⟨hkout,hk2,hker',by rw [hseed']; decide,htest'⟩
  obtain ⟨hkout,hk2,hker',hseed',htest'⟩ := he
  refine ⟨p,J,k,hp',hpB,hlarge,nonsquare_of_outside_frob p (by omega) J hJz k hkout hf,
    hJ,hJz,hf,hs,hkout,⟨hk2,hker',hseed',htest'⟩,?_⟩
  intro a v
  let n : H71 := ⟨k^2,hk2⟩
  refine ⟨n,(MulAction.stabilizer GQ71 J).pow_mem hs 2,?_⟩
  intro heq
  have hv : n • v = v := hker' v
  have h' := congrArg l heq
  rw [hv,sub_self,add_zero,map_smul,htest',smul_zero] at h'
  exact hseed' h'

#print axioms E2605_inert_absolute_local_nonspan
end
end BSDAbsolute
