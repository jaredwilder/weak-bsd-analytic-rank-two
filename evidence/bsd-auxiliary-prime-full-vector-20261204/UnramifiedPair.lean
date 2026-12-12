import InertiaBridge
import ActualK71ThreeTorsionEigenBasis
/-! Genuine arithmetic Frobenius elements in the absolute rational Galois group
at actual extended primes detect the original E2605 mod-3 rational Kummer classes. -/
namespace BSDCyclo
open BSDAbsolute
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

open CrossCloseKummerFp

open CrossCloseCM3 GPT62Cyclic

theorem E2605_any_pair_unramified_full_detection (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R)
    (hclasses:(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
        (trueCanonical P Q hQ) ∉ Submodule.span (ZMod 3)
          ({(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
            (trueCanonical R W hW)}:Set _))
    (hnonzero:(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
        (trueCanonical R W hW) ≠ 0) :
    let c:=trueCanonical P Q hQ
    let d:=trueCanonical R W hW
    ∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (𝓞 L71)) (k:GQ71),
      p.Prime ∧ B < p ∧ 2605 < p ∧ p%12=11 ∧ ¬ IsSquare (-71:ZMod p) ∧
      I.IsPrime ∧ I.under ℤ=Ideal.span {(p:ℤ)} ∧
      IsArithFrobAt ℤ k I ∧ k ∈ MulAction.stabilizer GQ71 I ∧ k∉H71 ∧
      (∀ t:VQ71,k • t=complexConj71 • t) ∧
      (∃ (hk2:k^2∈H71),
        (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
        evalFun c ⟨k^2,hk2⟩ ≠ 0 ∧ evalFun d ⟨k^2,hk2⟩ = 0) ∧
      (∀ u ∈ I.inertia GQ71, ∃ hu:u∈H71,
        (⟨u,hu⟩:H71)∈actionKernel H71 VQ71 ∧
        evalFun c ⟨u,hu⟩=0 ∧ evalFun d ⟨u,hu⟩=0) := by
  dsimp only
  intro B
  let c:=trueCanonical P Q hQ
  let d:=trueCanonical R W hW
  let M:=K71AffineField c d
  have hc:=trueCanonical_continuous P Q hQ
  have hd:=trueCanonical_continuous R W hW
  letI : FiniteDimensional ℚ ↥M := K71AffineField_finite c d hc hd
  letI : IsGalois ℚ ↥M := K71AffineField_galois c d hc hd
  letI : NumberField ↥M := NumberField.of_module_finite ℚ ↥M
  have hnorm : Normal ℚ ↥M := (K71AffineField_galois c d hc hd).to_normal
  obtain ⟨p,I,k,hp,hB,hlarge,hmod,hns,hI,hu,hf,hs,hout,hact,hk2,hker,hseed,htest⟩ :=
    E2605_any_independent_pair_aux_prime P R Q W hQ hW hclasses hnonzero
      (max B (discr M).natAbs)
  letI : I.IsPrime := hI
  refine ⟨p,I,k,hp,(le_max_left _ _).trans_lt hB,hlarge,hmod,hns,hI,hu,hf,hs,hout,hact,
    ⟨hk2,hker,hseed,htest⟩,?_⟩
  intro u hui
  have hrest := @inertia_restrict_one_of_large_prime L71 _ _ _ M
    (K71AffineField_finite c d hc hd) (K71AffineField_galois c d hc hd) inferInstance p hp
    ((le_max_right B (discr M).natAbs).trans_lt hB) I hI hu k hf u hui
  have hfix : u∈M.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff M u).mpr
    intro x hx
    let y:M := ⟨x,hx⟩
    have he := congrArg (fun τ:M ≃ₐ[ℚ] M => (τ y:L71)) hrest
    have hh := @AlgEquiv.restrictNormalHom_apply ℚ _ L71 _ _ M hnorm u y
    exact hh.symm.trans he
  have hcore : u∈rationalAffineCore H71 c d := by
    rw [←K71AffineField_fixes_exactly c d hc hd]
    exact hfix
  exact rationalAffineCore_zero H71 c d u hcore

#print axioms E2605_any_pair_unramified_full_detection
end
end BSDCyclo
