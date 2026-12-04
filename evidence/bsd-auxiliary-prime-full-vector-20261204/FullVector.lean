import AuxiliaryPrime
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

theorem canonical_square_fixed (P:RP71) (Q:AQ71) (hQ:3 • Q=actualRationalPoint P)
    (g:GQ71) (hg2:g^2∈H71) (hker:(⟨g^2,hg2⟩:H71)∈actionKernel H71 VQ71) :
    g • evalFun (trueCanonical P Q hQ) ⟨g^2,hg2⟩ =
      evalFun (trueCanonical P Q hQ) ⟨g^2,hg2⟩ := by
  let t:VQ71 := ⟨g • Q-Q,by
    change 3 • (g • Q-Q)=0
    rw [nsmul_sub,←action_nsmul,hQ,actualRationalPoint_fixed,sub_self]⟩
  have ht := congrArg Subtype.val (hker t)
  change g^2 • (g • Q-Q)=g • Q-Q at ht
  apply Subtype.ext
  change g • (g^2 • Q-Q)=g^2 • Q-Q
  rw [smul_sub] at ht ⊢
  have he : g • (g^2 • Q)=g^2 • (g • Q) := by
    rw [←mul_smul,←mul_smul]; congr 1
  rw [he]
  calc
    _ = (g^2 • (g • Q)-g^2 • Q) + (g^2 • Q-g • Q) := by abel
    _ = _ := by rw [ht]; abel

theorem plus_eigenline (u:VQ71) (hu:complexConj71 • u=u)
    (v:VQ71) (hvp:wPlus v≠0) (hvm:wMinus v≠0)
    (hspan:∀ P:VQ71,∃ s t:ZMod 3,P=s • wPlus v+t • wMinus v) :
    ∃ s:ZMod 3,u=s • wPlus v := by
  obtain ⟨s,t,he⟩:=hspan u
  have htau : tau u=u := hu
  rw [he,map_add,map_smul,map_smul,plus_eigen,minus_eigen,smul_neg] at htau
  have h2:(2:ZMod 3) • (t • wMinus v)=0 := by
    rw [two_smul]
    calc
      _ = (s • wPlus v+t • wMinus v)-(s • wPlus v + -(t • wMinus v)) := by abel
      _ = 0 := by rw [htau,sub_self]
  have ht:t=0 := (smul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by decide))).resolve_right hvm
  exact ⟨s,by simpa [ht] using he⟩

theorem plus_projected_zero (u w:VQ71) (hu:complexConj71 • u=u)
    (hw:complexConj71 • w=w) (l:VQ71→ₗ[ZMod 3] ZMod 3)
    (hlu:l u≠0) (hlw:l w=0) : w=0 := by
  obtain ⟨v,hvp,hvm,hind,hspan⟩:=true_E2605_K71_exact_plus_minus_eigenbasis
  obtain ⟨a,ha⟩:=plus_eigenline u hu v hvp hvm hspan
  obtain ⟨b,hb⟩:=plus_eigenline w hw v hvp hvm hspan
  have hl : l (wPlus v)≠0 := by
    intro hz
    apply hlu
    rw [ha,map_smul,hz,smul_zero]
  rw [hb,map_smul] at hlw
  have h0 := (smul_eq_zero.mp hlw).resolve_right hl
  rw [hb,h0,zero_smul]

theorem E2605_auxiliary_prime_full_vector_detection :
  ∃ (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R),
    let c:=trueCanonical P Q hQ
    let d:=trueCanonical R W hW
    ∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (𝓞 L71)) (k:GQ71),
      p.Prime ∧ B < p ∧ 2605 < p ∧ p%12=11 ∧ ¬ IsSquare (-71:ZMod p) ∧
      I.IsPrime ∧ I.under ℤ=Ideal.span {(p:ℤ)} ∧
      IsArithFrobAt ℤ k I ∧ k ∈ MulAction.stabilizer GQ71 I ∧ k∉H71 ∧
      (∀ t:VQ71,k • t=complexConj71 • t) ∧
      ∃ (hk2:k^2∈H71),
        (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
        evalFun c ⟨k^2,hk2⟩ ≠ 0 ∧ evalFun d ⟨k^2,hk2⟩ = 0 := by
  obtain ⟨P,R,Q,W,hQ,hW,l,h⟩:=E2605_auxiliary_prime_local_nonspan
  refine ⟨P,R,Q,W,hQ,hW,fun B => ?_⟩
  obtain ⟨p,I,k,hp,hB,hlarge,hmod,hns,hI,hu,hf,hs,hout,hact,hdet,hlocal⟩:=h B
  obtain ⟨hk2,hker,hseed,htest⟩:=hdet
  have hc:=canonical_square_fixed P Q hQ k hk2 hker
  have hd:=canonical_square_fixed R W hW k hk2 hker
  rw [hact] at hc hd
  refine ⟨p,I,k,hp,hB,hlarge,hmod,hns,hI,hu,hf,hs,hout,hact,hk2,hker,?_,?_⟩
  · intro hz
    exact hseed (by rw [hz,map_zero])
  · exact plus_projected_zero _ _ hc hd l hseed htest

#print axioms canonical_square_fixed
#print axioms plus_eigenline
#print axioms plus_projected_zero
#print axioms E2605_auxiliary_prime_full_vector_detection
end
end BSDCyclo
