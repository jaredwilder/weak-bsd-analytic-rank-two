import E2605AbsoluteDetection
import ResidueLocal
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

/-! The two genuine global Kummer classes remain separated on a genuine
local decomposition group, even after arbitrary local coboundary changes. -/
theorem E2605_local_nonspan :
  ∃ (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R),
    let c:=trueCanonical P Q hQ
    let d:=trueCanonical R W hW
    ∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (𝓞 L71)),
      p.Prime ∧ B<p ∧ I.IsPrime ∧ I.under ℤ=Ideal.span {(p:ℤ)} ∧
      ∀ (a:ZMod 3) (v:VQ71), ∃ n:H71,
        n.val ∈ MulAction.stabilizer GQ71 I ∧
        evalFun c n ≠ a • evalFun d n + (n • v - v) := by
  obtain ⟨P,R,Q,W,hQ,hW,l,h⟩ := E2605_absolute_local_Kummer_detection
  refine ⟨P,R,Q,W,hQ,hW,fun B => ?_⟩
  obtain ⟨p,I,k,hp,hB,hI,hIz,hf,hs,hk2,hker,hseed,htest⟩ := h B
  refine ⟨p,I,hp,hB,hI,hIz,fun a v => ?_⟩
  let n : H71 := ⟨k^2,hk2⟩
  refine ⟨n,(MulAction.stabilizer GQ71 I).pow_mem hs 2,?_⟩
  intro he
  have hv : n • v = v := hker v
  have h' := congrArg l he
  rw [hv,sub_self,add_zero,map_smul,htest,smul_zero] at h'
  exact hseed h'

#print axioms E2605_local_nonspan
end
end BSDAbsolute
