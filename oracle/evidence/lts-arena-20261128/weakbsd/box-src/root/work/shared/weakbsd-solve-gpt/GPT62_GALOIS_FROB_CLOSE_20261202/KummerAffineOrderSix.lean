import FrobeniusInverseDetection
/-! Genuine finite-characteristic 3-torsion affine quotient exponent:
for any actual degree-three continuous 1-cocycle, cube of an element
acting trivially on the 3-torsion module has zero cocycle evaluation.
This is the exact relation required to make the selected inert square
have order dividing 3 in the minimal affine Galois quotient. -/
namespace GPT62GeneralFrob
open groupCohomology GPT62Morning GPT62NullHeegner CrossCloseKrull CrossCloseSah
noncomputable section
set_option maxHeartbeats 1500000
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
  [DistribMulAction G M] [SMulCommClass G (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (c : GPT62Morning.C (G:=G) (M:=M)) (x : G)

theorem actual_cocycle_cube_zero (hx : x ∈ actionKernel G M) :
    evalFun c (x^3) = 0 := by
  have h2 : x^2 ∈ actionKernel G M := (actionKernel G M).pow_mem hx 2
  have hp2 : evalFun c (x^2) = evalFun c x + evalFun c x := by
    rw [pow_two]
    exact coc_mul _ (eval_coc c) x x hx
  have hp3 : evalFun c (x^3) =
      evalFun c x + evalFun c x + evalFun c x := by
    rw [show x^3=x^2*x by group,coc_mul _ (eval_coc c) (x^2) x h2,hp2]
  have hh : (3 : ℕ) • evalFun c x = 0 := by
    rw [←Nat.cast_smul_eq_nsmul (ZMod 3) 3 (evalFun c x)]
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp [h3]
  rw [hp3]
  simpa only [three_nsmul, add_assoc] using hh 

#print axioms actual_cocycle_cube_zero
end
end GPT62GeneralFrob
