import K71TrueArithmeticFrobSeed
/-! True Kummer detection is stable when changing the absolute Galois
lift by an element of the genuine finite affine normal kernel.
This is the missing lift-independence needed to read projected
Kummer data at honest arithmetic Frobenius primes. -/
namespace GPT6HardDescent
open groupCohomology GPT62Morning GPT62NullHeegner
open CrossCloseSah GPT62GeneralFrob
noncomputable section
set_option maxHeartbeats 1500000
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
variable (H : Subgroup G) [DistribMulAction H M] [SMulCommClass H (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (c d : GPT62Morning.C (G:=H) (M:=M))

/-- The selected square's Kummer values (BOTH original cocycles)
are invariant under changing a Galois element by the true normal
core of the two-cocycle affine representation. -/
theorem affine_core_square_coset_invariance
    (g n : G) (hg2 : g^2∈H)
    (hker : (⟨g^2,hg2⟩:H) ∈ actionKernel H M)
    (hn:n∈rationalAffineCore H c d) :
    ∃ hgn2:(g*n)^2∈H,
      (⟨(g*n)^2,hgn2⟩:H)∈actionKernel H M ∧
      evalFun c ⟨(g*n)^2,hgn2⟩ = evalFun c ⟨g^2,hg2⟩ ∧
      evalFun d ⟨(g*n)^2,hgn2⟩ = evalFun d ⟨g^2,hg2⟩ := by
  have hconjN : g⁻¹*n*g∈rationalAffineCore H c d :=
    by simpa only [inv_inv] using
      (rationalAffineCore_normal H c d).conj_mem n hn g⁻¹
  obtain ⟨hconjH,hconjK,hconjC,hconjD⟩ :=
    rationalAffineCore_zero H c d _ hconjN
  obtain ⟨hnH,hnK,hnC,hnD⟩ :=
    rationalAffineCore_zero H c d n hn
  let w : H := ⟨g^2,hg2⟩
  let u : H := ⟨g⁻¹*n*g,hconjH⟩
  let v : H := ⟨n,hnH⟩
  have he : (g*n)^2 = (w*u*v : H).val := by
    change (g*n)^2 = g^2*(g⁻¹*n*g)*n
    simp only [pow_two]
    group
  have hgn2 : (g*n)^2∈H := he ▸ (w*u*v).property
  have hEq : (⟨(g*n)^2,hgn2⟩:H)=w*u*v :=
    Subtype.ext he
  have hwu : (w*u*v) ∈ actionKernel H M :=
    (actionKernel H M).mul_mem
      ((actionKernel H M).mul_mem hker hconjK) hnK
  refine ⟨hgn2, ?_, ?_, ?_⟩
  · rwa [hEq]
  · rw [hEq]
    calc
      evalFun c (w*u*v) = evalFun c (w*u)+evalFun c v := by
        exact coc_mul _ (eval_coc c) (w*u) v
            ((actionKernel H M).mul_mem hker hconjK)
      _ = (evalFun c w+evalFun c u)+evalFun c v := by
        rw [coc_mul _ (eval_coc c) w u hker]
      _ = evalFun c w := by simp [w,u,v,hconjC,hnC]
  · rw [hEq]
    calc
      evalFun d (w*u*v) = evalFun d (w*u)+evalFun d v := by
        exact coc_mul _ (eval_coc d) (w*u) v
            ((actionKernel H M).mul_mem hker hconjK)
      _ = (evalFun d w+evalFun d u)+evalFun d v := by
        rw [coc_mul _ (eval_coc d) w u hker]
      _ = evalFun d w := by simp [w,u,v,hconjD,hnD]

#print axioms affine_core_square_coset_invariance
end
end GPT6HardDescent
