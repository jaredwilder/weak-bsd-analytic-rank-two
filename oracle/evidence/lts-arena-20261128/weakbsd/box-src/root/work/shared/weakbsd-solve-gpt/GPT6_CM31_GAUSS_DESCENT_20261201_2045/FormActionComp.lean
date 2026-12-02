import AllReducedAreActualHeegner
/-!
EXACT GAUSS REDUCTION SOURCE ARITHMETIC, all integer coefficients.
Prove transformations under unimodular integral changes of basis
compose and are transitively properly equivalent. No modularity/GZK.
-/
namespace GPT6CM31GaussDescent
open GPT6HeegnerLocal
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

theorem formTransform_composition
    (A B C α β γ δ x y u v:ℤ) :
    formTransform
      (formTransform A B C α β γ δ).1
      (formTransform A B C α β γ δ).2.1
      (formTransform A B C α β γ δ).2.2
      x y u v =
    formTransform A B C
      (α*x+β*u) (α*y+β*v)
      (γ*x+δ*u) (γ*y+δ*v) := by
  simp only [formTransform]
  congr 1 <;> ring

theorem properlyEquivalent_reflexive (F:ℤ×ℤ×ℤ) :
    ProperlyEquivalent F F := by
  obtain ⟨A,B,C⟩:=F
  refine ⟨1,0,0,1,by norm_num,?_⟩
  simp [formTransform]

theorem properlyEquivalent_transitive (F G H:ℤ×ℤ×ℤ)
    (hFG:ProperlyEquivalent F G)
    (hGH:ProperlyEquivalent G H) :
    ProperlyEquivalent F H := by
  obtain ⟨α,β,γ,δ,hdet,hf⟩:=hFG
  obtain ⟨x,y,u,v,hdet2,hg⟩:=hGH
  refine ⟨α*x+β*u,α*y+β*v,γ*x+δ*u,γ*y+δ*v,?_,?_⟩
  · have hh :
      (α*x+β*u)*(γ*y+δ*v)-(α*y+β*v)*(γ*x+δ*u) =
      (α*δ-β*γ)*(x*v-y*u) := by ring
    rw [hh,hdet,hdet2]
    ring
  · calc
      formTransform F.1 F.2.1 F.2.2
        (α*x+β*u) (α*y+β*v) (γ*x+δ*u) (γ*y+δ*v) =
        formTransform
          (formTransform F.1 F.2.1 F.2.2 α β γ δ).1
          (formTransform F.1 F.2.1 F.2.2 α β γ δ).2.1
          (formTransform F.1 F.2.1 F.2.2 α β γ δ).2.2
          x y u v := (formTransform_composition ..).symm
      _ = formTransform G.1 G.2.1 G.2.2 x y u v := by rw [hf]
      _ = H := hg

theorem properlyEquivalent_shear (A B C m:ℤ) :
    ProperlyEquivalent (A,B,C)
      (A,B+2*A*m,C+B*m+A*m^2) := by
  refine ⟨1,m,0,1,by ring,?_⟩
  simp only [formTransform, one_mul, zero_mul, zero_add, add_zero,
    one_pow, mul_one, pow_zero]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

theorem properlyEquivalent_swap (A B C:ℤ) :
    ProperlyEquivalent (A,B,C) (C,-B,A) := by
  refine ⟨0,-1,1,0,by norm_num,?_⟩
  simp [formTransform]

#print axioms formTransform_composition
#print axioms properlyEquivalent_transitive
#print axioms properlyEquivalent_shear
#print axioms properlyEquivalent_swap
end GPT6CM31GaussDescent
