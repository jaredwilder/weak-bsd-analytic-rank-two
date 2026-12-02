import TrueGaussDescent31
/-!
Construct inverse integral matrix for ANY actual determinant+1
binary quadratic form transformation, and formally prove the
genuine ProperlyEquivalent relation is SYMMETRIC, not merely
reflexive/transitive.
-/
namespace GPT6CM31GaussDescent
open GPT6HeegnerLocal
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem properlyEquivalent_symmetric
    (F G:ℤ×ℤ×ℤ)
    (hFG:ProperlyEquivalent F G) :
    ProperlyEquivalent G F := by
  obtain ⟨α,β,γ,δ,hdet,hf⟩ := hFG
  refine ⟨δ,-β,-γ,α,?_,?_⟩
  · nlinarith only [hdet]
  · have hComp := formTransform_composition
      F.1 F.2.1 F.2.2 α β γ δ δ (-β) (-γ) α
    have hG :
        formTransform G.1 G.2.1 G.2.2 δ (-β) (-γ) α =
        formTransform
          (formTransform F.1 F.2.1 F.2.2 α β γ δ).1
          (formTransform F.1 F.2.1 F.2.2 α β γ δ).2.1
          (formTransform F.1 F.2.1 F.2.2 α β γ δ).2.2
          δ (-β) (-γ) α := by rw [hf]
    rw [hG,hComp]
    have h1 : α*δ+β*(-γ)=1 := by nlinarith only [hdet]
    have h2 : α*(-β)+β*α=0 := by ring
    have h3 : γ*δ+δ*(-γ)=0 := by ring
    have h4 : γ*(-β)+δ*α=1 := by nlinarith only [hdet]
    rw [h1,h2,h3,h4]
    rcases F with ⟨A,⟨B,C⟩⟩
    simp [formTransform]

#print axioms properlyEquivalent_symmetric
end GPT6CM31GaussDescent
