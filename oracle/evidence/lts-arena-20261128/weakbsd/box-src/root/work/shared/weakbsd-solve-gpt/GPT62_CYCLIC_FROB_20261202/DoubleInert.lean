import FiniteRamification
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
noncomputable section
set_option maxHeartbeats 600000
variable (K L M : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Field M] [NumberField M] [Algebra K L] [Algebra K M]
variable [FiniteDimensional K L] [FiniteDimensional K M] [IsGalois K L] [IsGalois K M]
theorem infinitely_double_inert (hL : Module.finrank K L = 2)
    (hM : Module.finrank K M = 3) :
    ¬ ({p : P K | p.asIdeal.ramificationIdxIn (O L) = 1 ∧
        p.asIdeal.ramificationIdxIn (O M) = 1 ∧
        p.asIdeal.inertiaDegIn (O L) = 2 ∧ p.asIdeal.inertiaDegIn (O M) = 3}).Finite := by
  intro hf
  apply simultaneous_avoidance K L M
  apply ((hf.union (finite_ramified K L)).union (finite_ramified K M)).subset
  intro p hp
  by_cases h1 : p.asIdeal.ramificationIdxIn (O L) = 1
  · by_cases h2 : p.asIdeal.ramificationIdxIn (O M) = 1
    · exact Or.inl (Or.inl ⟨h1,h2,
        inertia_degree_prime K L p 2 (by decide) hL h1 hp.1,
        inertia_degree_prime K M p 3 (by decide) hM h2 hp.2⟩)
    · exact Or.inr h2
  · exact Or.inl (Or.inr h1)
end
#print axioms infinitely_double_inert
end GPT62Cyclic
