import ActualFrobOrder
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
noncomputable section
set_option maxHeartbeats 600000
variable (K L M N : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Field M] [NumberField M] [Field N] [NumberField N]
variable [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N]
variable [IsScalarTower K L N] [IsScalarTower K M N]
variable [FiniteDimensional K L] [FiniteDimensional K M] [FiniteDimensional K N]
variable [IsGalois K L] [IsGalois K M] [IsGalois K N]
theorem infinitely_order_six_frob (hL : Module.finrank K L = 2)
    (hM : Module.finrank K M = 3) (hN : Module.finrank K N = 6) :
    ¬ ({p : P K | p.asIdeal.ramificationIdxIn (O N) = 1 ∧
        ∃ (q : P N) (g : N ≃ₐ[K] N), q.asIdeal.under (O K) = p.asIdeal ∧
          IsArithFrobAt (O K) g q.asIdeal ∧ orderOf g = 6}).Finite := by
  intro hf
  apply infinitely_six_inert K L M N hL hM hN
  apply hf.subset
  intro p hp
  refine ⟨hp.1,?_⟩
  obtain ⟨q,g,hq,hg,ho⟩ := frob_order_full K N p (hp.2.trans hN.symm)
  exact ⟨q,g,hq,hg,ho.trans hN⟩
end
#print axioms infinitely_order_six_frob
end GPT62Cyclic
