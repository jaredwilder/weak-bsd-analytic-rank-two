import SplitAvoidance
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
noncomputable section
set_option maxHeartbeats 600000
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra (O K) (O L)] [Module.Finite (O K) (O L)] [FaithfulSMul (O K) (O L)]
theorem actual_split_mem (p : P K) (d : ℕ) (hd : d ≠ 0)
    (hc : (p.asIdeal.primesOver (O L)).ncard = d)
    (hf : ∀ q ∈ p.asIdeal.primesOver (O L), q.inertiaDeg (O K) = 1) :
    p ∈ splitSet K L d := by
  classical
  let T := p.asIdeal.primesOver (O L)
  have hc' : Nat.card T = d := hc
  letI : Finite T := Nat.finite_of_card_ne_zero (hc' ▸ hd)
  letI : Fintype T := Fintype.ofFinite T
  have hc'' : Fintype.card T = d := by rw [← Nat.card_eq_fintype_card, hc']
  let e : Fin d ≃ T := (Fintype.equivFinOfCardEq hc'').symm
  have hp (i : Fin d) : (e i).val.IsPrime := (e i).property.1
  have hl (i : Fin d) : (e i).val.LiesOver p.asIdeal := (e i).property.2
  have hn (i : Fin d) : (e i).val ≠ ⊥ := by
    intro h
    have hu := (Ideal.liesOver_iff _ _).mp (hl i)
    rw [h] at hu
    have hinj : Function.Injective (algebraMap (O K) (O L)) := FaithfulSMul.algebraMap_injective _ _
    have hb : (⊥ : Ideal (O L)).under (O K) = ⊥ := Ideal.comap_bot_of_injective _ hinj
    exact p.ne_bot (hu.trans hb)
  refine ⟨fun i => ⟨(e i).val, hp i, hn i⟩, ?_, ?_⟩
  · intro i j h
    apply e.injective
    apply Subtype.ext
    exact congrArg HeightOneSpectrum.asIdeal h
  · intro i
    refine ⟨((Ideal.liesOver_iff _ _).mp (hl i)).symm, ?_⟩
    letI := hp i
    letI := hl i
    have h := Ideal.absNorm_pow_inertiaDeg p.asIdeal (e i).val
    rw [hf _ (e i).property, pow_one] at h
    exact h.symm
end
#print axioms actual_split_mem
end GPT62Cyclic
