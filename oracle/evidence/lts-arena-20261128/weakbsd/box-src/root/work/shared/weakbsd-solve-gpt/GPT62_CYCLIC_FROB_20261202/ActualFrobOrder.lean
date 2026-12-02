import SixInert
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 600000
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
theorem frob_order_full (p : P K) (hf : p.asIdeal.inertiaDegIn (O L) = Module.finrank K L) :
    ∃ (q : P L) (g : L ≃ₐ[K] L),
      q.asIdeal.under (O K) = p.asIdeal ∧
      IsArithFrobAt (O K) g q.asIdeal ∧ orderOf g = Module.finrank K L := by
  classical
  letI : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨q⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (O L)))
  letI : q.val.IsPrime := q.property.1
  letI : q.val.LiesOver p.asIdeal := q.property.2
  have hq : q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal p.ne_bot
  letI : q.val.IsMaximal := q.property.1.isMaximal hq
  letI := Ideal.Quotient.field p.asIdeal
  letI := Ideal.Quotient.field q.val
  letI : Finite (O K ⧸ p.asIdeal) := p.asIdeal.finiteQuotientOfFreeOfNeBot p.ne_bot
  letI : Finite (O L ⧸ q.val) := q.val.finiteQuotientOfFreeOfNeBot hq
  letI : Fintype (O K ⧸ p.asIdeal) := Fintype.ofFinite _
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant (O K) (L ≃ₐ[K] L) q.val
  refine ⟨⟨q.val,q.property.1,hq⟩,g,q.property.2.over.symm,hg,?_⟩
  let G := L ≃ₐ[K] L
  let v : MulAction.stabilizer G q.val := ⟨g,hg.mem_stabilizer⟩
  let m := Ideal.Quotient.stabilizerHom q.val p.asIdeal G
  have hm : m v = FiniteField.frobeniusAlgEquivOfAlgebraic (O K ⧸ p.asIdeal) (O L ⧸ q.val) := by
    ext x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.stabilizerHom_apply]
    have h := AlgHom.IsArithFrobAt.mk_apply hg a
    change Ideal.Quotient.mk q.val (g • a) =
      (Ideal.Quotient.mk q.val a) ^ Nat.card (O K ⧸ q.val.under (O K)) at h
    rw [← q.property.2.over, Nat.card_eq_fintype_card] at h
    simpa [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, v, m] using h
  have ho := orderOf_map_dvd m v
  rw [hm, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      ← Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal q.val,
      ← Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q.val G, hf] at ho
  have hv : orderOf v = orderOf g := (orderOf_injective (MulAction.stabilizer G q.val).subtype Subtype.val_injective v).symm
  rw [hv] at ho
  letI : Fintype G := Fintype.ofFinite _
  have hdiv : orderOf g ∣ Module.finrank K L := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  exact Nat.dvd_antisymm hdiv ho
end
#print axioms frob_order_full
end GPT62Cyclic
