import Mathlib.RingTheory.Nullstellensatz
/-! An arbitrary finite-variable polynomial system soluble in a field
extension of an algebraically closed field is already soluble in the base.
No computability, size or finite-equation hypothesis is needed. -/
namespace GPT62Null
open MvPolynomial
set_option maxHeartbeats 10000000
theorem transfer {k K ι : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] [Finite ι] (S : Set (MvPolynomial ι k))
    (h : ∃ v : ι → K, ∀ p ∈ S, aeval v p = 0) :
    ∃ v : ι → k, ∀ p ∈ S, aeval v p = 0 := by
  obtain ⟨v,hv⟩ := h
  have hle : Ideal.span S ≤ RingHom.ker (aeval v).toRingHom :=
    Ideal.span_le.mpr hv
  have hproper : Ideal.span S ≠ ⊤ := by
    intro ht
    rw [ht,top_le_iff] at hle
    exact RingHom.ker_ne_top _ hle
  obtain ⟨M,hM,hSM⟩ := Ideal.exists_le_maximal _ hproper
  obtain ⟨w,hw⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hM
  refine ⟨w,?_⟩
  intro p hp
  apply (mem_vanishingIdeal_singleton_iff w p).mp
  rw [← hw]
  exact hSM (Ideal.subset_span hp)
#print axioms transfer
end GPT62Null
