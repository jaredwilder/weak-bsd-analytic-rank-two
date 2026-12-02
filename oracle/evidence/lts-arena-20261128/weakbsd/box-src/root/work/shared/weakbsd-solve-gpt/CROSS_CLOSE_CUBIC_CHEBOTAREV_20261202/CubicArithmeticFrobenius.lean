import CubicSplitTarget
/-! Genuine arithmetic Frobenius of order three with a prescribed
split cubic subfield. No general Chebotarev and no arbitrary
conjugacy-class prime existence assumption. -/
namespace CrossCloseCubic
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic BSDDegreeOne
noncomputable section
set_option maxHeartbeats 1500000
variable (K L : Type*) [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]
variable (N:Type*) [Field N] [NumberField N]
  [Algebra L N] [FiniteDimensional L N] [IsGalois L N]

def selectedCubicFrobenius : Set (P L) :=
  {q | q∈selectedCubicLinePrime K L N ∧
      ∃ (Q:P N) (g:N ≃ₐ[L] N),
        Q.asIdeal.under (O L) = q.asIdeal ∧
        IsArithFrobAt (O L) g Q.asIdeal ∧
        orderOf g=3}

theorem infinitely_selected_cubic_frobenius
    (hL:Module.finrank K L=3) (hN:Module.finrank L N=3) :
    ¬ (selectedCubicFrobenius K L N).Finite := by
  intro hf
  apply infinitely_selected_cubic_line K L N hL hN
  apply hf.subset
  intro q hq
  have hc : q.asIdeal.inertiaDegIn (O N) = Module.finrank L N :=
    hq.1.2.2.trans hN.symm
  obtain ⟨Q,g,hQg,hfrob,hord⟩ := frob_order_full L N q hc
  exact ⟨hq,Q,g,hQg,hfrob,hord.trans hN⟩

theorem infinitely_cubic_frob_nonidentity
    (hL:Module.finrank K L=3) (hN:Module.finrank L N=3) :
    ¬ ({q:P L |
      q∈selectedCubicLinePrime K L N ∧
      ∃ (Q:P N) (g:N ≃ₐ[L] N),
        Q.asIdeal.under (O L) = q.asIdeal ∧
        IsArithFrobAt (O L) g Q.asIdeal ∧
        g≠1}).Finite := by
  intro hf
  apply infinitely_selected_cubic_frobenius K L N hL hN
  apply hf.subset
  intro q hq
  obtain ⟨Q,g,hQg,hfrob,ho⟩:=hq.2
  refine ⟨hq.1,Q,g,hQg,hfrob,?_⟩
  intro hg
  rw [hg] at ho
  norm_num at ho

#print axioms infinitely_selected_cubic_frobenius
#print axioms infinitely_cubic_frob_nonidentity
end
end CrossCloseCubic
