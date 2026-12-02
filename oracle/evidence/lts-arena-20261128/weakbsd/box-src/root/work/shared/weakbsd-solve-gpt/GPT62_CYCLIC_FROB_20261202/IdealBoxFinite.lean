import IdealBoxCover
/-! An arbitrary finite set of ideals lies in a bounded exponent box. -/
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
noncomputable section
open scoped Classical
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem finite_box_covers (A:Finset (J K)) :
    ∃ (S:Finset (P K)) (N:ℕ),
      A ⊆ (Finset.univ : Finset (S→Fin N)).image (truncBox K S N) := by
  classical
  let S := A.biUnion (supp K)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun q:A×S => expn K q.1.val q.2.val)
  refine ⟨S,B+1,?_⟩
  intro I hI
  have hsub : supp K I⊆S := fun p hp => Finset.mem_biUnion.mpr ⟨I,hI,hp⟩
  let f : S→Fin (B+1) := fun p =>
    ⟨expn K I p.val,Nat.lt_succ_of_le (hB ⟨(⟨I,hI⟩,p),rfl⟩)⟩
  exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,box_surj_of_support K I S hsub⟩
end
#print axioms finite_box_covers
end GPT62Cyclic
