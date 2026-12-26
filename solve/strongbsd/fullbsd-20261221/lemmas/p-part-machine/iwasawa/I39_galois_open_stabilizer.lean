-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

open IntermediateField

/-- the Galois elements fixing two given algebraic numbers form an open set of the absolute Galois
group (Krull topology): it contains the fixing group of the finite extension they generate. -/
theorem fix_pair_isOpen (x y : AlgebraicClosure ℚ) :
    IsOpen {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ | σ x = x ∧ σ y = y} := by
  set L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {x, y} with hL
  haveI : FiniteDimensional ℚ L := by
    rw [hL]
    exact IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  have hopen : IsOpen (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
    IntermediateField.fixingSubgroup_isOpen L
  have hxL : x ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨(fun τ => σ * τ) '' (L.fixingSubgroup : Set _), ?_, (Homeomorph.mulLeft σ).isOpenMap _ hopen,
    ⟨1, L.fixingSubgroup.one_mem, mul_one σ⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hτx : τ x = x := (IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ x hxL
  have hτy : τ y = y := (IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ y hyL
  refine ⟨?_, ?_⟩
  · show σ (τ x) = x
    rw [hτx]; exact hσ.1
  · show σ (τ y) = y
    rw [hτy]; exact hσ.2

#print axioms fix_pair_isOpen
