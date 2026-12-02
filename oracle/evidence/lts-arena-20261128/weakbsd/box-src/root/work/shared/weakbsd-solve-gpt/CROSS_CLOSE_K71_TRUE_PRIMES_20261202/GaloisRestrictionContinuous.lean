import ActualK71ResidualField
import ActualNinePrimeSelection
import Mathlib.FieldTheory.KrullTopology
/-! Genuine Krull-topological continuity of Galois restriction in any
finite intermediate number-field extension. No axiom of continuity. -/
namespace CrossCloseRestriction
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
variable (F:IntermediateField K L)
  [FiniteDimensional K F]

theorem restrictScalars_continuous :
    Continuous (AlgEquiv.restrictScalars K :
      (L≃ₐ[F]L) → (L≃ₐ[K]L)) := by
  apply continuous_of_continuousAt_one (AlgEquiv.restrictScalarsHom K)
  rw [continuousAt_def]
  intro A hA
  simp only [map_one] at hA
  rw [krullTopology_mem_nhds_one_iff K L] at hA
  obtain ⟨E,hfin,hsub⟩ := hA
  let S : IntermediateField K L := F ⊔ E
  let E' : IntermediateField F L :=
    IntermediateField.extendScalars (show F≤S from le_sup_left)
  haveI : FiniteDimensional K E := hfin
  haveI : FiniteDimensional K S :=
    IntermediateField.finiteDimensional_sup F E
  haveI : FiniteDimensional K E' := by
    change FiniteDimensional K (E'.restrictScalars K)
    rw [IntermediateField.extendScalars_restrictScalars]
    infer_instance
  letI : FiniteDimensional F E' := FiniteDimensional.right K F E'
  have hcontain : (E'.fixingSubgroup : Set (L≃ₐ[F]L)) ⊆
      (AlgEquiv.restrictScalars K : (L≃ₐ[F]L) → (L≃ₐ[K]L)) ⁻¹' A := by
    intro g hg
    apply hsub
    change (AlgEquiv.restrictScalars K g) ∈ E.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hh : (x:L)∈E' := by
      change (x:L)∈S
      exact (le_sup_right : E ≤ S) hx
    have hg' := (IntermediateField.mem_fixingSubgroup_iff E' g).mp hg
    exact hg' x hh
  have hopen := E'.fixingSubgroup_isOpen
  apply Filter.mem_of_superset
    (hopen.mem_nhds (Subgroup.one_mem _))
    hcontain

#print axioms restrictScalars_continuous
end
end CrossCloseRestriction
