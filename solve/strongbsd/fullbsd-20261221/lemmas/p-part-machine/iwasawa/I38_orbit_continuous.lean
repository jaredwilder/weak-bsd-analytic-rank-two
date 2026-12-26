-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]

/-- orbit maps into a discrete set are continuous as soon as the stabilizer is open. -/
theorem orbit_continuous_of_open_stabilizer (b : X) (hU : IsOpen (MulAction.stabilizer G b : Set G)) :
    Continuous (fun g : G => g • b) := by
  rw [continuous_discrete_rng]
  intro y
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun u => g * u) '' (MulAction.stabilizer G b : Set G), ?_, ?_, ⟨1, (MulAction.stabilizer G b).one_mem, mul_one g⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    show (g * u) • b = y
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp hu]
    exact hg
  · exact (Homeomorph.mulLeft g).isOpenMap _ hU

/-- the Kummer cocycle sigma |-> sigma (s c) - s c is continuous when the stabilizer of s c is open
(X a discrete additive group with a distributive action). -/
theorem kummer_cocycle_continuous {E : Type*} [AddCommGroup E] [TopologicalSpace E] [DiscreteTopology E]
    [DistribMulAction G E] (b : E) (hU : IsOpen (MulAction.stabilizer G b : Set G)) :
    Continuous (fun g : G => g • b - b) :=
  (continuous_discrete_rng.mpr fun y => by
    have hc := orbit_continuous_of_open_stabilizer b hU
    have : (fun g : G => g • b - b) ⁻¹' {y} = (fun g : G => g • b) ⁻¹' {y + b} := by
      ext g; simp [sub_eq_iff_eq_add]
    rw [this]
    exact hc.isOpen_preimage _ (isOpen_discrete _))

#print axioms orbit_continuous_of_open_stabilizer
#print axioms kummer_cocycle_continuous
