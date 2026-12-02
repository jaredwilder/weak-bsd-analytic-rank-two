import NormalThreeSubgroupPrime
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.OpenSubgroup
/-! Construction of an actual finite Galois number field of degree nine
from a continuous surjective pair of cubic characters of an absolute
Galois group. This proves the exact finite-quotient Galois correspondence
needed to apply the arithmetic prime selection, not just finite cosets. -/
namespace CrossCloseNine
open NumberField
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {K L : Type*} [Field K] [NumberField K]
  [Field L] [Algebra K L] [IsGalois K L]

abbrev Pair3 := Multiplicative (ZMod 3 × ZMod 3)
def quotientField (h: (L≃ₐ[K]L) →* Pair3) : IntermediateField K L :=
  IntermediateField.fixedField h.ker

theorem pair_card : Nat.card Pair3 = 9 := by
  change Nat.card (ZMod 3 × ZMod 3)=9
  rw [Nat.card_prod,Nat.card_zmod]

theorem quotientField_kernel_open
    (h:(L≃ₐ[K]L)→*Pair3) (hc:Continuous (h: (L≃ₐ[K]L)→Pair3)) :
    IsOpen ((h.ker:Subgroup (L≃ₐ[K]L)):Set (L≃ₐ[K]L)) := by
  change IsOpen {g : L≃ₐ[K]L | h g = 1}
  exact (isOpen_discrete ({1}:Set Pair3)).preimage hc

theorem quotientField_finite
    (h:(L≃ₐ[K]L)→*Pair3) (hc:Continuous (h:(L≃ₐ[K]L)→Pair3)) :
    FiniteDimensional K (quotientField h) := by
  let J : ClosedSubgroup (L≃ₐ[K]L) :=
    ⟨h.ker,Subgroup.isClosed_of_isOpen _ (quotientField_kernel_open h hc)⟩
  have he : (quotientField h).fixingSubgroup=h.ker :=
    InfiniteGalois.fixingSubgroup_fixedField J
  apply (InfiniteGalois.isOpen_iff_finite (quotientField h)).mp
  rw [he]
  exact quotientField_kernel_open h hc

theorem quotientField_degree_nine
    (h:(L≃ₐ[K]L)→*Pair3) (hc:Continuous (h:(L≃ₐ[K]L)→Pair3))
    (hs:Function.Surjective h) :
    Module.finrank K (quotientField h)=9 := by
  let J : ClosedSubgroup (L≃ₐ[K]L) :=
    ⟨h.ker,Subgroup.isClosed_of_isOpen _ (quotientField_kernel_open h hc)⟩
  have he : (quotientField h).fixingSubgroup=h.ker :=
    InfiniteGalois.fixingSubgroup_fixedField J
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,he,Subgroup.index_ker]
  have hr : h.range=⊤ := by
    ext x
    constructor
    · intro _; trivial
    · intro _; obtain ⟨g,hg⟩:=hs x; exact ⟨g,hg⟩
  rw [hr]
  calc
    Nat.card (↥(⊤ : Subgroup Pair3))=Nat.card Pair3 :=
      Nat.card_congr ((Subgroup.topEquiv) : (↥(⊤ : Subgroup Pair3)) ≃* Pair3)
    _=9 := pair_card

theorem quotientField_galois
    (h:(L≃ₐ[K]L)→*Pair3) :
    IsGalois K (quotientField h) := by
  letI : (h.ker:Subgroup (L≃ₐ[K]L)).Normal := MonoidHom.normal_ker h
  exact IsGalois.of_fixedField_normal_subgroup h.ker

#print axioms pair_card
#print axioms quotientField_kernel_open
#print axioms quotientField_finite
#print axioms quotientField_degree_nine
#print axioms quotientField_galois
end
end CrossCloseNine
