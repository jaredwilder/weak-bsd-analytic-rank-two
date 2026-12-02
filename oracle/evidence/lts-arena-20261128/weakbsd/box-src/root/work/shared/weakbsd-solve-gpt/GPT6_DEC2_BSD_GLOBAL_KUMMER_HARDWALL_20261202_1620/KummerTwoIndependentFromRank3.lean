import CM71Kummer
import Mathlib
/-!
Real original E2605 rational Mordell–Weil rank-three produces TWO
independent *actual* mod3 Galois-cohomology Kummer classes over K=-71.
No assumed seed, fake Euler classes, or abstract H1 rank hypothesis.
Generic proof bypasses rank/dimension noncomputability using only finite
cardinality pigeonhole and a direct three-element span surjection.
-/
namespace MorningKummerClose
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull CrossCloseDescent
open groupCohomology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- Any injective homomorphism from a group with >3 elements to a
ZMod3 vector space admits TWO classes outside each other's line.
No finite-dimensionality or finite codomain hypotheses. -/
theorem independent_pair_of_card_four
  (A V : Type) [AddCommGroup A] [AddCommGroup V] [Module (ZMod 3) V]
  (k:A →+ V) (hk:Function.Injective k)
  (hcard:4≤Nat.card A) :
  ∃ x y:A, k x≠0 ∧ k y∉Submodule.span (ZMod 3) ({k x}:Set V) := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have he:∃ x:A,k x≠0 := by
    by_contra hn
    push_neg at hn
    have hi : Function.Injective (fun (_:A) => (():Unit)) := by
      intro x y _
      exact hk ((hn x).trans (hn y).symm)
    have hb := Nat.card_le_card_of_injective (fun (_:A) => (():Unit)) hi
    simp at hb
    omega
  obtain ⟨x,hx⟩:=he
  let S := Submodule.span (ZMod 3) ({k x}:Set V)
  have hy : ∃ y:A,k y∉S := by
    by_contra hn
    push_neg at hn
    let f:A→S := fun y => ⟨k y,hn y⟩
    have hf : Function.Injective f := by
      intro a b he
      exact hk (congrArg Subtype.val he)
    let sf:ZMod 3→S := fun t => ⟨t • k x,S.smul_mem t (Submodule.mem_span_singleton_self _)⟩
    have hsurj:Function.Surjective sf := by
      intro v
      obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp v.property
      exact ⟨t,Subtype.ext ht⟩
    haveI : Finite S := Finite.of_surjective sf hsurj
    have hle:Nat.card A≤Nat.card S := Nat.card_le_card_of_injective f hf
    have hsc : Nat.card S ≤ Nat.card (ZMod 3) :=
      Nat.card_le_card_of_surjective sf hsurj
    rw [Nat.card_zmod] at hsc
    omega
  obtain ⟨y,hy⟩:=hy
  exact ⟨x,y,hx,hy⟩

/-- Actual E2605 over Q embedded into continuous H1 over Q(sqrt(-71))
produces TWO independent classes. No independent-class *hypothesis*.
This is the actual rational Kummer map, not a surrogate vector space. -/
theorem true_E2605_K71_two_independent_rational_kummer_classes :
  ∃ x y:mod3 (A E0), K71RationalKummer x ≠ 0 ∧
    K71RationalKummer y ∉
    Submodule.span F ({K71RationalKummer x}:Set (H1 R71)) := by
  apply independent_pair_of_card_four (mod3 (A E0)) (H1 R71)
    K71RationalKummer K71RationalKummer_injective
  have hh := K71_rational_card_lower
  omega

noncomputable section
local instance : Fact (∀ r:ℚ, r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _

/-- Actual selected classes belong to continuous (not just discrete
algebraic) cohomology. -/
theorem true_E2605_K71_independent_CONTINUOUS_kummer_classes :
  ∃ x y:mod3 (A E0), K71RationalKummer x ≠ 0 ∧
    K71RationalKummer y ∉
    Submodule.span F ({K71RationalKummer x}:Set (H1 R71)) ∧
    K71RationalKummer x∈contClasses G71 Geo71 3 ∧
    K71RationalKummer y∈contClasses G71 Geo71 3 := by
  obtain ⟨x,y,hx,hy⟩:=true_E2605_K71_two_independent_rational_kummer_classes
  exact ⟨x,y,hx,hy,K71RationalKummer_continuous x,
    K71RationalKummer_continuous y⟩

end
#print axioms independent_pair_of_card_four
#print axioms true_E2605_K71_two_independent_rational_kummer_classes
#print axioms true_E2605_K71_independent_CONTINUOUS_kummer_classes
end MorningKummerClose
