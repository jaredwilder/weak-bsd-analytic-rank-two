import KummerTwoIndependentFromRank3
import Mathlib
/-!
Full rank-three original E2605 rational Kummer classes over the actual
K=-71 Galois H1, not merely two independent classes. Uses exact cardinal
27 versus at most 9 in a two-dimensional ZMod3 span. No class-number,
analytic moment, Heegner reciprocity, or Selmer rank hypotheses.
-/
namespace MorningKummerClose
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull CrossCloseDescent
open groupCohomology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- Cardinal pigeonhole: an injective homomorphism of a group of cardinal
at least 10 into a ZMod3-vector space contains THREE linearly independent
images. No finite-dimensionality assumed. -/
theorem independent_triple_of_card_ten
  (A V : Type) [AddCommGroup A] [AddCommGroup V] [Module (ZMod 3) V]
  (k:A→+ V) (hk:Function.Injective k)
  (hcard:10≤Nat.card A) :
  ∃ x y z:A, k x≠0 ∧
    k y∉Submodule.span (ZMod 3) ({k x}:Set V) ∧
    k z∉Submodule.span (ZMod 3) ({k x,k y}:Set V) := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨x,y,hx,hy⟩ := independent_pair_of_card_four A V k hk (by omega)
  let S:=Submodule.span (ZMod 3) ({k x,k y}:Set V)
  have hz:∃ z:A,k z∉S := by
    by_contra hn
    push Not at hn
    let f:A→S := fun z => ⟨k z,hn z⟩
    have hf:Function.Injective f := by
      intro a b hab
      exact hk (congrArg Subtype.val hab)
    let sf:(ZMod 3 × ZMod 3)→S := fun t =>
      ⟨t.1 • k x + t.2 • k y,
        Submodule.mem_span_pair.mpr ⟨t.1,t.2,rfl⟩⟩
    have hs:Function.Surjective sf := by
      intro w
      obtain ⟨a,b,he⟩:=Submodule.mem_span_pair.mp w.property
      exact ⟨(a,b),Subtype.ext he⟩
    haveI : Finite S := Finite.of_surjective sf hs
    have hl:Nat.card A≤Nat.card S := Nat.card_le_card_of_injective f hf
    have hr:Nat.card S≤Nat.card (ZMod 3 × ZMod 3) :=
      Nat.card_le_card_of_surjective sf hs
    rw [Nat.card_prod, Nat.card_zmod] at hr
    norm_num at hr
    omega
  obtain ⟨z,hz⟩ := hz
  exact ⟨x,y,z,hx,hy,hz⟩

/-- Actual THREE independent classes in the REAL cohomology group of
E2605 over Q(sqrt(-71)), constructed from its rank-three rational MW
quotient, without guessing independent abstract Selmer classes. -/
theorem true_E2605_K71_three_independent_rational_kummer_classes :
  ∃ x y z:mod3 (A E0), K71RationalKummer x≠0 ∧
    K71RationalKummer y∉
      Submodule.span F ({K71RationalKummer x}:Set (H1 R71)) ∧
    K71RationalKummer z∉
      Submodule.span F ({K71RationalKummer x,K71RationalKummer y}:Set (H1 R71)) := by
  apply independent_triple_of_card_ten (mod3 (A E0)) (H1 R71)
    K71RationalKummer K71RationalKummer_injective
  have hh:=K71_rational_card_lower
  omega

noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _

/-- All THREE actual independent rational Kummer classes are members of
the continuous H1 sector (not arbitrary discontinuous cochains). -/
theorem true_E2605_K71_three_independent_CONTINUOUS_kummer_classes :
  ∃ x y z:mod3 (A E0), K71RationalKummer x≠0 ∧
    K71RationalKummer y∉
      Submodule.span F ({K71RationalKummer x}:Set (H1 R71)) ∧
    K71RationalKummer z∉
      Submodule.span F ({K71RationalKummer x,K71RationalKummer y}:Set (H1 R71)) ∧
    K71RationalKummer x∈contClasses G71 Geo71 3 ∧
    K71RationalKummer y∈contClasses G71 Geo71 3 ∧
    K71RationalKummer z∈contClasses G71 Geo71 3 := by
  obtain ⟨x,y,z,hx,hy,hz⟩:=true_E2605_K71_three_independent_rational_kummer_classes
  exact ⟨x,y,z,hx,hy,hz,K71RationalKummer_continuous x,
    K71RationalKummer_continuous y,K71RationalKummer_continuous z⟩
end

#print axioms independent_triple_of_card_ten
#print axioms true_E2605_K71_three_independent_rational_kummer_classes
#print axioms true_E2605_K71_three_independent_CONTINUOUS_kummer_classes
end MorningKummerClose
