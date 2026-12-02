import ActualK71FiniteNormalSelection
import Mathlib
/-!
SHARPEN WHAT IS ACTUALLY NECESSARY TO FORCE BSD FOR E2605.
Rank-three actual Mordell–Weil/continuous Kummer data rules out any
TWO-generator submodule of actual H1 containing all rational classes.
Therefore a hypothetical analytic-nonzero -> Selmer dimension<=TWO
bridge (weaker than published rank-one GZK) suffices to force H1=0.
No claim that the bridge has been proved; it is an explicit hypothesis,
not an axiom or a made-up Heegner reciprocity relation.
-/
namespace MorningKummerClose
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull CrossCloseDescent
open groupCohomology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- Actual E2605 rank-three Kummer image is NEVER contained in a
2-generator F3 subspace of its true K=-71 elliptic Galois H1, even
if the two generators are arbitrary cohomology classes. -/
theorem true_E2605_K71_rational_Kummer_image_not_two_generated
  (u v:H1 R71) :
  ∃ x:mod3 (A E0), K71RationalKummer x ∉
    Submodule.span F ({u,v}:Set (H1 R71)) := by
  haveI : Finite (mod3 (A E0)) := Nat.finite_of_card_ne_zero (by
    have hh:=K71_rational_card_lower
    omega)
  let S:=Submodule.span F ({u,v}:Set (H1 R71))
  by_contra hn
  push Not at hn
  let f:mod3 (A E0)→S := fun x => ⟨K71RationalKummer x,hn x⟩
  have hf:Function.Injective f := by
    intro x y he
    exact K71RationalKummer_injective (congrArg Subtype.val he)
  let sf:(F×F)→S := fun t =>
    ⟨t.1 • u + t.2 • v,
      Submodule.mem_span_pair.mpr ⟨t.1,t.2,rfl⟩⟩
  have hsurj:Function.Surjective sf := by
    intro w
    obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp w.property
    exact ⟨(a,b),Subtype.ext he⟩
  haveI : Finite S := Finite.of_surjective sf hsurj
  have hl : Nat.card (mod3 (A E0))≤Nat.card S :=
    Nat.card_le_card_of_injective f hf
  have hr : Nat.card S≤Nat.card (F×F) :=
    Nat.card_le_card_of_surjective sf hsurj
  change Nat.card S ≤ Nat.card (ZMod 3 × ZMod 3) at hr
  rw [Nat.card_prod,Nat.card_zmod] at hr
  norm_num at hr
  have h27 := K71_rational_card_lower
  omega

/-- Genuine original analytic first moment zero under a MUCH WEAKER
hypothesis than the full rank-one GZK output: nonzero first moment
may force actual E2605 K71 Selmer/Kummer classes into ANY span of
TWO cohomology classes. This alone contradicts actual rank three. -/
theorem true_E2605_first_moment_zero_of_ONLY_rank_two_global_control
  (h2 : FearlessExplicitClose.H 1≠0 →
       ∃ u v:H1 R71,
         ∀ x:mod3 (A E0), K71RationalKummer x∈
           Submodule.span F ({u,v}:Set (H1 R71))) :
  FearlessExplicitClose.H 1=0 := by
  by_contra hn
  obtain ⟨u,v,h⟩:=h2 hn
  obtain ⟨x,hx⟩:=true_E2605_K71_rational_Kummer_image_not_two_generated u v
  exact hx (h x)

/-- This actual E2605 WeakBSD implication needs only a 2-dimensional
cohomological bound, not a fully formalized rank-one GZK. The hard
new arithmetic hypothesis is clear and is explicitly NOT discharged. -/
theorem true_E2605_weakBSD_of_ONLY_rank_two_global_control
  (h2 : FearlessExplicitClose.H 1≠0 →
       ∃ u v:H1 R71,
         ∀ x:mod3 (A E0), K71RationalKummer x∈
           Submodule.span F ({u,v}:Set (H1 R71))) :
  WeierstrassCurve.Affine.NumberField.WeakBSD E0 := by
  exact GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.mpr
    (true_E2605_first_moment_zero_of_ONLY_rank_two_global_control h2)

#print axioms true_E2605_K71_rational_Kummer_image_not_two_generated
#print axioms true_E2605_first_moment_zero_of_ONLY_rank_two_global_control
#print axioms true_E2605_weakBSD_of_ONLY_rank_two_global_control
end MorningKummerClose
