import CocyclePairHom
import ActualK71FiniteNormalSelection
/-! Genuine unconditional pair of independent scalar Kummer cocycles for
the rank-three E2605 rational Mordell–Weil group over Q(sqrt(-71)).
Its restriction to the true residual Galois action kernel is a
SURJECTIVE group hom to F3×F3, not an assumed pair. -/
namespace CrossClosePair
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open MorningKummerClose
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem projectedPairHom_surj_K71
    (c d:C71)
    (hc:(H1π R71).hom c≠0)
    (hd:(H1π R71).hom d∉Submodule.span F
      ({(H1π R71).hom c}:Set (H1 R71)))
    (l:T71→ₗ[F] F) (hl:l≠0) :
    Function.Surjective (projectedPairHom c d l) := by
  intro xy
  let x:F := (Multiplicative.toAdd xy).1
  let y:F := (Multiplicative.toAdd xy).2
  obtain ⟨n,hn,hcn,hdn⟩ :=
    projected_pair_coset_surj c d (K71_pair_independent c d hc hd)
      K71_full_image l hl (1:G71) x y
  refine ⟨⟨n,hn⟩,?_⟩
  apply (Multiplicative.toAdd).injective
  change (l ((c:G71→T71) n),l ((d:G71→T71) n))=xy.toAdd
  simpa only [one_mul] using Prod.ext hcn hdn

theorem actual_E2605_K71_surjective_pair :
    ∃ c d:C71, (H1π R71).hom c≠0 ∧
      (H1π R71).hom d∉Submodule.span F
        ({(H1π R71).hom c}:Set (H1 R71)) ∧
      ∃ l:T71→ₗ[F] F, l≠0 ∧
        Function.Surjective (projectedPairHom c d l) := by
  obtain ⟨c,d,hc,hd,hcc,hdd⟩ :=
    true_E2605_K71_two_locally_constant_independent_cocycles
  obtain ⟨l,hl⟩ := true_E2605_K71_exists_nonzero_residual_functional
  exact ⟨c,d,hc,hd,l,hl,projectedPairHom_surj_K71 c d hc hd l hl⟩

#print axioms projectedPairHom_surj_K71
#print axioms actual_E2605_K71_surjective_pair
end
end CrossClosePair
