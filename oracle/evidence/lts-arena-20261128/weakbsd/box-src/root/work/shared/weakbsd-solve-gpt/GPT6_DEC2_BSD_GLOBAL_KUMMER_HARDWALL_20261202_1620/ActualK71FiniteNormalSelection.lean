import ActualRationalContinuousCocycles
import CM71Selection
import Mathlib
/-!
CERTIFIED nontrivial finite-level Galois class-selection data produced
from the ACTUAL rational Mordell–Weil points of rank-3 E2605.
No assumed 'independent classes', no assumed local constancy, and
no assumed existence of a nonzero test linear functional.
Only arithmetic Frobenius realization, local Tate/global Selmer relation,
and Gross–Zagier seed remain outside this theorem.
-/
namespace MorningKummerClose
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull CrossCloseDescent
open groupCohomology CrossCloseSah
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Actual 9-element E2605[3] admits a nonzero linear coordinate over
F3. Proven from its true residual point count, not abstract assumption. -/
theorem true_E2605_K71_exists_nonzero_residual_functional :
  ∃ l:T71→ₗ[F] F, l≠0 := by
  haveI : Finite T71 := Nat.finite_of_card_ne_zero (by
    rw [K71_residual_card]
    norm_num)
  have he : ∃ P:T71,P≠0 := by
    by_contra hn
    push Not at hn
    have hi : Function.Injective (fun (_:T71) => (():Unit)) := by
      intro x y _
      exact (hn x).trans (hn y).symm
    have hb := Nat.card_le_card_of_injective (fun (_:T71) => (():Unit)) hi
    rw [K71_residual_card] at hb
    norm_num at hb
  obtain ⟨P,hP⟩:=he
  let b := Module.Free.chooseBasis F T71
  obtain ⟨i,hi⟩ : ∃ i,b.repr P i≠0 := by
    by_contra hn
    push Not at hn
    have hh : b.repr P=0 := by
      ext i
      simpa using hn i
    exact hP (b.repr.injective (by simpa using hh))
  let l:T71→ₗ[F] F := b.coord i
  refine ⟨l,?_⟩
  intro hz
  have hh:=LinearMap.congr_fun hz P
  exact hi (by simpa [l] using hh)

/-- The actual E2605 rational MW rank-three produces a finite-normal
K71 extension and a genuine residual Galois coset separating TWO
independent rational Kummer classes at prescribed evaluations 1 and 0.
NO arbitrary cohomology class hypothesis remains in the statement.
This does NOT say the selected coset contains arithmetic Frobenius. -/
theorem true_E2605_K71_finite_normal_SEED_TEST_from_rational_points :
  ∃ c d:C71,
    (H1π R71).hom c≠0 ∧
    (H1π R71).hom d∉Submodule.span F ({(H1π R71).hom c}:Set (H1 R71)) ∧
    ∃ l:T71→ₗ[F] F, l≠0 ∧
    ∃ E:IntermediateField K71 L71,FiniteDimensional K71 E ∧ Normal K71 E ∧
      ∃ n:G71, n∈actionKernel G71 T71 ∧
        ∀ q:G71, q∈E.fixingSubgroup →
        n*q∈actionKernel G71 T71 ∧
        l ((c:G71→T71) (n*q))=1 ∧
        l ((d:G71→T71) (n*q))=0 := by
  obtain ⟨c,d,hc,hd,hcc,hdd⟩:=
    true_E2605_K71_two_locally_constant_independent_cocycles
  obtain ⟨l,hl⟩:=true_E2605_K71_exists_nonzero_residual_functional
  obtain ⟨E,hfin,hnorm,n,hn,hsel⟩:=
    K71_seed_test_finite_coset c d hc hd hcc hdd l hl (1:G71)
  refine ⟨c,d,hc,hd,l,hl,E,hfin,hnorm,n,hn,?_⟩
  intro q hq
  simpa only [one_mul] using hsel q hq

#print axioms true_E2605_K71_exists_nonzero_residual_functional
#print axioms true_E2605_K71_finite_normal_SEED_TEST_from_rational_points
end
end MorningKummerClose
