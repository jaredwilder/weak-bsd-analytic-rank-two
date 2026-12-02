import CMGrid383
import E2605FastOneDimAllCoefficients
import E2605SupportedBSDClose
/-!
STRONGEST CURRENT ACTUAL CM RANK-THREE E2605 KERNEL REDUCTION:
383 ORIGINAL signed panels, fully verified 618 real exp/log node
certificates and original row arithmetic, actual elliptic coefficients
replaced by the independently kernel-proved 1-dimensional O(sqrt n)
CM integer sum, nonnegative ENTIRE infinite far tail from first
17 actual coefficients. No modification of original rows or target.

ONLY explicit open premises:
  (a) published classical rank-one => algebraic rank-one GZK
      not yet formalized in this pinned Lean environment,
  (b) 383 concrete TRUE supported signed Fourier lower inequalities
      over fast integer sqrt-radius CM coefficient formula.
No unconditional BSD or LeftToSolve claim.
-/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6CloseRankThree GPT6CloseActualEuler
open GPT6SignedBridge GPT6RealPanelLog GPT6CM
open FearlessGridWitness FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E2605_weakBSD_of_383_original_1D_sqrt_CM_comparisons
    (hGZK : PublishedGZK2605)
    (hSigned : ∀ i < 383,
      (((witnessRow i).p-(witnessRow i).n:ℤ):ℝ) /
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C
              (gridNode (i+1)))^n) -
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C
              (gridNode i))^n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply E2605_of_383_original_real_panels hGZK
  intro i hi
  have hi617 : i < 617 := by omega
  apply GPT6RealPanelLog.original_panel_of_supported_signed_bound_with_log
      i hi617 (GPT6RealPanelLog.all_original_617_real_log_panels i hi617)
  have hpos : (∑ n ∈ eligible 100000,
      GPT6SignedBridge.posPart a n *
       (FearlessSeriesBracket.q FearlessExplicit2605.C
          (gridNode (i+1)))^n) =
      (∑ n ∈ eligible 100000,
      GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
       (FearlessSeriesBracket.q FearlessExplicit2605.C
          (gridNode (i+1)))^n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hh : n ∈ selected 100000 := (Finset.mem_filter.mp hn).1
    have hCoeff := GPT6FastE2605.actual_100000_euler_coefficient_equals_1D_sqrt_certificate n hh
    simp only [GPT6SignedBridge.posPart, GPT6SignedBridge.negPart, hCoeff]
  have hneg : (∑ n ∈ eligible 100000,
      GPT6SignedBridge.negPart a n *
       (FearlessSeriesBracket.q FearlessExplicit2605.C
          (gridNode i))^n) =
      (∑ n ∈ eligible 100000,
      GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
       (FearlessSeriesBracket.q FearlessExplicit2605.C
          (gridNode i))^n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hh : n ∈ selected 100000 := (Finset.mem_filter.mp hn).1
    have hCoeff := GPT6FastE2605.actual_100000_euler_coefficient_equals_1D_sqrt_certificate n hh
    simp only [GPT6SignedBridge.posPart, GPT6SignedBridge.negPart, hCoeff]
  rw [hpos,hneg]
  exact hSigned i hi

#print axioms E2605_weakBSD_of_383_original_1D_sqrt_CM_comparisons
end GPT6ShortGrid
