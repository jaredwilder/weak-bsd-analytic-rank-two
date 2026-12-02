import GridRowsCorrespondence
import E2605FiniteReduction
import Mathlib
/-!
SOLVE campaign: reduce the genuine rank-three E2605 formal BSD proof
directly to the remaining per-cell Fourier/exp p,n bound on the ORIGINAL
617 numeric witness, plus explicitly unformalized classical GZK.
ALL partition monotonicity, first/last node, positive huge integer
margin, remote integral, and Fourier truncation tail are discharged.
No numeric or GZK proposition is asserted without the premises.
-/
namespace GPT6WitnessBridge
open FearlessGridWitness GPT6Strike GPT6CloseRankThree
open FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def witnessRow (i : ℕ) : FearlessGridWitness.Cell :=
  FearlessGridWitness.rows.getD i ⟨0,0,0,0,0,0,0⟩

noncomputable def witnessLower (i:ℕ) : ℝ :=
  ((witnessRow i).d:ℝ)/(FearlessGridWitness.S:ℝ)

private theorem witness_int_sum :
    (∑ i ∈ Finset.range 617, (witnessRow i).d) =
      FearlessGridWitness.total := by decide

private theorem witness_real_sum :
    (∑ i ∈ Finset.range 617, witnessLower i) =
      (FearlessGridWitness.total:ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hsum : (∑ i ∈ Finset.range 617, ((witnessRow i).d:ℝ)) =
      (FearlessGridWitness.total:ℝ) := by
    exact_mod_cast witness_int_sum
  simp only [witnessLower]
  rw [← Finset.sum_div]
  rw [hsum]

theorem E2605_BSD_of_original_617_real_panels
    (hGZK : PublishedGZK2605)
    (hCell : ∀ i < 617, witnessLower i ≤
       GPT6CloseRankThree.panelLower
         GPT6CloseActualEuler.a
         (GPT6CloseActualEuler.selected 100000)
         (gridNode i) (gridNode (i+1)) (1/10000)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply GPT6Strike.E2605_BSD_of_finite_cells_only
      hGZK gridNode witnessLower 617
      gridNode_monotone gridNode_start gridNode_end hCell
  have hh : FearlessGridWitness.S * 500000 < FearlessGridWitness.total :=
    FearlessGridWitness.head_margin
  have hhr : (FearlessGridWitness.S:ℝ) * 500000 <
      (FearlessGridWitness.total:ℝ) := by exact_mod_cast hh
  have hs : (0:ℝ)<(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  rw [witness_real_sum]
  apply (lt_div_iff₀ hs).mpr
  linarith

#print axioms E2605_BSD_of_original_617_real_panels
end GPT6WitnessBridge
