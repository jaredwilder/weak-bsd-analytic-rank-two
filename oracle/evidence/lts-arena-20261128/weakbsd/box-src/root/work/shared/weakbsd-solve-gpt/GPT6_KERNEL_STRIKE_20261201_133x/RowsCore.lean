import CellRealSound
import Mathlib
/-!
Full 617-panel fixed-point proof witness: promote the integer total
margin to an exact real inequality, and give a generic sum-dominance
interface consuming each real panel lower bound.
The 31 blocks are independently checked inside Lean in the imported witness.
-/
namespace GPT6Strike
open FearlessGridWitness
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

private theorem s_pos : (0:ℝ) < (FearlessGridWitness.S:ℝ) := by
  norm_num [FearlessGridWitness.S]

private theorem sum_cast_scaled (L : List FearlessGridWitness.Cell) :
  (L.map (fun v => (v.d:ℝ)/(FearlessGridWitness.S:ℝ))).sum =
  (((L.map fun v => v.d).sum : ℤ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [ih]
    ring

/-- The witness's exact 617 integer lower contributions sum to more than
500,000 in *real* units. This is stronger than the +1 needed to defeat
the rigorously bounded far-integral tail. -/
theorem E2605_witness_real_sum_gt_500000 :
    (500000:ℝ) <
      (FearlessGridWitness.rows.map
        (fun v => (v.d:ℝ)/(FearlessGridWitness.S:ℝ))).sum := by
  rw [sum_cast_scaled]
  change (500000:ℝ) < ((FearlessGridWitness.total:ℝ)/(FearlessGridWitness.S:ℝ))
  have h := FearlessGridWitness.head_margin
  have hR : (FearlessGridWitness.S:ℝ)*500000 < (FearlessGridWitness.total:ℝ) := by
    exact_mod_cast h
  have hS : (0:ℝ) < (FearlessGridWitness.S:ℝ) := s_pos
  apply (lt_div_iff₀ hS).mpr
  simpa only [mul_comm] using hR

/-- Any independently verified real panel bounds dominating the witness
contributions imply a strictly positive finite grid sum, with no numerical
oracle or unproved integer arithmetic. -/
theorem E2605_witness_real_dominance (g : FearlessGridWitness.Cell → ℝ)
    (h : ∀ v ∈ FearlessGridWitness.rows,
      (v.d:ℝ)/(FearlessGridWitness.S:ℝ) ≤ g v) :
    1 < (FearlessGridWitness.rows.map g).sum := by
  have hle := List.sum_le_sum h
  have hsum := E2605_witness_real_sum_gt_500000
  linarith

#print axioms E2605_witness_real_sum_gt_500000
#print axioms E2605_witness_real_dominance
end GPT6Strike
