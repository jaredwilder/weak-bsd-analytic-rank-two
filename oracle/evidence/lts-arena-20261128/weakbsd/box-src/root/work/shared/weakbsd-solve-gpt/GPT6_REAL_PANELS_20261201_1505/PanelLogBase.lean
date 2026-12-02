import E2605OriginalWitnessReduction
/-! True original-row logarithm inequalities, with the original
FearlessGridWitness integer d/l/u records and original nodes.
Each certificate is instantiated from separately kernel-checked real logs.
-/
namespace GPT6RealPanelLog
open GPT6WitnessBridge FearlessGridWitness

def RowLogBounds (i : ℕ) : Prop :=
  ((witnessRow i).l:ℝ)/(FearlessGridWitness.S:ℝ) ≤
     (Real.log (gridNode i))^3 ∧
  (Real.log (gridNode (i+1)))^3 ≤
    ((witnessRow i).u:ℝ)/(FearlessGridWitness.S:ℝ)
end GPT6RealPanelLog
