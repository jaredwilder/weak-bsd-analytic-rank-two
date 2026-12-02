import TailBlock5000Core
import RealNodePair_000
import FearlessGridWitness
/-!
SOLVE K5000 hard-close PILOT. True actual E2605 infinite Fourier tail
at original t=1 is <= exact externally proposed ~12.3 million.
The proposal is not an assumption: each 128th-power, denominator,
and rational bound is proven in Lean, and true q bound is proved from
the original 618-node real exponential certificate.
-/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem certified_tail_node_000 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 0)) 5001 ≤
     (1230828765445514626239809126309175075202489:ℝ)/
       (FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99957371058716215658864876725519763:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 0) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_000).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (946885900379:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2346:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((946885900379:ℝ)/1000000000000)^39 *
        (5001*(2346:ℝ)+(2346:ℝ)^2) ≤
      (1230828765445514626239809126309175075202489:ℝ)/
        (FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 946885900379 2346
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 0)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_000
end GPT6HardClose
