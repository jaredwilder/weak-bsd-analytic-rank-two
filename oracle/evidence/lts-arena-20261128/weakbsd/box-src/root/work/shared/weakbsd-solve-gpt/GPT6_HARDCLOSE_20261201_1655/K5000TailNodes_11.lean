import TailBlock5000Core
import RealNodePair_036
import RealNodePair_037
import RealNodePair_038
import RealNodePair_039
import RealNodePair_040
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 293;
rational bracket qHigh/S, block b=14260, inv denominator d=8. -/
theorem certified_tail_node_293 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 293)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((86836848125668380806222464833303383:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 293) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_293).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (14260:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (8:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((14260:ℝ)/1000000000000)^39 *
        (5001*(8:ℝ)+(8:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 14260 8
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 293)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_293

/-- Real CM Fourier tail at original node 297;
rational bracket qHigh/S, block b=3217, inv denominator d=8. -/
theorem certified_tail_node_297 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 297)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((85832407524213825195575479583222904:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 297) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_297).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (3217:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (8:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((3217:ℝ)/1000000000000)^39 *
        (5001*(8:ℝ)+(8:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 3217 8
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 297)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_297

/-- Real CM Fourier tail at original node 301;
rational bracket qHigh/S, block b=642, inv denominator d=7. -/
theorem certified_tail_node_301 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 301)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((84758258954077000638944353131774404:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 301) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_301).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (642:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (7:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((642:ℝ)/1000000000000)^39 *
        (5001*(7:ℝ)+(7:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 642 7
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 301)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_301

/-- Real CM Fourier tail at original node 306;
rational bracket qHigh/S, block b=71, inv denominator d=6. -/
theorem certified_tail_node_306 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 306)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((83311922215916123187705326865855017:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 306) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_306).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (71:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (6:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((71:ℝ)/1000000000000)^39 *
        (5001*(6:ℝ)+(6:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 71 6
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 306)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_306

/-- Real CM Fourier tail at original node 311;
rational bracket qHigh/S, block b=7, inv denominator d=6. -/
theorem certified_tail_node_311 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 311)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((81743700068755910549840028649181153:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 311) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_311).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (7:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (6:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((7:ℝ)/1000000000000)^39 *
        (5001*(6:ℝ)+(6:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 7 6
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 311)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_311

/-- Real CM Fourier tail at original node 316;
rational bracket qHigh/S, block b=1, inv denominator d=6. -/
theorem certified_tail_node_316 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 316)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((80046521545588455608868443667247256:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 316) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_316).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (6:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(6:ℝ)+(6:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 6
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 316)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_316

/-- Real CM Fourier tail at original node 321;
rational bracket qHigh/S, block b=1, inv denominator d=5. -/
theorem certified_tail_node_321 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 321)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((78213598972278823841668359263048625:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 321) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_321).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (5:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(5:ℝ)+(5:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 5
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 321)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_321

/-- Real CM Fourier tail at original node 326;
rational bracket qHigh/S, block b=1, inv denominator d=5. -/
theorem certified_tail_node_326 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 326)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((76238615914074547627500058584061074:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 326) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_326).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (5:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(5:ℝ)+(5:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 5
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 326)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_326
end GPT6HardClose
