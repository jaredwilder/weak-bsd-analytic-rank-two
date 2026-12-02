import TailBlock5000Core
import RealNodePair_050
import RealNodePair_051
import RealNodePair_052
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 400;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_400 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 400)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((30896272024871607461291018823664045:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 400) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_400).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(2:ℝ)+(2:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 2
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 400)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_400

/-- Real CM Fourier tail at original node 403;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_403 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 403)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((28753071978706177644038538486553318:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 403) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_403).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(2:ℝ)+(2:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 2
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 403)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_403

/-- Real CM Fourier tail at original node 406;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_406 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 406)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((26641053654756589486013333414519793:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 406) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_406).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(2:ℝ)+(2:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 2
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 406)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_406

/-- Real CM Fourier tail at original node 409;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_409 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 409)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((24569173496562040855521328120603560:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 409) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_409).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(2:ℝ)+(2:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 2
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 409)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_409

/-- Real CM Fourier tail at original node 412;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_412 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 412)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((22546418902013460834543626960610377:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 412) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_412).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(2:ℝ)+(2:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 2
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 412)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_412

/-- Real CM Fourier tail at original node 415;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_415 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 415)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((20581676310646939981331071573008106:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 415) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_415).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(2:ℝ)+(2:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 2
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 415)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_415

/-- Real CM Fourier tail at original node 418;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_418 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 418)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((18683587621458232364955673936102914:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 418) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_418).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(2:ℝ)+(2:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 2
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 418)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_418

/-- Real CM Fourier tail at original node 421;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_421 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 421)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((16860397662388936775425961001574411:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 421) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_421).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(2:ℝ)+(2:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 2
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 421)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_421
end GPT6HardClose
