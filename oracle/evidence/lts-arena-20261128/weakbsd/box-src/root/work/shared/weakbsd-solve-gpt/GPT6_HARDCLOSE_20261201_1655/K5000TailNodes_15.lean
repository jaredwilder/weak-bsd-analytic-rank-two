import TailBlock5000Core
import RealNodePair_053
import RealNodePair_054
import RealNodePair_055
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 424;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_424 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 424)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((15119796244813737372163435790156446:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 424) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_424).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 424)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_424

/-- Real CM Fourier tail at original node 427;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_427 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 427)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((13468759136404565472521837614504565:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 427) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_427).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 427)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_427

/-- Real CM Fourier tail at original node 430;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_430 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 430)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((11913393021641517691354159362095538:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 430) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_430).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 430)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_430

/-- Real CM Fourier tail at original node 433;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_433 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 433)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((10458790129762735468240469423635317:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 433) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_433).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 433)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_433

/-- Real CM Fourier tail at original node 436;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_436 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 436)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((9108898627315143012659175993317286:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 436) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_436).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 436)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_436

/-- Real CM Fourier tail at original node 439;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_439 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 439)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((7866415026551965223326781027617629:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 439) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_439).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 439)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_439

/-- Real CM Fourier tail at original node 442;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_442 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 442)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((6732704685096775382103217059690342:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 442) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_442).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 442)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_442

/-- Real CM Fourier tail at original node 445;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_445 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 445)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((5707755910830794122030871613980083:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 445) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_445).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 445)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_445
end GPT6HardClose
