import TailBlock5000Core
import RealNodePair_041
import RealNodePair_042
import RealNodePair_043
import RealNodePair_044
import RealNodePair_045
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 331;
rational bracket qHigh/S, block b=1, inv denominator d=4. -/
theorem certified_tail_node_331 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 331)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((74115950558658037619992020357416462:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 331) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_331).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (4:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(4:ℝ)+(4:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 4
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 331)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_331

/-- Real CM Fourier tail at original node 336;
rational bracket qHigh/S, block b=1, inv denominator d=4. -/
theorem certified_tail_node_336 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 336)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((71840936724875138021726198481002836:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 336) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_336).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (4:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(4:ℝ)+(4:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 4
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 336)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_336

/-- Real CM Fourier tail at original node 341;
rational bracket qHigh/S, block b=1, inv denominator d=4. -/
theorem certified_tail_node_341 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 341)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((69410163496583965566450328440918586:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 341) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_341).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (4:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(4:ℝ)+(4:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 4
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 341)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_341

/-- Real CM Fourier tail at original node 346;
rational bracket qHigh/S, block b=1, inv denominator d=4. -/
theorem certified_tail_node_346 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 346)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((66821812722513661175371852232131305:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 346) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_346).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (4:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(4:ℝ)+(4:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 4
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 346)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_346

/-- Real CM Fourier tail at original node 351;
rational bracket qHigh/S, block b=1, inv denominator d=3. -/
theorem certified_tail_node_351 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 351)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((64076031174840366824588995663029766:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 351) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_351).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (3:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(3:ℝ)+(3:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 3
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 351)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_351

/-- Real CM Fourier tail at original node 356;
rational bracket qHigh/S, block b=1, inv denominator d=3. -/
theorem certified_tail_node_356 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 356)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((61175330909024389665266001043914875:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 356) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_356).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (3:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(3:ℝ)+(3:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 3
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 356)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_356

/-- Real CM Fourier tail at original node 361;
rational bracket qHigh/S, block b=1, inv denominator d=3. -/
theorem certified_tail_node_361 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 361)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((58125007231001098560510137547054601:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 361) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_361).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (3:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(3:ℝ)+(3:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 3
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 361)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_361

/-- Real CM Fourier tail at original node 366;
rational bracket qHigh/S, block b=1, inv denominator d=3. -/
theorem certified_tail_node_366 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 366)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((54933558627196672459376290847049707:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 366) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_366).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (3:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1:ℝ)/1000000000000)^39 *
        (5001*(3:ℝ)+(3:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1 3
    hr0 hr1 (by simpa only [Nat.cast_one] using hBlock)
       (by simpa only [Nat.cast_ofNat] using hInv)
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 366)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_366
end GPT6HardClose
