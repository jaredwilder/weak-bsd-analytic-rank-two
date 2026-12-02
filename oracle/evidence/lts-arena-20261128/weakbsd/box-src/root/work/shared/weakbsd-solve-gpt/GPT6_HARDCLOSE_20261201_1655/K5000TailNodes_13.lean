import TailBlock5000Core
import RealNodePair_046
import RealNodePair_047
import RealNodePair_048
import RealNodePair_049
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 370;
rational bracket qHigh/S, block b=1, inv denominator d=3. -/
theorem certified_tail_node_370 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 370)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((52286791909203764118632551830282576:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 370) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_370).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 370)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_370

/-- Real CM Fourier tail at original node 374;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_374 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 374)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((49565380010169328351501607138434962:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 374) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_374).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 374)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_374

/-- Real CM Fourier tail at original node 378;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_378 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 378)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((46779043838765683231644866986321954:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 378) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_378).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 378)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_378

/-- Real CM Fourier tail at original node 382;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_382 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 382)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((43939282401784325873800187708189727:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 382) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_382).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 382)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_382

/-- Real CM Fourier tail at original node 386;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_386 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 386)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((41059396145192686335400749483365680:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 386) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_386).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 386)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_386

/-- Real CM Fourier tail at original node 390;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_390 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 390)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((38154460767236064852332037505185629:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 390) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_390).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 390)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_390

/-- Real CM Fourier tail at original node 394;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_394 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 394)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((35241241286637713043257195789450117:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 394) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_394).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 394)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_394

/-- Real CM Fourier tail at original node 397;
rational bracket qHigh/S, block b=1, inv denominator d=2. -/
theorem certified_tail_node_397 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 397)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((33061846608901603649244866436768701:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 397) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_397).2.2.2 using 1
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
    (q FearlessExplicit2605.C (gridNode 397)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hRest))

#print axioms certified_tail_node_397
end GPT6HardClose
