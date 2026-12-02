import TailBlock5000Core
import RealNodePair_032
import RealNodePair_033
import RealNodePair_034
import RealNodePair_035
import RealNodePair_036
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 261;
rational bracket qHigh/S, block b=68661620, inv denominator d=14. -/
theorem certified_tail_node_261 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 261)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((92784264288531784085357706644615671:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 261) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_261).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (68661620:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (14:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((68661620:ℝ)/1000000000000)^39 *
        (5001*(14:ℝ)+(14:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 68661620 14
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 261)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_261

/-- Real CM Fourier tail at original node 265;
rational bracket qHigh/S, block b=31154831, inv denominator d=13. -/
theorem certified_tail_node_265 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 265)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((92213215679360362716326400804997806:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 265) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_265).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (31154831:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (13:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((31154831:ℝ)/1000000000000)^39 *
        (5001*(13:ℝ)+(13:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 31154831 13
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 265)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_265

/-- Real CM Fourier tail at original node 269;
rational bracket qHigh/S, block b=13244848, inv denominator d=12. -/
theorem certified_tail_node_269 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 269)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((91599054706936941069666557793473504:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 269) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_269).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (13244848:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (12:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((13244848:ℝ)/1000000000000)^39 *
        (5001*(12:ℝ)+(12:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 13244848 12
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 269)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_269

/-- Real CM Fourier tail at original node 273;
rational bracket qHigh/S, block b=5247432, inv denominator d=12. -/
theorem certified_tail_node_273 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 273)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((90938876400226958559481693126343019:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 273) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_273).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (5247432:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (12:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((5247432:ℝ)/1000000000000)^39 *
        (5001*(12:ℝ)+(12:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 5247432 12
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 273)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_273

/-- Real CM Fourier tail at original node 277;
rational bracket qHigh/S, block b=1926197, inv denominator d=11. -/
theorem certified_tail_node_277 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 277)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((90229639677029047465205077568665253:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 277) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_277).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (1926197:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (11:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((1926197:ℝ)/1000000000000)^39 *
        (5001*(11:ℝ)+(11:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 1926197 11
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 277)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_277

/-- Real CM Fourier tail at original node 281;
rational bracket qHigh/S, block b=650993, inv denominator d=10. -/
theorem certified_tail_node_281 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 281)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((89468171809542117550496239308927868:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 281) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_281).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (650993:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (10:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((650993:ℝ)/1000000000000)^39 *
        (5001*(10:ℝ)+(10:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 650993 10
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 281)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_281

/-- Real CM Fourier tail at original node 285;
rational bracket qHigh/S, block b=201195, inv denominator d=9. -/
theorem certified_tail_node_285 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 285)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((88651175434799889823498129959486890:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 285) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_285).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (201195:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (9:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((201195:ℝ)/1000000000000)^39 *
        (5001*(9:ℝ)+(9:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 201195 9
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 285)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_285

/-- Real CM Fourier tail at original node 289;
rational bracket qHigh/S, block b=56445, inv denominator d=9. -/
theorem certified_tail_node_289 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 289)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((87775238567735043584958696397821679:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 289) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_289).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (56445:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (9:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((56445:ℝ)/1000000000000)^39 *
        (5001*(9:ℝ)+(9:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 56445 9
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 289)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_289
end GPT6HardClose
