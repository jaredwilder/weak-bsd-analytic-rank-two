import TailBlock5000Core
import RealNodePair_009
import RealNodePair_010
import RealNodePair_011
import RealNodePair_012
import RealNodePair_013
import RealNodePair_014
import RealNodePair_015
import RealNodePair_016
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 78;
rational bracket qHigh/S, block b=774333314376, inv denominator d=501. -/
theorem certified_tail_node_078 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 78)) 5001 ≤
     (77037005990763735734987032349800323807:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99800392559770810745401163461320933:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 78) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_078).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (774333314376:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (501:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((774333314376:ℝ)/1000000000000)^39 *
        (5001*(501:ℝ)+(501:ℝ)^2) ≤
      (77037005990763735734987032349800323807:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 774333314376 501
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 78)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_078

/-- Real CM Fourier tail at original node 83;
rational bracket qHigh/S, block b=753993280826, inv denominator d=454. -/
theorem certified_tail_node_083 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 83)) 5001 ≤
     (24509441226853617205248937626265046137:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99779640163317398725388484503609940:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 83) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_083).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (753993280826:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (454:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((753993280826:ℝ)/1000000000000)^39 *
        (5001*(454:ℝ)+(454:ℝ)^2) ≤
      (24509441226853617205248937626265046137:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 753993280826 454
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 83)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_083

/-- Real CM Fourier tail at original node 90;
rational bracket qHigh/S, block b=722992474695, inv denominator d=396. -/
theorem certified_tail_node_090 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 90)) 5001 ≤
     (4113544076145317940800689080041069438:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99746917307080296254530749196716052:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 90) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_090).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (722992474695:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (396:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((722992474695:ℝ)/1000000000000)^39 *
        (5001*(396:ℝ)+(396:ℝ)^2) ≤
      (4113544076145317940800689080041069438:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 722992474695 396
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 90)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_090

/-- Real CM Fourier tail at original node 98;
rational bracket qHigh/S, block b=683837272488, inv denominator d=338. -/
theorem certified_tail_node_098 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 98)) 5001 ≤
     (395991473423845627340261819016047281:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99703537745293498222383951976830526:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 98) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_098).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (683837272488:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (338:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((683837272488:ℝ)/1000000000000)^39 *
        (5001*(338:ℝ)+(338:ℝ)^2) ≤
      (395991473423845627340261819016047281:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 683837272488 338
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 98)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_098

/-- Real CM Fourier tail at original node 107;
rational bracket qHigh/S, block b=634970106658, inv denominator d=283. -/
theorem certified_tail_node_107 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 107)) 5001 ≤
     (18208677802075634414155433297030655:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99645802703360993099221295733878146:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 107) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_107).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (634970106658:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (283:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((634970106658:ℝ)/1000000000000)^39 *
        (5001*(283:ℝ)+(283:ℝ)^2) ≤
      (18208677802075634414155433297030655:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 634970106658 283
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 107)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_107

/-- Real CM Fourier tail at original node 115;
rational bracket qHigh/S, block b=587346019755, inv denominator d=242. -/
theorem certified_tail_node_115 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 115)) 5001 ≤
     (738607384440925586403950195521174:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99585127700496392009580302255342778:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 115) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_115).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (587346019755:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (242:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((587346019755:ℝ)/1000000000000)^39 *
        (5001*(242:ℝ)+(242:ℝ)^2) ≤
      (738607384440925586403950195521174:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 587346019755 242
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 115)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_115

/-- Real CM Fourier tail at original node 123;
rational bracket qHigh/S, block b=536071257466, inv denominator d=206. -/
theorem certified_tail_node_123 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 123)) 5001 ≤
     (17712685739422009410069152690451:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99514084265355314200050438611730794:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 123) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_123).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (536071257466:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (206:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((536071257466:ℝ)/1000000000000)^39 *
        (5001*(206:ℝ)+(206:ℝ)^2) ≤
      (17712685739422009410069152690451:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 536071257466 206
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 123)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_123

/-- Real CM Fourier tail at original node 130;
rational bracket qHigh/S, block b=488609371231, inv denominator d=180. -/
theorem certified_tail_node_130 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 130)) 5001 ≤
     (414330824697307772323854709769:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99442037471876595566151161859963960:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 130) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_130).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (488609371231:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (180:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((488609371231:ℝ)/1000000000000)^39 *
        (5001*(180:ℝ)+(180:ℝ)^2) ≤
      (414330824697307772323854709769:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 488609371231 180
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 130)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_130
end GPT6HardClose
