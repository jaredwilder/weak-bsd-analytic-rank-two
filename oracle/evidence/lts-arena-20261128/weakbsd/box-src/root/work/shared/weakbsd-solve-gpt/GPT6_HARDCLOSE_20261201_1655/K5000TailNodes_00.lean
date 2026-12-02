import TailBlock5000Core
import RealNodePair_000
import RealNodePair_001
import RealNodePair_002
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 0;
rational bracket qHigh/S, block b=946885900379, inv denominator d=2346. -/
theorem certified_tail_node_000 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 0)) 5001 ≤
     (1230828765445514626239809126309175075202489:ℝ)/(FearlessGridWitness.S:ℝ) := by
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
      (1230828765445514626239809126309175075202489:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 946885900379 2346
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 0)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_000

/-- Real CM Fourier tail at original node 5;
rational bracket qHigh/S, block b=941522471954, inv denominator d=2125. -/
theorem certified_tail_node_005 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 5)) 5001 ≤
     (866468773297400195855181753071871029810371:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99952935248521210207442403409904735:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 5) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_005).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (941522471954:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2125:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((941522471954:ℝ)/1000000000000)^39 *
        (5001*(2125:ℝ)+(2125:ℝ)^2) ≤
      (866468773297400195855181753071871029810371:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 941522471954 2125
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 5)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_005

/-- Real CM Fourier tail at original node 8;
rational bracket qHigh/S, block b=938056331166, inv denominator d=2003. -/
theorem certified_tail_node_008 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 8)) 5001 ≤
     (695194257920446174675125639116170623789572:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99950055228718366804710099588110525:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 8) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_008).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (938056331166:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (2003:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((938056331166:ℝ)/1000000000000)^39 *
        (5001*(2003:ℝ)+(2003:ℝ)^2) ≤
      (695194257920446174675125639116170623789572:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 938056331166 2003
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 8)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_008

/-- Real CM Fourier tail at original node 10;
rational bracket qHigh/S, block b=935636094124, inv denominator d=1925. -/
theorem certified_tail_node_010 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 10)) 5001 ≤
     (597360078484011876368814142497179350399942:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99948037984284310344069495069114192:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 10) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_010).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (935636094124:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1925:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((935636094124:ℝ)/1000000000000)^39 *
        (5001*(1925:ℝ)+(1925:ℝ)^2) ≤
      (597360078484011876368814142497179350399942:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 935636094124 1925
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 10)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_010

/-- Real CM Fourier tail at original node 12;
rational bracket qHigh/S, block b=933124707124, inv denominator d=1850. -/
theorem certified_tail_node_012 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 12)) 5001 ≤
     (511357709400526820020108763844361476049117:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99945939286388629474923169548903610:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 12) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_012).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (933124707124:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1850:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((933124707124:ℝ)/1000000000000)^39 *
        (5001*(1850:ℝ)+(1850:ℝ)^2) ≤
      (511357709400526820020108763844361476049117:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 933124707124 1850
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 12)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_012

/-- Real CM Fourier tail at original node 14;
rational bracket qHigh/S, block b=930519014769, inv denominator d=1778. -/
theorem certified_tail_node_014 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 14)) 5001 ≤
     (436047173929972425636267807471813441671207:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99943755847872674958674524474572162:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 14) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_014).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (930519014769:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1778:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((930519014769:ℝ)/1000000000000)^39 *
        (5001*(1778:ℝ)+(1778:ℝ)^2) ≤
      (436047173929972425636267807471813441671207:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 930519014769 1778
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 14)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_014

/-- Real CM Fourier tail at original node 16;
rational bracket qHigh/S, block b=927815775263, inv denominator d=1709. -/
theorem certified_tail_node_016 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 16)) 5001 ≤
     (370360085604925556307956958260677016099774:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99941484249070021610989730554637998:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 16) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_016).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (927815775263:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1709:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((927815775263:ℝ)/1000000000000)^39 *
        (5001*(1709:ℝ)+(1709:ℝ)^2) ≤
      (370360085604925556307956958260677016099774:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 927815775263 1709
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 16)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_016

/-- Real CM Fourier tail at original node 18;
rational bracket qHigh/S, block b=925011660013, inv denominator d=1643. -/
theorem certified_tail_node_018 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 18)) 5001 ≤
     (313299366823181579554754609578424240564476:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99939120932477326874854833215101327:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 18) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_018).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (925011660013:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1643:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((925011660013:ℝ)/1000000000000)^39 *
        (5001*(1643:ℝ)+(1643:ℝ)^2) ≤
      (313299366823181579554754609578424240564476:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 925011660013 1643
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 18)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_018
end GPT6HardClose
