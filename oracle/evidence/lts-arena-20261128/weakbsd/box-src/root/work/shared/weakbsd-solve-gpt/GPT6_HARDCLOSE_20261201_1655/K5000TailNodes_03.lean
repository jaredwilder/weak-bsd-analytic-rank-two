import TailBlock5000Core
import RealNodePair_004
import RealNodePair_005
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 36;
rational bracket qHigh/S, block b=894643221365, inv denominator d=1151. -/
theorem certified_tail_node_036 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 36)) 5001 ≤
     (55282548026470233716145079853273735680717:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99913061036077495509750221441763397:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 36) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_036).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (894643221365:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1151:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((894643221365:ℝ)/1000000000000)^39 *
        (5001*(1151:ℝ)+(1151:ℝ)^2) ≤
      (55282548026470233716145079853273735680717:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 894643221365 1151
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 36)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_036

/-- Real CM Fourier tail at original node 37;
rational bracket qHigh/S, block b=892653419912, inv denominator d=1128. -/
theorem certified_tail_node_037 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 37)) 5001 ≤
     (49485962931947453932312200078649798582783:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99911323027973203108123911592656584:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 37) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_037).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (892653419912:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1128:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((892653419912:ℝ)/1000000000000)^39 *
        (5001*(1128:ℝ)+(1128:ℝ)^2) ≤
      (49485962931947453932312200078649798582783:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 892653419912 1128
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 37)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_037

/-- Real CM Fourier tail at original node 38;
rational bracket qHigh/S, block b=890628381588, inv denominator d=1106. -/
theorem certified_tail_node_038 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 38)) 5001 ≤
     (44248544787507826244109585408210156885160:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99909550290852863994750367172991258:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 38) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_038).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (890628381588:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1106:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((890628381588:ℝ)/1000000000000)^39 *
        (5001*(1106:ℝ)+(1106:ℝ)^2) ≤
      (44248544787507826244109585408210156885160:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 890628381588 1106
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 38)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_038

/-- Real CM Fourier tail at original node 39;
rational bracket qHigh/S, block b=888567575085, inv denominator d=1084. -/
theorem certified_tail_node_039 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 39)) 5001 ≤
     (39479269143328507281474307379670920420167:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99907742131393882187778001515470266:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 39) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_039).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (888567575085:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1084:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((888567575085:ℝ)/1000000000000)^39 *
        (5001*(1084:ℝ)+(1084:ℝ)^2) ≤
      (39479269143328507281474307379670920420167:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 888567575085 1084
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 39)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_039

/-- Real CM Fourier tail at original node 40;
rational bracket qHigh/S, block b=886470464841, inv denominator d=1063. -/
theorem certified_tail_node_040 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 40)) 5001 ≤
     (35184408668568327980401539142126592964214:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99905897842457986688374135934960425:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 40) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_040).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (886470464841:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1063:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((886470464841:ℝ)/1000000000000)^39 *
        (5001*(1063:ℝ)+(1063:ℝ)^2) ≤
      (35184408668568327980401539142126592964214:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 886470464841 1063
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 40)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_040

/-- Real CM Fourier tail at original node 41;
rational bracket qHigh/S, block b=884336511178, inv denominator d=1042. -/
theorem certified_tail_node_041 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 41)) 5001 ≤
     (31286446821443149235619897609695946774709:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99904016702816967214524873325746453:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 41) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_041).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (884336511178:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1042:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((884336511178:ℝ)/1000000000000)^39 *
        (5001*(1042:ℝ)+(1042:ℝ)^2) ≤
      (31286446821443149235619897609695946774709:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 884336511178 1042
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 41)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_041

/-- Real CM Fourier tail at original node 42;
rational bracket qHigh/S, block b=882165170447, inv denominator d=1022. -/
theorem certified_tail_node_042 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 42)) 5001 ≤
     (27788261863200579193513406400786494898871:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99902097976873007306880323770863737:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 42) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_042).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (882165170447:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1022:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((882165170447:ℝ)/1000000000000)^39 *
        (5001*(1022:ℝ)+(1022:ℝ)^2) ≤
      (27788261863200579193513406400786494898871:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 882165170447 1022
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 42)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_042

/-- Real CM Fourier tail at original node 43;
rational bracket qHigh/S, block b=879955895183, inv denominator d=1002. -/
theorem certified_tail_node_043 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 43)) 5001 ≤
     (24624227573189653827830102401672210457046:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99900140914373510085389457822624020:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 43) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_043).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (879955895183:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1002:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((879955895183:ℝ)/1000000000000)^39 *
        (5001*(1002:ℝ)+(1002:ℝ)^2) ≤
      (24624227573189653827830102401672210457046:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 879955895183 1002
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 43)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_043
end GPT6HardClose
