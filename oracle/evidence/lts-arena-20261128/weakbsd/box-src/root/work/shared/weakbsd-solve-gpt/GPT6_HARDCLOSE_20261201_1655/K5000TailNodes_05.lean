import TailBlock5000Core
import RealNodePair_007
import RealNodePair_008
import RealNodePair_009
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 57;
rational bracket qHigh/S, block b=844728882959, inv denominator d=760. -/
theorem certified_tail_node_057 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 57)) 5001 ≤
     (3642831867885167929950443772157444407369:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99868259079892157994737045388134918:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 57) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_057).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (844728882959:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (760:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((844728882959:ℝ)/1000000000000)^39 *
        (5001*(760:ℝ)+(760:ℝ)^2) ≤
      (3642831867885167929950443772157444407369:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 844728882959 760
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 57)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_057

/-- Real CM Fourier tail at original node 59;
rational bracket qHigh/S, block b=838989884196, inv denominator d=730. -/
theorem certified_tail_node_059 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 59)) 5001 ≤
     (2668190141418419733573837737074272010721:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99862940395739323694870251083555938:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 59) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_059).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (838989884196:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (730:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((838989884196:ℝ)/1000000000000)^39 *
        (5001*(730:ℝ)+(730:ℝ)^2) ≤
      (2668190141418419733573837737074272010721:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 838989884196 730
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 59)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_059

/-- Real CM Fourier tail at original node 61;
rational bracket qHigh/S, block b=833060410864, inv denominator d=702. -/
theorem certified_tail_node_061 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 61)) 5001 ≤
     (1936310878813352996198016710549848449796:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99857407137400221476603969149950145:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 61) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_061).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (833060410864:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (702:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((833060410864:ℝ)/1000000000000)^39 *
        (5001*(702:ℝ)+(702:ℝ)^2) ≤
      (1936310878813352996198016710549848449796:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 833060410864 702
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 61)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_061

/-- Real CM Fourier tail at original node 63;
rational bracket qHigh/S, block b=826935862200, inv denominator d=675. -/
theorem certified_tail_node_063 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 63)) 5001 ≤
     (1389628296033288757155270797460443563312:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99851650660843202667181687398232383:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 63) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_063).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (826935862200:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (675:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((826935862200:ℝ)/1000000000000)^39 *
        (5001*(675:ℝ)+(675:ℝ)^2) ≤
      (1389628296033288757155270797460443563312:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 826935862200 675
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 63)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_063

/-- Real CM Fourier tail at original node 65;
rational bracket qHigh/S, block b=820611669265, inv denominator d=648. -/
theorem certified_tail_node_065 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 65)) 5001 ≤
     (984164464500857252283234413688253334616:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99845661974856936714680619282879179:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 65) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_065).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (820611669265:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (648:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((820611669265:ℝ)/1000000000000)^39 *
        (5001*(648:ℝ)+(648:ℝ)^2) ≤
      (984164464500857252283234413688253334616:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 820611669265 648
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 65)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_065

/-- Real CM Fourier tail at original node 68;
rational bracket qHigh/S, block b=810741171328, inv denominator d=611. -/
theorem certified_tail_node_068 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 68)) 5001 ≤
     (575065107801821712843134452718007384190:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99836222992897845810133340972073607:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 68) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_068).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (810741171328:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (611:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((810741171328:ℝ)/1000000000000)^39 *
        (5001*(611:ℝ)+(611:ℝ)^2) ≤
      (575065107801821712843134452718007384190:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 810741171328 611
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 68)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_068

/-- Real CM Fourier tail at original node 71;
rational bracket qHigh/S, block b=800396335253, inv denominator d=576. -/
theorem certified_tail_node_071 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 71)) 5001 ≤
     (326492302014699084336449875141323499590:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99826207245647394797840088431747361:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 71) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_071).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (800396335253:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (576:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((800396335253:ℝ)/1000000000000)^39 *
        (5001*(576:ℝ)+(576:ℝ)^2) ≤
      (326492302014699084336449875141323499590:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 800396335253 576
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 71)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_071

/-- Real CM Fourier tail at original node 74;
rational bracket qHigh/S, block b=789562638234, inv denominator d=543. -/
theorem certified_tail_node_074 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 74)) 5001 ≤
     (179825506746083159942277694251199697831:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99815579553469215798931568423269700:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 74) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_074).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (789562638234:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (543:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((789562638234:ℝ)/1000000000000)^39 *
        (5001*(543:ℝ)+(543:ℝ)^2) ≤
      (179825506746083159942277694251199697831:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 789562638234 543
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 74)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_074
end GPT6HardClose
