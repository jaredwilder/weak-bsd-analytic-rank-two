import TailBlock5000Core
import RealNodePair_002
import RealNodePair_003
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 20;
rational bracket qHigh/S, block b=922103253440, inv denominator d=1579. -/
theorem certified_tail_node_020 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 20)) 5001 ≤
     (263731432184022886384667846485566955521787:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99936662197211882717811684115663658:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 20) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_020).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (922103253440:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1579:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((922103253440:ℝ)/1000000000000)^39 *
        (5001*(1579:ℝ)+(1579:ℝ)^2) ≤
      (263731432184022886384667846485566955521787:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 922103253440 1579
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 20)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_020

/-- Real CM Fourier tail at original node 21;
rational bracket qHigh/S, block b=920608849758, inv denominator d=1548. -/
theorem certified_tail_node_021 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 21)) 5001 ≤
     (241561583985722821766729807724244864855472:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99935395850431890714946095695612427:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 21) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_021).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (920608849758:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1548:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((920608849758:ℝ)/1000000000000)^39 *
        (5001*(1548:ℝ)+(1548:ℝ)^2) ≤
      (241561583985722821766729807724244864855472:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 920608849758 1548
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 21)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_021

/-- Real CM Fourier tail at original node 22;
rational bracket qHigh/S, block b=919087053018, inv denominator d=1518. -/
theorem certified_tail_node_022 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 22)) 5001 ≤
     (221061589291515191551047579706790335193554:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99934104193247407107598338999031506:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 22) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_022).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (919087053018:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1518:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((919087053018:ℝ)/1000000000000)^39 *
        (5001*(1518:ℝ)+(1518:ℝ)^2) ≤
      (221061589291515191551047579706790335193554:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 919087053018 1518
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 22)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_022

/-- Real CM Fourier tail at original node 23;
rational bracket qHigh/S, block b=917537411865, inv denominator d=1488. -/
theorem certified_tail_node_023 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 23)) 5001 ≤
     (201957239807872447518115247170953590675386:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99932786720117976512068311291177205:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 23) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_023).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (917537411865:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1488:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((917537411865:ℝ)/1000000000000)^39 *
        (5001*(1488:ℝ)+(1488:ℝ)^2) ≤
      (201957239807872447518115247170953590675386:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 917537411865 1488
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 23)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_023

/-- Real CM Fourier tail at original node 24;
rational bracket qHigh/S, block b=915959469561, inv denominator d=1459. -/
theorem certified_tail_node_024 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 24)) 5001 ≤
     (184337239867098336606073832937824530876416:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99931442915419293263749900490427960:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 24) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_024).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (915959469561:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1459:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((915959469561:ℝ)/1000000000000)^39 *
        (5001*(1459:ℝ)+(1459:ℝ)^2) ≤
      (184337239867098336606073832937824530876416:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 915959469561 1459
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 24)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_024

/-- Real CM Fourier tail at original node 25;
rational bracket qHigh/S, block b=914352764012, inv denominator d=1431. -/
theorem certified_tail_node_025 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 25)) 5001 ≤
     (168102596051131346199270049511208106340187:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99930072253242612715636587984160629:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 25) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_025).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (914352764012:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1431:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((914352764012:ℝ)/1000000000000)^39 *
        (5001*(1431:ℝ)+(1431:ℝ)^2) ≤
      (168102596051131346199270049511208106340187:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 914352764012 1431
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 25)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_025

/-- Real CM Fourier tail at original node 26;
rational bracket qHigh/S, block b=912716827791, inv denominator d=1403. -/
theorem certified_tail_node_026 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 26)) 5001 ≤
     (153026447128694431993382066292650956590430:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99928674197190194679350390626495912:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 26) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_026).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (912716827791:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1403:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((912716827791:ℝ)/1000000000000)^39 *
        (5001*(1403:ℝ)+(1403:ℝ)^2) ≤
      (153026447128694431993382066292650956590430:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 912716827791 1403
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 26)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_026

/-- Real CM Fourier tail at original node 27;
rational bracket qHigh/S, block b=911051188179, inv denominator d=1375. -/
theorem certified_tail_node_027 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 27)) 5001 ≤
     (139049884507131974712019569479501144351183:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99927248200166701422657553623538561:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 27) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_027).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (911051188179:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1375:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((911051188179:ℝ)/1000000000000)^39 *
        (5001*(1375:ℝ)+(1375:ℝ)^2) ≤
      (139049884507131974712019569479501144351183:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 911051188179 1375
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 27)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_027
end GPT6HardClose
