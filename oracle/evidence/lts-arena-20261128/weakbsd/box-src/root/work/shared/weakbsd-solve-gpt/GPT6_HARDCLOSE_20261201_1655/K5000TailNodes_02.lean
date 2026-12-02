import TailBlock5000Core
import RealNodePair_003
import RealNodePair_004
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 28;
rational bracket qHigh/S, block b=909355367202, inv denominator d=1348. -/
theorem certified_tail_node_028 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 28)) 5001 ≤
     (126228729988384103791223643318577930126845:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99925793704166471157076067091632756:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 28) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_028).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (909355367202:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1348:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((909355367202:ℝ)/1000000000000)^39 *
        (5001*(1348:ℝ)+(1348:ℝ)^2) ≤
      (126228729988384103791223643318577930126845:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 909355367202 1348
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 28)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_028

/-- Real CM Fourier tail at original node 29;
rational bracket qHigh/S, block b=907628881677, inv denominator d=1322. -/
theorem certified_tail_node_029 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 29)) 5001 ≤
     (114480064455324007504772169406462472966823:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99924310140056586442085961337879493:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 29) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_029).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (907628881677:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1322:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((907628881677:ℝ)/1000000000000)^39 *
        (5001*(1322:ℝ)+(1322:ℝ)^2) ≤
      (114480064455324007504772169406462472966823:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 907628881677 1322
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 29)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_029

/-- Real CM Fourier tail at original node 30;
rational bracket qHigh/S, block b=905871243264, inv denominator d=1296. -/
theorem certified_tail_node_030 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 30)) 5001 ≤
     (103629261374673538763370820590873776659230:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99922796927355655398204015582632228:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 30) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_030).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (905871243264:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1296:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((905871243264:ℝ)/1000000000000)^39 *
        (5001*(1296:ℝ)+(1296:ℝ)^2) ≤
      (103629261374673538763370820590873776659230:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 905871243264 1296
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 30)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_030

/-- Real CM Fourier tail at original node 31;
rational bracket qHigh/S, block b=904081958525, inv denominator d=1270. -/
theorem certified_tail_node_031 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 31)) 5001 ≤
     (93625915792810746061842401720945631470470:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99921253474008222059356793939518207:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 31) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_031).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (904081958525:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1270:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((904081958525:ℝ)/1000000000000)^39 *
        (5001*(1270:ℝ)+(1270:ℝ)^2) ≤
      (93625915792810746061842401720945631470470:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 904081958525 1270
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 31)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_031

/-- Real CM Fourier tail at original node 32;
rational bracket qHigh/S, block b=902260528988, inv denominator d=1246. -/
theorem certified_tail_node_032 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 32)) 5001 ≤
     (84583799827764680735303960559708639755514:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99919679176154720605152937079454218:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 32) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_032).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (902260528988:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1246:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((902260528988:ℝ)/1000000000000)^39 *
        (5001*(1246:ℝ)+(1246:ℝ)^2) ≤
      (84583799827764680735303960559708639755514:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 902260528988 1246
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 32)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_032

/-- Real CM Fourier tail at original node 33;
rational bracket qHigh/S, block b=900406451215, inv denominator d=1221. -/
theorem certified_tail_node_033 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 33)) 5001 ≤
     (76190748780786586261469016820159170074243:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99918073417896886595386975994671112:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 33) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_033).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (900406451215:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1221:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((900406451215:ℝ)/1000000000000)^39 *
        (5001*(1221:ℝ)+(1221:ℝ)^2) ≤
      (76190748780786586261469016820159170074243:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 900406451215 1221
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 33)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_033

/-- Real CM Fourier tail at original node 34;
rational bracket qHigh/S, block b=898519216886, inv denominator d=1197. -/
theorem certified_tail_node_034 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 34)) 5001 ≤
     (68558988219253723720633193338046803659040:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99916435571058536681968762886310009:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 34) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_034).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (898519216886:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1197:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((898519216886:ℝ)/1000000000000)^39 *
        (5001*(1197:ℝ)+(1197:ℝ)^2) ≤
      (68558988219253723720633193338046803659040:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 898519216886 1197
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 34)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_034

/-- Real CM Fourier tail at original node 35;
rational bracket qHigh/S, block b=896598312878, inv denominator d=1174. -/
theorem certified_tail_node_035 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 35)) 5001 ≤
     (61627575835714919313861849200621063920625:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99914764994941626597027818033645221:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 35) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_035).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (896598312878:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (1174:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((896598312878:ℝ)/1000000000000)^39 *
        (5001*(1174:ℝ)+(1174:ℝ)^2) ≤
      (61627575835714919313861849200621063920625:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 896598312878 1174
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 35)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_035
end GPT6HardClose
