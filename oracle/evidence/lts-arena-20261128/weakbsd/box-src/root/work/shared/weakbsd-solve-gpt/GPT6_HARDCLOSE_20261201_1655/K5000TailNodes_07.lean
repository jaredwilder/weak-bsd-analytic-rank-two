import TailBlock5000Core
import RealNodePair_017
import RealNodePair_018
import RealNodePair_019
import RealNodePair_020
import RealNodePair_021
import RealNodePair_022
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 137;
rational bracket qHigh/S, block b=439253133833, inv denominator d=157. -/
theorem certified_tail_node_137 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 137)) 5001 ≤
     (5654733178349700448488738930:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99359342721289943344188506596415809:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 137) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_137).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (439253133833:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (157:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((439253133833:ℝ)/1000000000000)^39 *
        (5001*(157:ℝ)+(157:ℝ)^2) ≤
      (5654733178349700448488738930:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 439253133833 157
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 137)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_137

/-- Real CM Fourier tail at original node 144;
rational bracket qHigh/S, block b=388679549185, inv denominator d=136. -/
theorem certified_tail_node_144 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 144)) 5001 ≤
     (41350012729316688156359507:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99264437308266178990596418435982376:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 144) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_144).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (388679549185:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (136:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((388679549185:ℝ)/1000000000000)^39 *
        (5001*(136:ℝ)+(136:ℝ)^2) ≤
      (41350012729316688156359507:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 388679549185 136
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 144)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_144

/-- Real CM Fourier tail at original node 150;
rational bracket qHigh/S, block b=344995622952, inv denominator d=121. -/
theorem certified_tail_node_150 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 150)) 5001 ≤
     (350837504999048900233243:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99172022127904938387754176930562549:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 150) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_150).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (344995622952:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (121:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((344995622952:ℝ)/1000000000000)^39 *
        (5001*(121:ℝ)+(121:ℝ)^2) ≤
      (350837504999048900233243:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 344995622952 121
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 150)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_150

/-- Real CM Fourier tail at original node 156;
rational bracket qHigh/S, block b=301649791069, inv denominator d=108. -/
theorem certified_tail_node_156 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 156)) 5001 ≤
     (1661609756661113508108:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99068050626279747600007445367020884:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 156) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_156).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (301649791069:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (108:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((301649791069:ℝ)/1000000000000)^39 *
        (5001*(108:ℝ)+(108:ℝ)^2) ≤
      (1661609756661113508108:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 301649791069 108
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 156)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_156

/-- Real CM Fourier tail at original node 162;
rational bracket qHigh/S, block b=259319915699, inv denominator d=96. -/
theorem certified_tail_node_162 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 162)) 5001 ≤
     (4048891278665744405:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((98951092321645819511542895469580813:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 162) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_162).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (259319915699:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (96:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((259319915699:ℝ)/1000000000000)^39 *
        (5001*(96:ℝ)+(96:ℝ)^2) ≤
      (4048891278665744405:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 259319915699 96
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 162)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_162

/-- Real CM Fourier tail at original node 168;
rational bracket qHigh/S, block b=218717728688, inv denominator d=85. -/
theorem certified_tail_node_168 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 168)) 5001 ≤
     (4671130863075414:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((98819543574940792772448838249738101:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 168) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_168).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (218717728688:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (85:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((218717728688:ℝ)/1000000000000)^39 *
        (5001*(85:ℝ)+(85:ℝ)^2) ≤
      (4671130863075414:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 218717728688 85
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 168)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_168

/-- Real CM Fourier tail at original node 174;
rational bracket qHigh/S, block b=180551937867, inv denominator d=76. -/
theorem certified_tail_node_174 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 174)) 5001 ≤
     (2355353056679:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((98671607681214572363746121194209612:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 174) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_174).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (180551937867:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (76:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((180551937867:ℝ)/1000000000000)^39 *
        (5001*(76:ℝ)+(76:ℝ)^2) ≤
      (2355353056679:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 180551937867 76
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 174)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_174

/-- Real CM Fourier tail at original node 180;
rational bracket qHigh/S, block b=145483346817, inv denominator d=67. -/
theorem certified_tail_node_180 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 180)) 5001 ≤
     (455806706:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((98505272958403341851622438367083716:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 180) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_180).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (145483346817:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (67:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((145483346817:ℝ)/1000000000000)^39 *
        (5001*(67:ℝ)+(67:ℝ)^2) ≤
      (455806706:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 145483346817 67
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 180)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_180
end GPT6HardClose
