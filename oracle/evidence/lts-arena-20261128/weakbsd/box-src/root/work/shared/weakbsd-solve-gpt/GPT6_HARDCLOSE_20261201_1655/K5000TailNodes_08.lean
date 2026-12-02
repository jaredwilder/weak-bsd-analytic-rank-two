import TailBlock5000Core
import RealNodePair_023
import RealNodePair_024
import RealNodePair_025
import RealNodePair_026
import RealNodePair_027
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 185;
rational bracket qHigh/S, block b=119035970600, inv denominator d=61. -/
theorem certified_tail_node_185 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 185)) 5001 ≤
     (165674:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((98350990043710519047479635068591330:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 185) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_185).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (119035970600:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (61:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((119035970600:ℝ)/1000000000000)^39 *
        (5001*(61:ℝ)+(61:ℝ)^2) ≤
      (165674:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 119035970600 61
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 185)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_185

/-- Real CM Fourier tail at original node 190;
rational bracket qHigh/S, block b=95383677798, inv denominator d=55. -/
theorem certified_tail_node_190 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 190)) 5001 ≤
     (27:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((98180929902787080799663881277607541:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 190) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_190).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (95383677798:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (55:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((95383677798:ℝ)/1000000000000)^39 *
        (5001*(55:ℝ)+(55:ℝ)^2) ≤
      (27:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 95383677798 55
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 190)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_190

/-- Real CM Fourier tail at original node 195;
rational bracket qHigh/S, block b=74689044721, inv denominator d=50. -/
theorem certified_tail_node_195 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 195)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((97993511299491001404084365256113789:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 195) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_195).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (74689044721:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (50:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((74689044721:ℝ)/1000000000000)^39 *
        (5001*(50:ℝ)+(50:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 74689044721 50
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 195)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_195

/-- Real CM Fourier tail at original node 200;
rational bracket qHigh/S, block b=57014402645, inv denominator d=46. -/
theorem certified_tail_node_200 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 200)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((97787001547784134273044502721042818:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 200) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_200).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (57014402645:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (46:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((57014402645:ℝ)/1000000000000)^39 *
        (5001*(46:ℝ)+(46:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 57014402645 46
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 200)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_200

/-- Real CM Fourier tail at original node 205;
rational bracket qHigh/S, block b=42316179842, inv denominator d=41. -/
theorem certified_tail_node_205 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 205)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((97559503553534360920407122126310300:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 205) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_205).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (42316179842:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (41:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((42316179842:ℝ)/1000000000000)^39 *
        (5001*(41:ℝ)+(41:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 42316179842 41
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 205)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_205

/-- Real CM Fourier tail at original node 210;
rational bracket qHigh/S, block b=30447535308, inv denominator d=38. -/
theorem certified_tail_node_210 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 210)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((97308942098063206382668046980487503:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 210) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_210).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (30447535308:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (38:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((30447535308:ℝ)/1000000000000)^39 *
        (5001*(38:ℝ)+(38:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 30447535308 38
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 210)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_210

/-- Real CM Fourier tail at original node 215;
rational bracket qHigh/S, block b=21169910978, inv denominator d=34. -/
theorem certified_tail_node_215 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 215)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((97033049405756372627286389815821947:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 215) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_215).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (21169910978:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (34:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((21169910978:ℝ)/1000000000000)^39 *
        (5001*(34:ℝ)+(34:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 21169910978 34
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 215)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_215

/-- Real CM Fourier tail at original node 220;
rational bracket qHigh/S, block b=14172893504, inv denominator d=31. -/
theorem certified_tail_node_220 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 220)) 5001 ≤
     (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((96729350066297634139027988963478553:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 220) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_220).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (14172893504:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (31:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((14172893504:ℝ)/1000000000000)^39 *
        (5001*(31:ℝ)+(31:ℝ)^2) ≤
      (1:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 14172893504 31
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 220)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_220
end GPT6HardClose
