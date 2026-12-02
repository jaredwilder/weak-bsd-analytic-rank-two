import TailBlock5000Core
import RealNodePair_005
import RealNodePair_006
/-! EXACT REAL K5000 tail bound at 8 genuine original E2605
grid nodes. Original pinned real q certificates plus 128-power Nat
arithmetic and exact infinite CM Fourier series tail theorem.
All ext-generated numbers are PROOF INPUTS only, with independent
kernel checks, no sorries, no native_decide, no external axioms. -/
namespace GPT6HardClose
open GPT6FastHarness FearlessSeriesBracket GPT6WitnessBridge
set_option maxHeartbeats 1000000000
set_option maxRecDepth 20000


/-- Real CM Fourier tail at original node 44;
rational bracket qHigh/S, block b=877708134272, inv denominator d=982. -/
theorem certified_tail_node_044 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 44)) 5001 ≤
     (21768903187910334262326398912390053914507:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99898144750120309975135918182264059:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 44) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_044).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (877708134272:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (982:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((877708134272:ℝ)/1000000000000)^39 *
        (5001*(982:ℝ)+(982:ℝ)^2) ≤
      (21768903187910334262326398912390053914507:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 877708134272 982
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 44)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_044

/-- Real CM Fourier tail at original node 45;
rational bracket qHigh/S, block b=875421333125, inv denominator d=963. -/
theorem certified_tail_node_045 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 45)) 5001 ≤
     (19221314085687551778971883601119636941293:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99896108703673161725633737758057204:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 45) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_045).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (875421333125:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (963:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((875421333125:ℝ)/1000000000000)^39 *
        (5001*(963:ℝ)+(963:ℝ)^2) ≤
      (19221314085687551778971883601119636941293:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 875421333125 963
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 45)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_045

/-- Real CM Fourier tail at original node 46;
rational bracket qHigh/S, block b=873094933868, inv denominator d=944. -/
theorem certified_tail_node_046 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 46)) 5001 ≤
     (16930600604851231207382179539994021460267:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99894031979047396019409507394734862:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 46) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_046).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (873094933868:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (944:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((873094933868:ℝ)/1000000000000)^39 *
        (5001*(944:ℝ)+(944:ℝ)^2) ≤
      (16930600604851231207382179539994021460267:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 873094933868 944
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 46)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_046

/-- Real CM Fourier tail at original node 47;
rational bracket qHigh/S, block b=870728375537, inv denominator d=926. -/
theorem certified_tail_node_047 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 47)) 5001 ≤
     (14894377971808386932091386484333922159183:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99891913764405628902523920361500640:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 47) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_047).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (870728375537:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (926:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((870728375537:ℝ)/1000000000000)^39 *
        (5001*(926:ℝ)+(926:ℝ)^2) ≤
      (14894377971808386932091386484333922159183:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 870728375537 926
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 47)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_047

/-- Real CM Fourier tail at original node 49;
rational bracket qHigh/S, block b=865872523639, inv denominator d=890. -/
theorem certified_tail_node_049 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 49)) 5001 ≤
     (11440227593312776330700636949934702799738:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99887549536568693715559563910055525:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 49) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_049).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (865872523639:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (890:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((865872523639:ℝ)/1000000000000)^39 *
        (5001*(890:ℝ)+(890:ℝ)^2) ≤
      (11440227593312776330700636949934702799738:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 865872523639 890
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 49)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_049

/-- Real CM Fourier tail at original node 51;
rational bracket qHigh/S, block b=860849236278, inv denominator d=855. -/
theorem certified_tail_node_051 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 51)) 5001 ≤
     (8707134938945825018255555285806885907998:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99883009196308223845058708698817768:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 51) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_051).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (860849236278:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (855:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((860849236278:ℝ)/1000000000000)^39 *
        (5001*(855:ℝ)+(855:ℝ)^2) ≤
      (8707134938945825018255555285806885907998:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 860849236278 855
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 51)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_051

/-- Real CM Fourier tail at original node 53;
rational bracket qHigh/S, block b=855653937669, inv denominator d=822. -/
theorem certified_tail_node_053 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 53)) 5001 ≤
     (6573517694026105225988733147666293275508:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99878285645355055208692930914741454:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 53) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_053).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (855653937669:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (822:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((855653937669:ℝ)/1000000000000)^39 *
        (5001*(822:ℝ)+(822:ℝ)^2) ≤
      (6573517694026105225988733147666293275508:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 855653937669 822
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 53)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_053

/-- Real CM Fourier tail at original node 55;
rational bracket qHigh/S, block b=850282026003, inv denominator d=790. -/
theorem certified_tail_node_055 :
    GPT6FastHarness.linearTail
        (FearlessSeriesBracket.q FearlessExplicit2605.C
          (GPT6WitnessBridge.gridNode 55)) 5001 ≤
     (4914607682128662338254734854656801518384:ℝ)/(FearlessGridWitness.S:ℝ) := by
  let r : ℝ := ((99873371500043063629999279698815049:ℕ):ℝ)/
      (FearlessGridWitness.S:ℝ)
  have hRealQ : q FearlessExplicit2605.C (gridNode 55) ≤ r := by
    convert (GPT6WitnessBridge.real_node_pair_055).2.2.2 using 1
    norm_num [r, FearlessGridWitness.S]
  have hr0 : 0 ≤ r := by norm_num [r, FearlessGridWitness.S]
  have hr1 : r < 1 := by norm_num [r, FearlessGridWitness.S]
  have hBlock : r^128 ≤ (850282026003:ℝ)/1000000000000 := by
    norm_num [r, FearlessGridWitness.S]
  have hInv : 1/(1-r) ≤ (790:ℝ) := by
    norm_num [r, FearlessGridWitness.S]
  have hRest :
      6 * ((850282026003:ℝ)/1000000000000)^39 *
        (5001*(790:ℝ)+(790:ℝ)^2) ≤
      (4914607682128662338254734854656801518384:ℝ)/(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  have hNew := block128_39_tail5000_upper r 850282026003 790
    hr0 hr1 hBlock hInv
  have hQ := linearTail_monotone_q 5001
    (q FearlessExplicit2605.C (gridNode 55)) r
    (Real.exp_pos _).le hRealQ hr1
  exact hQ.trans (hNew.trans hRest)

#print axioms certified_tail_node_055
end GPT6HardClose
