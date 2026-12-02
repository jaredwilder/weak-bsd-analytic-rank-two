import GridOriginalIndex
import LogReceipt_064
import ExpReceipt_064
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 64, nodes 512 through 519.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_512_value :
    gridNode 512 = (((2530975505365886915539998309330717371796/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 512
       (certifiedNodeIntegers.getD 617 0) =
       2530975505365886915539998309330717371796 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_512 :
    (104226540799071536029503509687671821351:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 512))^3 ∧
    (Real.log (gridNode 512))^3 ≤
        (104226540799071536029503592535246011654:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2057192072328697061868667426634/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 512) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 512) ≤
        (((2057197279038030982803314229636/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_512_value]
  have hL := validLogNode_sound (2530975505365886915539998309330717371796/100000000000000000000000000000000000:ℚ) 14 104226540799071536029503509687671821351 104226540799071536029503592535246011654
    FearlessGridWitness.S log_receipt_node_512
  have hE := exp_actual_node_512
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_513_value :
    gridNode 513 = (((2581595015473204653850798275517331719231/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 513
       (certifiedNodeIntegers.getD 617 0) =
       2581595015473204653850798275517331719231 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_513 :
    (104838436741214913685051604442502673627:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 513))^3 ∧
    (Real.log (gridNode 513))^3 ≤
        (104838436741214913685051687614016254198:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1657831315209771979746063055287/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 513) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 513) ≤
        (((1657835595064356243934450585916/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_513_value]
  have hL := validLogNode_sound (2581595015473204653850798275517331719231/100000000000000000000000000000000000:ℚ) 14 104838436741214913685051604442502673627 104838436741214913685051687614016254198
    FearlessGridWitness.S log_receipt_node_513
  have hE := exp_actual_node_513
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_514_value :
    gridNode 514 = (((2633226915782668746927814241027678353615/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 514
       (certifiedNodeIntegers.getD 617 0) =
       2633226915782668746927814241027678353615 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_514 :
    (105452722898848897337058667806697469065:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 514))^3 ∧
    (Real.log (gridNode 514))^3 ≤
        (105452722898848897337058751302782615375:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1330243500486318947367135454214/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 514) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 514) ≤
        (((1330247003323920854001246189255/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_514_value]
  have hL := validLogNode_sound (2633226915782668746927814241027678353615/100000000000000000000000000000000000:ℚ) 14 105452722898848897337058667806697469065 105452722898848897337058751302782615375
    FearlessGridWitness.S log_receipt_node_514
  have hE := exp_actual_node_514
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_515_value :
    gridNode 515 = (((2685891454098322121866370525848231920687/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 515
       (certifiedNodeIntegers.getD 617 0) =
       2685891454098322121866370525848231920687 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_515 :
    (106069403931262942357837485294115278878:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 515))^3 ∧
    (Real.log (gridNode 515))^3 ≤
        (106069403931262942357837569115404732311:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1062697768357288749593956633181/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 515) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 515) ≤
        (((1062700622651976230932509557553/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_515_value]
  have hL := validLogNode_sound (2685891454098322121866370525848231920687/100000000000000000000000000000000000:ℚ) 14 106069403931262942357837485294115278878 106069403931262942357837569115404732311
    FearlessGridWitness.S log_receipt_node_515
  have hE := exp_actual_node_515
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_516_value :
    gridNode 516 = (((2739609283180288564303697936365196559100/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 516
       (certifiedNodeIntegers.getD 617 0) =
       2739609283180288564303697936365196559100 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_516 :
    (106688484497746504119700842418612290393:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 516))^3 ∧
    (Real.log (gridNode 516))^3 ≤
        (106688484497746504119700926565742249701:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((845158111361765778920192594396/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 516) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 516) ≤
        (((845160426767945073417216223122/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_516_value]
  have hL := validLogNode_sound (2739609283180288564303697936365196559100/100000000000000000000000000000000000:ℚ) 14 106688484497746504119700842418612290393 106688484497746504119700926565742249701
    FearlessGridWitness.S log_receipt_node_516
  have hE := exp_actual_node_516
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_517_value :
    gridNode 517 = (((2794401468843894335589771895092500490282/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 517
       (certifiedNodeIntegers.getD 617 0) =
       2794401468843894335589771895092500490282 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_517 :
    (107309969257589037994961524694028618926:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 517))^3 ∧
    (Real.log (gridNode 517))^3 ≤
        (107309969257589037994961609167654861714:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((669077958670868862621261559102/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 517) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 517) ≤
        (((669079828345911653697916462606/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_517_value]
  have hL := validLogNode_sound (2794401468843894335589771895092500490282/100000000000000000000000000000000000:ℚ) 14 107309969257589037994961524694028618926 107309969257589037994961609167654861714
    FearlessGridWitness.S log_receipt_node_517
  have hE := exp_actual_node_517
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_518_value :
    gridNode 518 = (((2850289498220772222301567332994350500087/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 518
       (certifiedNodeIntegers.getD 617 0) =
       2850289498220772222301567332994350500087 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_518 :
    (107933862870079999355932317634120942232:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 518))^3 ∧
    (Real.log (gridNode 518))^3 ≤
        (107933862870079999355932402435002536195:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((527213178631798139343435621389/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 518) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 518) ≤
        (((527214681344126098715965807416/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_518_value]
  have hL := validLogNode_sound (2850289498220772222301567332994350500087/100000000000000000000000000000000000:ℚ) 14 107933862870079999355932317634120942232 107933862870079999355932402435002536195
    FearlessGridWitness.S log_receipt_node_518
  have hE := exp_actual_node_518
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_519_value :
    gridNode 519 = (((2907295288185187666747598679654237510088/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 519
       (certifiedNodeIntegers.getD 617 0) =
       2907295288185187666747598679654237510088 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_519 :
    (108560169994508843574926006752240562530:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 519))^3 ∧
    (Real.log (gridNode 519))^3 ≤
        (108560169994508843574926091881646675877:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((413452843238874783371441833154/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 519) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 519) ≤
        (((413454045270125147569675563577/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_519_value]
  have hL := validLogNode_sound (2907295288185187666747598679654237510088/100000000000000000000000000000000000:ℚ) 14 108560169994508843574926006752240562530 108560169994508843574926091881646675877
    FearlessGridWitness.S log_receipt_node_519
  have hE := exp_actual_node_519
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_512
#print axioms real_node_pair_513
#print axioms real_node_pair_514
#print axioms real_node_pair_515
#print axioms real_node_pair_516
#print axioms real_node_pair_517
#print axioms real_node_pair_518
#print axioms real_node_pair_519
end GPT6WitnessBridge
