import GridOriginalIndex
import LogReceipt_013
import ExpReceipt_013
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 13, nodes 104 through 111.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_104_value :
    gridNode 104 = (((784183794621549108660658680327395413/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 104
       (certifiedNodeIntegers.getD 617 0) =
       784183794621549108660658680327395413 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_104 :
    (873511162321320208194043150828549982:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 104))^3 ∧
    (Real.log (gridNode 104))^3 ≤
        (873511162321320208194043703517244183:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99666197762541820893554683067406168/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 104) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 104) ≤
        (((99666197840698438081131051958750702/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_104_value]
  have hL := validLogNode_sound (784183794621549108660658680327395413/100000000000000000000000000000000000:ℚ) 2 873511162321320208194043150828549982 873511162321320208194043703517244183
    FearlessGridWitness.S log_receipt_node_104
  have hE := exp_actual_node_104
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_105_value :
    gridNode 105 = (((799867470513980090833871853933943321/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 105
       (certifiedNodeIntegers.getD 617 0) =
       799867470513980090833871853933943321 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_105 :
    (898951659295895598055079553103152748:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 105))^3 ∧
    (Real.log (gridNode 105))^3 ≤
        (898951659295895598055080297050557976:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99659533095447309506594090252482088/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 105) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 105) ≤
        (((99659533175161728188134299311585655/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_105_value]
  have hL := validLogNode_sound (799867470513980090833871853933943321/100000000000000000000000000000000000:ℚ) 2 898951659295895598055079553103152748 898951659295895598055080297050557976
    FearlessGridWitness.S log_receipt_node_105
  have hE := exp_actual_node_105
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_106_value :
    gridNode 106 = (((815864819924259692650549291012622187/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 106
       (certifiedNodeIntegers.getD 617 0) =
       815864819924259692650549291012622187 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_106 :
    (924881381663285080758595084051982268:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 106))^3 ∧
    (Real.log (gridNode 106))^3 ≤
        (924881381663285080758595844982188238:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99652735594135318074064731440133897/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 106) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 106) ≤
        (((99652735675438479287700001441068053/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_106_value]
  have hL := validLogNode_sound (815864819924259692650549291012622187/100000000000000000000000000000000000:ℚ) 3 924881381663285080758595084051982268 924881381663285080758595844982188238
    FearlessGridWitness.S log_receipt_node_106
  have hE := exp_actual_node_106
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_107_value :
    gridNode 107 = (((832182116322744886503560276832874630/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 107
       (certifiedNodeIntegers.getD 617 0) =
       832182116322744886503560276832874630 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_107 :
    (951304988712944028617375086667076340:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 107))^3 ∧
    (Real.log (gridNode 107))^3 ≤
        (951304988712944028617375862022178510:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99645802620437538157363359018594485/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 107) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 107) ≤
        (((99645802703360993099221295733878146/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_107_value]
  have hL := validLogNode_sound (832182116322744886503560276832874630/100000000000000000000000000000000000:ℚ) 3 951304988712944028617375086667076340 951304988712944028617375862022178510
    FearlessGridWitness.S log_receipt_node_107
  have hE := exp_actual_node_107
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_108_value :
    gridNode 108 = (((848825758649199784233631482369532122/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 108
       (certifiedNodeIntegers.getD 617 0) =
       848825758649199784233631482369532122 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_108 :
    (978227139734327813944205072128389396:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 108))^3 ∧
    (Real.log (gridNode 108))^3 ≤
        (978227139734327813944205862043832832:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99638731484168351131459264766284319/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 108) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 108) ≤
        (((99638731568744273010247483916921042/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_108_value]
  have hL := validLogNode_sound (848825758649199784233631482369532122/100000000000000000000000000000000000:ℚ) 3 978227139734327813944205072128389396 978227139734327813944205862043832832
    FearlessGridWitness.S log_receipt_node_108
  have hE := exp_actual_node_108
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_109_value :
    gridNode 109 = (((865802273822183779918304112016922764/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 109
       (certifiedNodeIntegers.getD 617 0) =
       865802273822183779918304112016922764 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_109 :
    (1005652494016891809051870554295557026:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 109))^3 ∧
    (Real.log (gridNode 109))^3 ≤
        (1005652494016891809051871358906786746:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99631519442114500907807444503427561/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 109) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 109) ≤
        (((99631519528375697022491860433558516/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_109_value]
  have hL := validLogNode_sound (865802273822183779918304112016922764/100000000000000000000000000000000000:ℚ) 3 1005652494016891809051870554295557026 1005652494016891809051871358906786746
    FearlessGridWitness.S log_receipt_node_109
  have hE := exp_actual_node_109
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_110_value :
    gridNode 110 = (((883118319298627455516670194257261219/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 110
       (certifiedNodeIntegers.getD 617 0) =
       883118319298627455516670194257261219 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_110 :
    (1033585710850091386253157047028214802:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 110))^3 ∧
    (Real.log (gridNode 110))^3 ≤
        (1033585710850091386253157866470675841:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99624163697005765441354309562783476/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 110) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 110) ≤
        (((99624163784985689485833718306846479/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_110_value]
  have hL := validLogNode_sound (883118319298627455516670194257261219/100000000000000000000000000000000000:ℚ) 3 1033585710850091386253157047028214802 1033585710850091386253157866470675841
    FearlessGridWitness.S log_receipt_node_110
  have hE := exp_actual_node_110
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_111_value :
    gridNode 111 = (((900780685684600004627003598142406443/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 111
       (certifiedNodeIntegers.getD 617 0) =
       900780685684600004627003598142406443 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_111 :
    (1062031449523381917860850064185998308:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 111))^3 ∧
    (Real.log (gridNode 111))^3 ≤
        (1062031449523381917860850898595135687:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99616661396466295238883297726269166/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 111) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 111) ≤
        (((99616661486199059837617601189654049/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_111_value]
  have hL := validLogNode_sound (900780685684600004627003598142406443/100000000000000000000000000000000000:ℚ) 3 1062031449523381917860850064185998308 1062031449523381917860850898595135687
    FearlessGridWitness.S log_receipt_node_111
  have hE := exp_actual_node_111
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_104
#print axioms real_node_pair_105
#print axioms real_node_pair_106
#print axioms real_node_pair_107
#print axioms real_node_pair_108
#print axioms real_node_pair_109
#print axioms real_node_pair_110
#print axioms real_node_pair_111
end GPT6WitnessBridge
