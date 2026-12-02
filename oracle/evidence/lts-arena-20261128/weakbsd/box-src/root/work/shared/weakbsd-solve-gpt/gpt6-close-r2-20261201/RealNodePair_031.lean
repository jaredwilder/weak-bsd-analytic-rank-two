import GridOriginalIndex
import LogReceipt_031
import ExpReceipt_031
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 31, nodes 248 through 255.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_248_value :
    gridNode 248 = (((13578212369443369102057083023901422539/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 248
       (certifiedNodeIntegers.getD 617 0) =
       13578212369443369102057083023901422539 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_248 :
    (11844684131413040656490093146803119165:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 248))^3 ∧
    (Real.log (gridNode 248))^3 ≤
        (11844684131413040656490102865616448618:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94374919045652403718911715853177882/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 248) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 248) ≤
        (((94374920327095105569656335631153519/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_248_value]
  have hL := validLogNode_sound (13578212369443369102057083023901422539/100000000000000000000000000000000000:ℚ) 7 11844684131413040656490093146803119165 11844684131413040656490102865616448618
    FearlessGridWitness.S log_receipt_node_248
  have hE := exp_actual_node_248
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_249_value :
    gridNode 249 = (((13849776616832236484098224684379450989/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 249
       (certifiedNodeIntegers.getD 617 0) =
       13849776616832236484098224684379450989 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_249 :
    (11988545129185358748107749917733513569:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 249))^3 ∧
    (Real.log (gridNode 249))^3 ≤
        (11988545129185358748107759715082389153:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94265705877023021296655580268810105/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 249) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 249) ≤
        (((94265707182581999362284234232439726/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_249_value]
  have hL := validLogNode_sound (13849776616832236484098224684379450989/100000000000000000000000000000000000:ℚ) 7 11988545129185358748107749917733513569 11988545129185358748107759715082389153
    FearlessGridWitness.S log_receipt_node_249
  have hE := exp_actual_node_249
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_250_value :
    gridNode 250 = (((14126772149168881213780189178067040008/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 250
       (certifiedNodeIntegers.getD 617 0) =
       14126772149168881213780189178067040008 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_250 :
    (12133566290032064545608999639398661927:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 250))^3 ∧
    (Real.log (gridNode 250))^3 ≤
        (12133566290032064545609009515599121978:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94154438645210792728456671959910082/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 250) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 250) ≤
        (((94154439975309103697248572196762936/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_250_value]
  have hL := validLogNode_sound (14126772149168881213780189178067040008/100000000000000000000000000000000000:ℚ) 7 12133566290032064545608999639398661927 12133566290032064545609009515599121978
    FearlessGridWitness.S log_receipt_node_250
  have hE := exp_actual_node_250
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_251_value :
    gridNode 251 = (((14409307592152258838055792961628380808/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 251
       (certifiedNodeIntegers.getD 617 0) =
       14409307592152258838055792961628380808 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_251 :
    (12279752273242613421306627825658199880:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 251))^3 ∧
    (Real.log (gridNode 251))^3 ≤
        (12279752273242613421306637781026282745:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94041081369127908351886757382638673/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 251) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 251) ≤
        (((94041082724194785861057566932974172/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_251_value]
  have hL := validLogNode_sound (14409307592152258838055792961628380808/100000000000000000000000000000000000:ℚ) 7 12279752273242613421306627825658199880 12279752273242613421306637781026282745
    FearlessGridWitness.S log_receipt_node_251
  have hE := exp_actual_node_251
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_252_value :
    gridNode 252 = (((14697493743995304014816908820860948424/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 252
       (certifiedNodeIntegers.getD 617 0) =
       14697493743995304014816908820860948424 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_252 :
    (12427107738106460747513419990371762854:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 252))^3 ∧
    (Real.log (gridNode 252))^3 ≤
        (12427107738106460747513430025223507095:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((93925597544526370597930375728602958/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 252) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 252) ≤
        (((93925598924997263054358523792957753/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_252_value]
  have hL := validLogNode_sound (14697493743995304014816908820860948424/100000000000000000000000000000000000:ℚ) 7 12427107738106460747513419990371762854 12427107738106460747513430025223507095
    FearlessGridWitness.S log_receipt_node_252
  have hE := exp_actual_node_252
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_253_value :
    gridNode 253 = (((14991443618875210095113246997278167392/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 253
       (certifiedNodeIntegers.getD 617 0) =
       14991443618875210095113246997278167392 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_253 :
    (12575637343913061896542161647398986495:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 253))^3 ∧
    (Real.log (gridNode 253))^3 ≤
        (12575637343913061896542171762050430458:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((93807950140901542179259911668765990/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 253) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 253) ≤
        (((93807951547218148260200230740402099/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_253_value]
  have hL := validLogNode_sound (14991443618875210095113246997278167392/100000000000000000000000000000000000:ℚ) 7 12575637343913061896542161647398986495 12575637343913061896542171762050430458
    FearlessGridWitness.S log_receipt_node_253
  have hE := exp_actual_node_253
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_254_value :
    gridNode 254 = (((15291272491252714297015511937223730739/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 254
       (certifiedNodeIntegers.getD 617 0) =
       15291272491252714297015511937223730739 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_254 :
    (12725345749951872240705638310599506455:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 254))^3 ∧
    (Real.log (gridNode 254))^3 ≤
        (12725345749951872240705648505366688474:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((93688101598597801489553750595184308/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 254) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 254) ≤
        (((93688103031208103175098979929627204/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_254_value]
  have hL := validLogNode_sound (15291272491252714297015511937223730739/100000000000000000000000000000000000:ℚ) 7 12725345749951872240705638310599506455 12725345749951872240705648505366688474
    FearlessGridWitness.S log_receipt_node_254
  have hE := exp_actual_node_254
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_255_value :
    gridNode 255 = (((15597097941077768582955822175968205353/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 255
       (certifiedNodeIntegers.getD 617 0) =
       15597097941077768582955822175968205353 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_255 :
    (12876237615512347152316635493832958157:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 255))^3 ∧
    (Real.log (gridNode 255))^3 ≤
        (12876237615512347152316645769031916793:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((93566013826129065562853391726046456/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 255) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 255) ≤
        (((93566015285487358546102152331886299/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_255_value]
  have hL := validLogNode_sound (15597097941077768582955822175968205353/100000000000000000000000000000000000:ℚ) 7 12876237615512347152316635493832958157 12876237615512347152316645769031916793
    FearlessGridWitness.S log_receipt_node_255
  have hE := exp_actual_node_255
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_248
#print axioms real_node_pair_249
#print axioms real_node_pair_250
#print axioms real_node_pair_251
#print axioms real_node_pair_252
#print axioms real_node_pair_253
#print axioms real_node_pair_254
#print axioms real_node_pair_255
end GPT6WitnessBridge
