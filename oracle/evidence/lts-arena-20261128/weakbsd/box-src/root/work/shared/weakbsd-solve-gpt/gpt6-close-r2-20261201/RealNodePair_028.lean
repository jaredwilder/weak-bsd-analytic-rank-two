import GridOriginalIndex
import LogReceipt_028
import ExpReceipt_028
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 28, nodes 224 through 231.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_224_value :
    gridNode 224 = (((8441866397879958408738510351466827811/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 224
       (certifiedNodeIntegers.getD 617 0) =
       8441866397879958408738510351466827811 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_224 :
    (8727954954609750209501880957028345441:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 224))^3 ∧
    (Real.log (gridNode 224))^3 ≤
        (8727954954609750209501887753118415625:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96464563402173846125176421566565993/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 224) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 224) ≤
        (((96464564216514805933427401309092642/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_224_value]
  have hL := validLogNode_sound (8441866397879958408738510351466827811/100000000000000000000000000000000000:ℚ) 6 8727954954609750209501880957028345441 8727954954609750209501887753118415625
    FearlessGridWitness.S log_receipt_node_224
  have hE := exp_actual_node_224
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_225_value :
    gridNode 225 = (((8610703725837557576913280558496164367/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 225
       (certifiedNodeIntegers.getD 617 0) =
       8610703725837557576913280558496164367 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_225 :
    (8845369825433375053748961078301897437:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 225))^3 ∧
    (Real.log (gridNode 225))^3 ≤
        (8845369825433375053748967935206788224:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96395144587559086770030836070666970/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 225) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 225) ≤
        (((96395145417589120996347285912246246/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_225_value]
  have hL := validLogNode_sound (8610703725837557576913280558496164367/100000000000000000000000000000000000:ℚ) 6 8845369825433375053748961078301897437 8845369825433375053748967935206788224
    FearlessGridWitness.S log_receipt_node_225
  have hE := exp_actual_node_225
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_226_value :
    gridNode 226 = (((8782917800354308728451546169666087654/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 226
       (certifiedNodeIntegers.getD 617 0) =
       8782917800354308728451546169666087654 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_226 :
    (8963833036384458668372781817723878674:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 226))^3 ∧
    (Real.log (gridNode 226))^3 ≤
        (8963833036384458668372788735714480254:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96324388860949126240227561294174668/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 226) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 226) ≤
        (((96324389706958319490522534672409489/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_226_value]
  have hL := validLogNode_sound (8782917800354308728451546169666087654/100000000000000000000000000000000000:ℚ) 6 8963833036384458668372781817723878674 8963833036384458668372788735714480254
    FearlessGridWitness.S log_receipt_node_226
  have hE := exp_actual_node_226
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_227_value :
    gridNode 227 = (((8958576156361394903020577093059409407/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 227
       (certifiedNodeIntegers.getD 617 0) =
       8958576156361394903020577093059409407 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_227 :
    (9083349246752456425686128689153924784:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 227))^3 ∧
    (Real.log (gridNode 227))^3 ≤
        (9083349246752456425686135668501127162:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96252271523954787992724727388656245/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 227) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 227) ≤
        (((96252272386238096525264292412280529/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_227_value]
  have hL := validLogNode_sound (8958576156361394903020577093059409407/100000000000000000000000000000000000:ℚ) 6 9083349246752456425686128689153924784 9083349246752456425686135668501127162
    FearlessGridWitness.S log_receipt_node_227
  have hE := exp_actual_node_227
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_228_value :
    gridNode 228 = (((9137747679488622801080988634920597595/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 228
       (certifiedNodeIntegers.getD 617 0) =
       9137747679488622801080988634920597595 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_228 :
    (9203923115826823698001787206451671393:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 228))^3 ∧
    (Real.log (gridNode 228))^3 ≤
        (9203923115826823698001794247426364581:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96178767464254116049842348863151011/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 228) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 228) ≤
        (((96178768343111429277794433186590575/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_228_value]
  have hL := validLogNode_sound (9137747679488622801080988634920597595/100000000000000000000000000000000000:ℚ) 6 9203923115826823698001787206451671393 9203923115826823698001794247426364581
    FearlessGridWitness.S log_receipt_node_228
  have hE := exp_actual_node_228
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_229_value :
    gridNode 229 = (((9320502633078395257102608407619009546/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 229
       (certifiedNodeIntegers.getD 617 0) =
       9320502633078395257102608407619009546 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_229 :
    (9325559302897015857632542883476753959:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 229))^3 ∧
    (Real.log (gridNode 229))^3 ≤
        (9325559302897015857632549986349828151:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96103851150404291244731174298177100/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 229) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 229) ≤
        (((96103852046140493115404343533789021/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_229_value]
  have hL := validLogNode_sound (9320502633078395257102608407619009546/100000000000000000000000000000000000:ℚ) 6 9325559302897015857632542883476753959 9325559302897015857632549986349828151
    FearlessGridWitness.S log_receipt_node_229
  have hE := exp_actual_node_229
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_230_value :
    gridNode 230 = (((9506912685739963162244660575771389736/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 230
       (certifiedNodeIntegers.getD 617 0) =
       9506912685739963162244660575771389736 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_230 :
    (9448262467252488276891181234088808116:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 230))^3 ∧
    (Real.log (gridNode 230))^3 ≤
        (9448262467252488276891188399131153315:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96027496626666107315141793579869031/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 230) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 230) ≤
        (((96027497539591137514594597030473910/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_230_value]
  have hL := validLogNode_sound (9506912685739963162244660575771389736/100000000000000000000000000000000000:ℚ) 6 9448262467252488276891181234088808116 9448262467252488276891188399131153315
    FearlessGridWitness.S log_receipt_node_230
  have hE := exp_actual_node_230
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_231_value :
    gridNode 231 = (((9697050939454762425489553787286817530/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 231
       (certifiedNodeIntegers.getD 617 0) =
       9697050939454762425489553787286817530 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_231 :
    (9572037268182696328090487772147469432:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 231))^3 ∧
    (Real.log (gridNode 231))^3 ≤
        (9572037268182696328090494999629975713:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95949677507845451538074095439988827/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 231) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 231) ≤
        (((95949678438274366467116603725928186/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_231_value]
  have hL := validLogNode_sound (9697050939454762425489553787286817530/100000000000000000000000000000000000:ℚ) 6 9572037268182696328090487772147469432 9572037268182696328090494999629975713
    FearlessGridWitness.S log_receipt_node_231
  have hE := exp_actual_node_231
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_224
#print axioms real_node_pair_225
#print axioms real_node_pair_226
#print axioms real_node_pair_227
#print axioms real_node_pair_228
#print axioms real_node_pair_229
#print axioms real_node_pair_230
#print axioms real_node_pair_231
end GPT6WitnessBridge
