import GridOriginalIndex
import LogReceipt_024
import ExpReceipt_024
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 24, nodes 192 through 199.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_192_value :
    gridNode 192 = (((4479535454562894531899208809218629399/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 192
       (certifiedNodeIntegers.getD 617 0) =
       4479535454562894531899208809218629399 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_192 :
    (5496321487451038032805849350719062523:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 192))^3 ∧
    (Real.log (gridNode 192))^3 ≤
        (5496321487451038032805853511590534029:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98108138539689246915280205658394917/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 192) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 192) ≤
        (((98108138979168132869317132923318829/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_192_value]
  have hL := validLogNode_sound (4479535454562894531899208809218629399/100000000000000000000000000000000000:ℚ) 5 5496321487451038032805849350719062523 5496321487451038032805853511590534029
    FearlessGridWitness.S log_receipt_node_192
  have hE := exp_actual_node_192
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_193_value :
    gridNode 193 = (((4569126163654152422537192985403001986/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 193
       (certifiedNodeIntegers.getD 617 0) =
       4569126163654152422537192985403001986 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_193 :
    (5582649579028418806147981017779308972:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 193))^3 ∧
    (Real.log (gridNode 193))^3 ≤
        (5582649579028418806147985222106062547:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98070668660286852700644047253671946/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 193) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 193) ≤
        (((98070669108384111787124484894382471/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_193_value]
  have hL := validLogNode_sound (4569126163654152422537192985403001986/100000000000000000000000000000000000:ℚ) 5 5582649579028418806147981017779308972 5582649579028418806147985222106062547
    FearlessGridWitness.S log_receipt_node_193
  have hE := exp_actual_node_193
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_194_value :
    gridNode 194 = (((4660508686927235470987936845111062025/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 194
       (certifiedNodeIntegers.getD 617 0) =
       4660508686927235470987936845111062025 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_194 :
    (5669876913470686435857716859524575484:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 194))^3 ∧
    (Real.log (gridNode 194))^3 ≤
        (5669876913470686435857721107532352811:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98032464126097111039309462828725538/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 194) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 194) ≤
        (((98032464582978262764516913580360388/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_194_value]
  have hL := validLogNode_sound (4660508686927235470987936845111062025/100000000000000000000000000000000000:ℚ) 5 5669876913470686435857716859524575484 5669876913470686435857721107532352811
    FearlessGridWitness.S log_receipt_node_194
  have hE := exp_actual_node_194
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_195_value :
    gridNode 195 = (((4753718860665780180407695582013283265/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 195
       (certifiedNodeIntegers.getD 617 0) =
       4753718860665780180407695582013283265 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_195 :
    (5758008150067296294247842389814497681:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 195))^3 ∧
    (Real.log (gridNode 195))^3 ≤
        (5758008150067296294247846681729040432:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97993510833657399624049736083520486/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 195) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 195) ≤
        (((97993511299491001404084365256113789/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_195_value]
  have hL := validLogNode_sound (4753718860665780180407695582013283265/100000000000000000000000000000000000:ℚ) 5 5758008150067296294247842389814497681 5758008150067296294247846681729040432
    FearlessGridWitness.S log_receipt_node_195
  have hE := exp_actual_node_195
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_196_value :
    gridNode 196 = (((4848793237879095784015849493653548930/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 196
       (certifiedNodeIntegers.getD 617 0) =
       4848793237879095784015849493653548930 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_196 :
    (5847047948107703753631143122508710995:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 196))^3 ∧
    (Real.log (gridNode 196))^3 ≤
        (5847047948107703753631147458555761039:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97953794420893737186997916883842837/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 196) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 196) ≤
        (((97953794895851434351112403169016731/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_196_value]
  have hL := validLogNode_sound (4848793237879095784015849493653548930/100000000000000000000000000000000000:ℚ) 5 5847047948107703753631143122508710995 5847047948107703753631147458555761039
    FearlessGridWitness.S log_receipt_node_196
  have hE := exp_actual_node_196
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_197_value :
    gridNode 197 = (((4945769102636677699696166483526619908/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 197
       (certifiedNodeIntegers.getD 617 0) =
       4945769102636677699696166483526619908 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_197 :
    (5937000966881364186320404571466850864:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 197))^3 ∧
    (Real.log (gridNode 197))^3 ≤
        (5937000966881364186320408951872150102:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97913300262874223936863564373581879/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 197) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 197) ≤
        (((97913300747130800311685199218281171/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_197_value]
  have hL := validLogNode_sound (4945769102636677699696166483526619908/100000000000000000000000000000000000:ℚ) 5 5937000966881364186320404571466850864 5937000966881364186320408951872150102
    FearlessGridWitness.S log_receipt_node_197
  have hE := exp_actual_node_197
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_198_value :
    gridNode 198 = (((5044684484689411253690089813197152306/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 198
       (certifiedNodeIntegers.getD 617 0) =
       5044684484689411253690089813197152306 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_198 :
    (6027871865677732964628412250548551007:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 198))^3 ∧
    (Real.log (gridNode 198))^3 ≤
        (6027871865677732964628416675537843247:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97872013467513616044653663827094522/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 198) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 198) ≤
        (((97872013961247045114897391806604809/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_198_value]
  have hL := validLogNode_sound (5044684484689411253690089813197152306/100000000000000000000000000000000000:ℚ) 5 6027871865677732964628412250548551007 6027871865677732964628416675537843247
    FearlessGridWitness.S log_receipt_node_198
  have hE := exp_actual_node_198
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_199_value :
    gridNode 199 = (((5145578174383199478763891609461095352/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 199
       (certifiedNodeIntegers.getD 617 0) =
       5145578174383199478763891609461095352 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_199 :
    (6119665303786265460867951673613433512:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 199))^3 ∧
    (Real.log (gridNode 199))^3 ≤
        (6119665303786265460867956143412476140:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97829918871229433751835041607368127/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 199) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 199) ≤
        (((97829919374620930392432454417443909/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_199_value]
  have hL := validLogNode_sound (5145578174383199478763891609461095352/100000000000000000000000000000000000:ℚ) 5 6119665303786265460867951673613433512 6119665303786265460867956143412476140
    FearlessGridWitness.S log_receipt_node_199
  have hE := exp_actual_node_199
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_192
#print axioms real_node_pair_193
#print axioms real_node_pair_194
#print axioms real_node_pair_195
#print axioms real_node_pair_196
#print axioms real_node_pair_197
#print axioms real_node_pair_198
#print axioms real_node_pair_199
end GPT6WitnessBridge
