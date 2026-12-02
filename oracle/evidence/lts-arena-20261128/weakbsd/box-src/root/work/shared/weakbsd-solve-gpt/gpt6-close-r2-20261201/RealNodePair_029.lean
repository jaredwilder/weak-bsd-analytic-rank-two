import GridOriginalIndex
import LogReceipt_029
import ExpReceipt_029
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 29, nodes 232 through 239.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_232_value :
    gridNode 232 = (((9890991958243857673999344863032553880/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 232
       (certifiedNodeIntegers.getD 617 0) =
       9890991958243857673999344863032553880 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_232 :
    (9696888364977095383543248011512373101:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 232))^3 ∧
    (Real.log (gridNode 232))^3 ≤
        (9696888364977095383543255301705930976:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95870366974156463291251198275088435/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 232) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 232) ≤
        (((95870367922409496756101851678179466/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_232_value]
  have hL := validLogNode_sound (9890991958243857673999344863032553880/100000000000000000000000000000000000:ℚ) 6 9696888364977095383543248011512373101 9696888364977095383543255301705930976
    FearlessGridWitness.S log_receipt_node_232
  have hE := exp_actual_node_232
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_233_value :
    gridNode 233 = (((10088811797408734827479331760293204957/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 233
       (certifiedNodeIntegers.getD 617 0) =
       10088811797408734827479331760293204957 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_233 :
    (9822820416925140815562247466043152197:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 233))^3 ∧
    (Real.log (gridNode 233))^3 ≤
        (9822820416925140815562254819218654550:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95789537766111281137877293923188033/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 233) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 233) ≤
        (((95789538732513904695877420677259593/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_233_value]
  have hL := validLogNode_sound (10088811797408734827479331760293204957/100000000000000000000000000000000000:ℚ) 6 9822820416925140815562247466043152197 9822820416925140815562254819218654550
    FearlessGridWitness.S log_receipt_node_233
  have hE := exp_actual_node_233
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_234_value :
    gridNode 234 = (((10290588033356909524028918395499069056/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 234
       (certifiedNodeIntegers.getD 617 0) =
       10290588033356909524028918395499069056 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_234 :
    (9949838083316287996460271649599423791:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 234))^3 ∧
    (Real.log (gridNode 234))^3 ≤
        (9949838083316287996460279066027782139:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95707162179441534992754271510269457/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 234) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 234) ≤
        (((95707163164324517890576838170795012/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_234_value]
  have hL := validLogNode_sound (10290588033356909524028918395499069056/100000000000000000000000000000000000:ℚ) 6 9949838083316287996460271649599423791 9949838083316287996460279066027782139
    FearlessGridWitness.S log_receipt_node_234
  have hE := exp_actual_node_234
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_235_value :
    gridNode 235 = (((10496399794024047714509496763409050437/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 235
       (certifiedNodeIntegers.getD 617 0) =
       10496399794024047714509496763409050437 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_235 :
    (10077946023439992298550106076040700838:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 235))^3 ∧
    (Real.log (gridNode 235))^3 ≤
        (10077946023439992298550113555992949638:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95623212060056994876569552192151721/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 235) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 235) ≤
        (((95623213063756463515285067272500296/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_235_value]
  have hL := validLogNode_sound (10496399794024047714509496763409050437/100000000000000000000000000000000000:ℚ) 6 10077946023439992298550106076040700838 10077946023439992298550113555992949638
    FearlessGridWitness.S log_receipt_node_235
  have hE := exp_actual_node_235
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_236_value :
    gridNode 236 = (((10706327789904528668799686698677231445/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 236
       (certifiedNodeIntegers.getD 617 0) =
       10706327789904528668799686698677231445 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_236 :
    (10207148896585709094144536259225866567:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 236))^3 ∧
    (Real.log (gridNode 236))^3 ≤
        (10207148896585709094144543802973794664:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95537658799047051938795177140075803/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 236) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 236) ≤
        (((95537659821904548796973359456655429/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_236_value]
  have hL := validLogNode_sound (10706327789904528668799686698677231445/100000000000000000000000000000000000:ℚ) 6 10207148896585709094144536259225866567 10207148896585709094144543802973794664
    FearlessGridWitness.S log_receipt_node_236
  have hE := exp_actual_node_236
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_237_value :
    gridNode 237 = (((10920454345702619242175680432650776073/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 237
       (certifiedNodeIntegers.getD 617 0) =
       10920454345702619242175680432650776073 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_237 :
    (10337451362042893755556347713010284229:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 237))^3 ∧
    (Real.log (gridNode 237))^3 ≤
        (10337451362042893755556355320829965541:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95450473327730981067308850663458752/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 237) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 237) ≤
        (((95450474370093523010036856204924144/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_237_value]
  have hL := validLogNode_sound (10920454345702619242175680432650776073/100000000000000000000000000000000000:ℚ) 6 10337451362042893755556347713010284229 10337451362042893755556355320829965541
    FearlessGridWitness.S log_receipt_node_237
  have hE := exp_actual_node_237
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_238_value :
    gridNode 238 = (((11138863432616671627019194041303791594/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 238
       (certifiedNodeIntegers.getD 617 0) =
       11138863432616671627019194041303791594 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_238 :
    (10468858079101001655098325951230981880:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 238))^3 ∧
    (Real.log (gridNode 238))^3 ≤
        (10468858079101001655098333623421171051:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95361626112763217744702970308239072/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 238) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 238) ≤
        (((95361627174983353642986797639921109/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_238_value]
  have hL := validLogNode_sound (11138863432616671627019194041303791594/100000000000000000000000000000000000:ℚ) 6 10468858079101001655098325951230981880 10468858079101001655098333623421171051
    FearlessGridWitness.S log_receipt_node_238
  have hE := exp_actual_node_238
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_239_value :
    gridNode 239 = (((11361640701269005059559577922129867425/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 239
       (certifiedNodeIntegers.getD 617 0) =
       11361640701269005059559577922129867425 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_239 :
    (10601373707049488165083256487635600418:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 239))^3 ∧
    (Real.log (gridNode 239))^3 ≤
        (10601373707049488165083264224607436473:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95271087151300175097983488649716727/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 239) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 239) ≤
        (((95271088233736042679465800754409776/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_239_value]
  have hL := validLogNode_sound (11361640701269005059559577922129867425/100000000000000000000000000000000000:ℚ) 6 10601373707049488165083256487635600418 10601373707049488165083264224607436473
    FearlessGridWitness.S log_receipt_node_239
  have hE := exp_actual_node_239
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_232
#print axioms real_node_pair_233
#print axioms real_node_pair_234
#print axioms real_node_pair_235
#print axioms real_node_pair_236
#print axioms real_node_pair_237
#print axioms real_node_pair_238
#print axioms real_node_pair_239
end GPT6WitnessBridge
