import GridOriginalIndex
import LogReceipt_054
import ExpReceipt_054
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 54, nodes 432 through 439.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_432_value :
    gridNode 432 = (((519127697902061231073453325618728683767/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 432
       (certifiedNodeIntegers.getD 617 0) =
       519127697902061231073453325618728683767 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_432 :
    (62606536942996980092429124616216930462:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 432))^3 ∧
    (Real.log (gridNode 432))^3 ≤
        (62606536942996980092429175170805309225:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((10932187628582930161138591054449777/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 432) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 432) ≤
        (((10932193303785799898162124004641486/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_432_value]
  have hL := validLogNode_sound (519127697902061231073453325618728683767/100000000000000000000000000000000000:ℚ) 12 62606536942996980092429124616216930462 62606536942996980092429175170805309225
    FearlessGridWitness.S log_receipt_node_432
  have hE := exp_actual_node_432
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_433_value :
    gridNode 433 = (((529510251860102455694922392131103257442/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 433
       (certifiedNodeIntegers.getD 617 0) =
       529510251860102455694922392131103257442 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_433 :
    (63042311743727284324684795566007396223:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 433))^3 ∧
    (Real.log (gridNode 433))^3 ≤
        (63042311743727284324684846354915685325:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((10458784591727605928938289909394701/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 433) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 433) ≤
        (((10458790129762735468240469423635317/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_433_value]
  have hL := validLogNode_sound (529510251860102455694922392131103257442/100000000000000000000000000000000000:ℚ) 12 63042311743727284324684795566007396223 63042311743727284324684846354915685325
    FearlessGridWitness.S log_receipt_node_433
  have hE := exp_actual_node_433
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_434_value :
    gridNode 434 = (((540100456897304504808820839973725322590/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 434
       (certifiedNodeIntegers.getD 617 0) =
       540100456897304504808820839973725322590 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_434 :
    (63480104016791764768376594016480915833:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 434))^3 ∧
    (Real.log (gridNode 434))^3 ≤
        (63480104016791764768376645040250895644:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((9997026486911572536064903439760595/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 434) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 434) ≤
        (((9997031886311603840540848436268772/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_434_value]
  have hL := validLogNode_sound (540100456897304504808820839973725322590/100000000000000000000000000000000000:ℚ) 12 63480104016791764768376594016480915833 63480104016791764768376645040250895644
    FearlessGridWitness.S log_receipt_node_434
  have hE := exp_actual_node_434
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_435_value :
    gridNode 435 = (((550902466035250594904997256773199829041/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 435
       (certifiedNodeIntegers.getD 617 0) =
       550902466035250594904997256773199829041 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_435 :
    (63919918421479876795817305481497125113:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 435))^3 ∧
    (Real.log (gridNode 435))^3 ≤
        (63919918421479876795817356740670575322:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((9547029392214943683860776422101687/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 435) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 435) ≤
        (((9547034651698427897170663689298082/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_435_value]
  have hL := validLogNode_sound (550902466035250594904997256773199829041/100000000000000000000000000000000000:ℚ) 12 63919918421479876795817305481497125113 63919918421479876795817356740670575322
    FearlessGridWitness.S log_receipt_node_435
  have hE := exp_actual_node_435
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_436_value :
    gridNode 436 = (((561920515355955606803097201908663825621/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 436
       (certifiedNodeIntegers.getD 617 0) =
       561920515355955606803097201908663825621 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_436 :
    (64361759617081075779319715474915659167:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 436))^3 ∧
    (Real.log (gridNode 436))^3 ≤
        (64361759617081075779319766970034360135:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((9108893508839570114927970487546347/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 436) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 436) ≤
        (((9108898627315143012659175993317286/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_436_value]
  have hL := validLogNode_sound (561920515355955606803097201908663825621/100000000000000000000000000000000000:ℚ) 12 64361759617081075779319715474915659167 64361759617081075779319766970034360135
    FearlessGridWitness.S log_receipt_node_436
  have hE := exp_actual_node_436
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_437_value :
    gridNode 437 = (((573158925663074718939159145946837102133/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 437
       (certifiedNodeIntegers.getD 617 0) =
       573158925663074718939159145946837102133 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_437 :
    (64805632262884817091196609510596153807:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 437))^3 ∧
    (Real.log (gridNode 437))^3 ≤
        (64805632262884817091196661242201885903:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((8682702829685277860204888097185762/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 437) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 437) ≤
        (((8682707806255329756993551071101431/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_437_value]
  have hL := validLogNode_sound (573158925663074718939159145946837102133/100000000000000000000000000000000000:ℚ) 12 64805632262884817091196609510596153807 64805632262884817091196661242201885903
    FearlessGridWitness.S log_receipt_node_437
  have hE := exp_actual_node_437
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_438_value :
    gridNode 438 = (((584622104176336213317942328865773844175/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 438
       (certifiedNodeIntegers.getD 617 0) =
       584622104176336213317942328865773844175 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_438 :
    (65251541018180556103760773102398244826:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 438))^3 ∧
    (Real.log (gridNode 438))^3 ≤
        (65251541018180556103760825071032787729:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((8268524851878141620673602137384606/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 438) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 438) ≤
        (((8268529685841951980910952105656555/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_438_value]
  have hL := validLogNode_sound (584622104176336213317942328865773844175/100000000000000000000000000000000000:ℚ) 12 65251541018180556103760773102398244826 65251541018180556103760825071032787729
    FearlessGridWitness.S log_receipt_node_438
  have hE := exp_actual_node_438
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_439_value :
    gridNode 439 = (((596314546259862937584301175443089321058/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 439
       (certifiedNodeIntegers.getD 617 0) =
       596314546259862937584301175443089321058 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_439 :
    (65699490542257748189324991764181567345:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 439))^3 ∧
    (Real.log (gridNode 439))^3 ≤
        (65699490542257748189325043970386701425:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((7866410335695656586288606175492923/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 439) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 439) ≤
        (((7866415026551965223326781027617629/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_439_value]
  have hL := validLogNode_sound (596314546259862937584301175443089321058/100000000000000000000000000000000000:ℚ) 12 65699490542257748189324991764181567345 65699490542257748189325043970386701425
    FearlessGridWitness.S log_receipt_node_439
  have hE := exp_actual_node_439
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_432
#print axioms real_node_pair_433
#print axioms real_node_pair_434
#print axioms real_node_pair_435
#print axioms real_node_pair_436
#print axioms real_node_pair_437
#print axioms real_node_pair_438
#print axioms real_node_pair_439
end GPT6WitnessBridge
