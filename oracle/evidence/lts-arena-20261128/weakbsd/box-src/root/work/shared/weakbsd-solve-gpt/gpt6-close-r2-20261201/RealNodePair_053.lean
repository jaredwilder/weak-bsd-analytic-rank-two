import GridOriginalIndex
import LogReceipt_053
import ExpReceipt_053
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 53, nodes 424 through 431.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_424_value :
    gridNode 424 = (((443070491577498333167645542365272169514/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 424
       (certifiedNodeIntegers.getD 617 0) =
       443070491577498333167645542365272169514 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_424 :
    (59192408426450245168550085379326874097:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 424))^3 ∧
    (Real.log (gridNode 424))^3 ≤
        (59192408426450245168550134078860055368:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((15119789545679666725349991137961786/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 424) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 424) ≤
        (((15119796244813737372163435790156446/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_424_value]
  have hL := validLogNode_sound (443070491577498333167645542365272169514/100000000000000000000000000000000000:ℚ) 12 59192408426450245168550085379326874097 59192408426450245168550134078860055368
    FearlessGridWitness.S log_receipt_node_424
  have hE := exp_actual_node_424
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_425_value :
    gridNode 425 = (((451931901409048299830998453212577612904/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 425
       (certifiedNodeIntegers.getD 617 0) =
       451931901409048299830998453212577612904 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_425 :
    (59612211182927533112577014822599789789:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 425))^3 ∧
    (Real.log (gridNode 425))^3 ≤
        (59612211182927533112577063752118640062:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((14559171476058611005949546512467955/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 425) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 425) ≤
        (((14559178055814145922100806984463527/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_425_value]
  have hL := validLogNode_sound (451931901409048299830998453212577612904/100000000000000000000000000000000000:ℚ) 12 59612211182927533112577014822599789789 59612211182927533112577063752118640062
    FearlessGridWitness.S log_receipt_node_425
  have hE := exp_actual_node_425
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_426_value :
    gridNode 426 = (((460970539437229265827618422276829165162/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 426
       (certifiedNodeIntegers.getD 617 0) =
       460970539437229265827618422276829165162 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_426 :
    (60033994137423354289537787655678674537:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 426))^3 ∧
    (Real.log (gridNode 426))^3 ≤
        (60033994137423354289537836815724974182:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((14008750303560857245824882483148221/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 426) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 426) ≤
        (((14008756761183529906511575601942335/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_426_value]
  have hL := validLogNode_sound (460970539437229265827618422276829165162/100000000000000000000000000000000000:ℚ) 12 60033994137423354289537787655678674537 60033994137423354289537836815724974182
    FearlessGridWitness.S log_receipt_node_426
  have hE := exp_actual_node_426
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_427_value :
    gridNode 427 = (((470189950225973851144170790722365748465/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 427
       (certifiedNodeIntegers.getD 617 0) =
       470189950225973851144170790722365748465 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_427 :
    (60457761949227164071745189392423164144:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 427))^3 ∧
    (Real.log (gridNode 427))^3 ≤
        (60457761949227164071745238783538693507:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((13468752803530866347730007462177613/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 427) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 427) ≤
        (((13468759136404565472521837614504565/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_427_value]
  have hL := validLogNode_sound (470189950225973851144170790722365748465/100000000000000000000000000000000000:ℚ) 12 60457761949227164071745189392423164144 60457761949227164071745238783538693507
    FearlessGridWitness.S log_receipt_node_427
  have hE := exp_actual_node_427
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_428_value :
    gridNode 428 = (((479593749230493328167054206536813063434/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 428
       (certifiedNodeIntegers.getD 617 0) =
       479593749230493328167054206536813063434 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_428 :
    (60883519277628417831512005546692894182:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 428))^3 ∧
    (Real.log (gridNode 428))^3 ≤
        (60883519277628417831512055169419433188:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((12939393782594011017793281238660593/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 428) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 428) ≤
        (((12939399988247876078072746148879690/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_428_value]
  have hL := validLogNode_sound (479593749230493328167054206536813063434/100000000000000000000000000000000000:ℚ) 12 60883519277628417831512005546692894182 60883519277628417831512055169419433188
    FearlessGridWitness.S log_receipt_node_428
  have hE := exp_actual_node_428
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_429_value :
    gridNode 429 = (((489185624215103194730395290667549324702/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 429
       (certifiedNodeIntegers.getD 617 0) =
       489185624215103194730395290667549324702 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_429 :
    (61311270781916570941151021632347500424:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 429))^3 ∧
    (Real.log (gridNode 429))^3 ≤
        (61311270781916570941151071487226829004:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((12420875494447514181836228157602946/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 429) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 429) ≤
        (((12420881570562732405208734228256998/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_429_value]
  have hL := validLogNode_sound (489185624215103194730395290667549324702/100000000000000000000000000000000000:ℚ) 12 61311270781916570941151021632347500424 61311270781916570941151071487226829004
    FearlessGridWitness.S log_receipt_node_429
  have hE := exp_actual_node_429
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_430_value :
    gridNode 430 = (((498969336699405258625003196480900311196/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 430
       (certifiedNodeIntegers.getD 617 0) =
       498969336699405258625003196480900311196 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_430 :
    (61741021121381078772975023163246618035:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 430))^3 ∧
    (Real.log (gridNode 430))^3 ≤
        (61741021121381078772975073250820516745:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((11913387077225186884422875371266348/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 430) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 430) ≤
        (((11913393021641517691354159362095538/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_430_value]
  have hL := validLogNode_sound (498969336699405258625003196480900311196/100000000000000000000000000000000000:ℚ) 12 61741021121381078772975023163246618035 61741021121381078772975073250820516745
    FearlessGridWitness.S log_receipt_node_430
  have hE := exp_actual_node_430
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_431_value :
    gridNode 431 = (((508948723433393363797503260410518317419/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 431
       (certifiedNodeIntegers.getD 617 0) =
       508948723433393363797503260410518317419 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_431 :
    (62172774955311396699296795653249882779:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 431))^3 ∧
    (Real.log (gridNode 431))^3 ≤
        (62172774955311396699296845974060131559:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((11417104015322955001801535746172607/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 431) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 431) ≤
        (((11417109826044947586333777950176290/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_431_value]
  have hL := validLogNode_sound (508948723433393363797503260410518317419/100000000000000000000000000000000000:ℚ) 12 62172774955311396699296795653249882779 62172774955311396699296845974060131559
    FearlessGridWitness.S log_receipt_node_431
  have hE := exp_actual_node_431
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_424
#print axioms real_node_pair_425
#print axioms real_node_pair_426
#print axioms real_node_pair_427
#print axioms real_node_pair_428
#print axioms real_node_pair_429
#print axioms real_node_pair_430
#print axioms real_node_pair_431
end GPT6WitnessBridge
