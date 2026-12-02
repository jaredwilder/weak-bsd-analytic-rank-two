import GridOriginalIndex
import LogReceipt_061
import ExpReceipt_061
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 61, nodes 488 through 495.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_488_value :
    gridNode 488 = (((1573561857132848797102853342456050787123/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 488
       (certifiedNodeIntegers.getD 617 0) =
       1573561857132848797102853342456050787123 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_488 :
    (90245988682228303220797487351203197101:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 488))^3 ∧
    (Real.log (gridNode 488))^3 ≤
        (90245988682228303220797557583921028036:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((121944512326868976200966739403631/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 488) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 488) ≤
        (((121944704214253233723257704079060/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_488_value]
  have hL := validLogNode_sound (1573561857132848797102853342456050787123/100000000000000000000000000000000000:ℚ) 13 90245988682228303220797487351203197101 90245988682228303220797557583921028036
    FearlessGridWitness.S log_receipt_node_488
  have hE := exp_actual_node_488
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_489_value :
    gridNode 489 = (((1605033094275505773044910409305171802865/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 489
       (certifiedNodeIntegers.getD 617 0) =
       1605033094275505773044910409305171802865 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_489 :
    (90801917239433748655165988646406716898:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 489))^3 ∧
    (Real.log (gridNode 489))^3 ≤
        (90801917239433748655166060185315210372:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((106631497035554669096060801680282/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 489) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 489) ≤
        (((106631668182773651740281074610730/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_489_value]
  have hL := validLogNode_sound (1605033094275505773044910409305171802865/100000000000000000000000000000000000:ℚ) 13 90801917239433748655165988646406716898 90801917239433748655166060185315210372
    FearlessGridWitness.S log_receipt_node_489
  have hE := exp_actual_node_489
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_490_value :
    gridNode 490 = (((1637133756161015888505808617491275238922/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 490
       (certifiedNodeIntegers.getD 617 0) =
       1637133756161015888505808617491275238922 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_490 :
    (91360124189182871150486603465708288423:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 490))^3 ∧
    (Real.log (gridNode 490))^3 ≤
        (91360124189182871150486679078054942654:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((92991492169103223853316577326359/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 490) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 490) ≤
        (((92991644408738707964107863619212/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_490_value]
  have hL := validLogNode_sound (1637133756161015888505808617491275238922/100000000000000000000000000000000000:ℚ) 13 91360124189182871150486603465708288423 91360124189182871150486679078054942654
    FearlessGridWitness.S log_receipt_node_490
  have hE := exp_actual_node_490
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_491_value :
    gridNode 491 = (((1669876431284236206275924789841100743700/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 491
       (certifiedNodeIntegers.getD 617 0) =
       1669876431284236206275924789841100743700 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_491 :
    (91920614190765126079072123553902590251:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 491))^3 ∧
    (Real.log (gridNode 491))^3 ≤
        (91920614190765126079072199744759649166:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((80874587937563726710575112779428/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 491) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 491) ≤
        (((80874722988244772415899261788029/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_491_value]
  have hL := validLogNode_sound (1669876431284236206275924789841100743700/100000000000000000000000000000000000:ℚ) 14 91920614190765126079072123553902590251 91920614190765126079072199744759649166
    FearlessGridWitness.S log_receipt_node_491
  have hE := exp_actual_node_491
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_492_value :
    gridNode 492 = (((1703273959909920930401443285637922758574/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 492
       (certifiedNodeIntegers.getD 617 0) =
       1703273959909920930401443285637922758574 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_492 :
    (92483391903469968813235331213664403657:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 492))^3 ∧
    (Real.log (gridNode 492))^3 ≤
        (92483391903469968813235407715187224530:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((70140413609675798004023945096194/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 492) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 492) ≤
        (((70140533078117580390308093494027/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_492_value]
  have hL := validLogNode_sound (1703273959909920930401443285637922758574/100000000000000000000000000000000000:ℚ) 14 92483391903469968813235331213664403657 92483391903469968813235407715187224530
    FearlessGridWitness.S log_receipt_node_492
  have hE := exp_actual_node_492
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_493_value :
    gridNode 493 = (((1737339439108119349009472151350681213745/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 493
       (certifiedNodeIntegers.getD 617 0) =
       1737339439108119349009472151350681213745 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_493 :
    (93048461986586854725289011691737911826:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 493))^3 ∧
    (Real.log (gridNode 493))^3 ≤
        (93048461986586854725289088504558570906:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((60657944442301591358450949998293/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 493) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 493) ≤
        (((60658049825832309653730676077683/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_493_value]
  have hL := validLogNode_sound (1737339439108119349009472151350681213745/100000000000000000000000000000000000:ℚ) 14 93048461986586854725289011691737911826 93048461986586854725289088504558570906
    FearlessGridWitness.S log_receipt_node_493
  have hE := exp_actual_node_493
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_494_value :
    gridNode 494 = (((1772086227890281735989661594377694838019/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 494
       (certifiedNodeIntegers.getD 617 0) =
       1772086227890281735989661594377694838019 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_494 :
    (93615829099405239187545950501982749739:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 494))^3 ∧
    (Real.log (gridNode 494))^3 ≤
        (93615829099405239187546027626733324156:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((52305269337498003820847702106808/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 494) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 494) ≤
        (((52305362027027569788051642864979/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_494_value]
  have hL := validLogNode_sound (1772086227890281735989661594377694838019/100000000000000000000000000000000000:ℚ) 14 93615829099405239187545950501982749739 93615829099405239187546027626733324156
    FearlessGridWitness.S log_receipt_node_494
  have hE := exp_actual_node_494
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_495_value :
    gridNode 495 = (((1807527952448087370709454826265248734779/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 495
       (certifiedNodeIntegers.getD 617 0) =
       1807527952448087370709454826265248734779 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_495 :
    (94185497901214577572318933158258553271:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 495))^3 ∧
    (Real.log (gridNode 495))^3 ≤
        (94185497901214577572319010595571120126:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((44969323225823909420916485488623/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 495) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 495) ≤
        (((44969404509206103741189211792669/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_495_value]
  have hL := validLogNode_sound (1807527952448087370709454826265248734779/100000000000000000000000000000000000:ℚ) 14 94185497901214577572318933158258553271 94185497901214577572319010595571120126
    FearlessGridWitness.S log_receipt_node_495
  have hE := exp_actual_node_495
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_488
#print axioms real_node_pair_489
#print axioms real_node_pair_490
#print axioms real_node_pair_491
#print axioms real_node_pair_492
#print axioms real_node_pair_493
#print axioms real_node_pair_494
#print axioms real_node_pair_495
end GPT6WitnessBridge
