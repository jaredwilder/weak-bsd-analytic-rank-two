import GridOriginalIndex
import LogReceipt_035
import ExpReceipt_035
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 35, nodes 280 through 287.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_280_value :
    gridNode 280 = (((25588692378385683907349299078143275440/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 280
       (certifiedNodeIntegers.getD 617 0) =
       25588692378385683907349299078143275440 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_280 :
    (17046787020722168377933360413954798764:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 280))^3 ∧
    (Real.log (gridNode 280))^3 ≤
        (17046787020722168377933374521849998939:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((89663611428970134785604084248209365/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 280) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 280) ≤
        (((89663613723344734531650464278109086/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_280_value]
  have hL := validLogNode_sound (25588692378385683907349299078143275440/100000000000000000000000000000000000:ℚ) 7 17046787020722168377933360413954798764 17046787020722168377933374521849998939
    FearlessGridWitness.S log_receipt_node_280
  have hE := exp_actual_node_280
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_281_value :
    gridNode 281 = (((26100466225953397585496285059706140948/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 281
       (certifiedNodeIntegers.getD 617 0) =
       26100466225953397585496285059706140948 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_281 :
    (17230084244444757724967606419804989837:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 281))^3 ∧
    (Real.log (gridNode 281))^3 ≤
        (17230084244444757724967620679638855442:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((89468169474381151412141425480640538/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 281) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 281) ≤
        (((89468171809542117550496239308927868/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_281_value]
  have hL := validLogNode_sound (26100466225953397585496285059706140948/100000000000000000000000000000000000:ℚ) 8 17230084244444757724967606419804989837 17230084244444757724967620679638855442
    FearlessGridWitness.S log_receipt_node_281
  have hE := exp_actual_node_281
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_282_value :
    gridNode 282 = (((26622475550472465537206210760900263766/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 282
       (certifiedNodeIntegers.getD 617 0) =
       26622475550472465537206210760900263766 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_282 :
    (17414690728504306691894581870222308279:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 282))^3 ∧
    (Real.log (gridNode 282))^3 ≤
        (17414690728504306691894596231730246737:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((89269257549390708148172112715857405/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 282) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 282) ≤
        (((89269259925959366300726162987275157/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_282_value]
  have hL := validLogNode_sound (26622475550472465537206210760900263766/100000000000000000000000000000000000:ℚ) 8 17414690728504306691894581870222308279 17414690728504306691894596231730246737
    FearlessGridWitness.S log_receipt_node_282
  have hE := exp_actual_node_282
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_283_value :
    gridNode 283 = (((27154925061481914847950334976118269041/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 283
       (certifiedNodeIntegers.getD 617 0) =
       27154925061481914847950334976118269041 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_283 :
    (17600611132190270651027072228697425569:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 283))^3 ∧
    (Real.log (gridNode 283))^3 ≤
        (17600611132190270651027086692240623547:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((89066822969617795845221716815968596/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 283) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 283) ≤
        (((89066825388220731887959659493001064/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_283_value]
  have hL := validLogNode_sound (27154925061481914847950334976118269041/100000000000000000000000000000000000:ℚ) 8 17600611132190270651027072228697425569 17600611132190270651027086692240623547
    FearlessGridWitness.S log_receipt_node_283
  have hE := exp_actual_node_283
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_284_value :
    gridNode 284 = (((27698023562711553144909341675640634421/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 284
       (certifiedNodeIntegers.getD 617 0) =
       27698023562711553144909341675640634421 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_284 :
    (17787850114792104974677863009089977100:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 284))^3 ∧
    (Real.log (gridNode 284))^3 ≤
        (17787850114792104974677877575029621445:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((88860812612558097589565989504159597/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 284) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 284) ≤
        (((88860815073827013220038196605557299/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_284_value]
  have hL := validLogNode_sound (27698023562711553144909341675640634421/100000000000000000000000000000000000:ℚ) 8 17787850114792104974677863009089977100 17787850114792104974677877575029621445
    FearlessGridWitness.S log_receipt_node_284
  have hE := exp_actual_node_284
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_285_value :
    gridNode 285 = (((28251984033965784207807528509153447109/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 285
       (certifiedNodeIntegers.getD 617 0) =
       28251984033965784207807528509153447109 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_285 :
    (17976412335599265035159739725259598532:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 285))^3 ∧
    (Real.log (gridNode 285))^3 ≤
        (17976412335599265035159754393956876102:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((88651172930228332226789900041312785/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 285) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 285) ≤
        (((88651175434799889823498129959486890/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_285_value]
  have hL := validLogNode_sound (28251984033965784207807528509153447109/100000000000000000000000000000000000:ℚ) 8 17976412335599265035159739725259598532 17976412335599265035159754393956876102
    FearlessGridWitness.S log_receipt_node_285
  have hE := exp_actual_node_285
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_286_value :
    gridNode 286 = (((28817023714645099891963679079336516051/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 286
       (certifiedNodeIntegers.getD 617 0) =
       28817023714645099891963679079336516051 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_286 :
    (18166302453901206204785487891065925442:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 286))^3 ∧
    (Real.log (gridNode 286))^3 ≤
        (18166302453901206204785502662882022897:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((88437849962731767625424870117794749/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 286) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 286) ≤
        (((88437852511247423994009358454457082/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_286_value]
  have hL := validLogNode_sound (28817023714645099891963679079336516051/100000000000000000000000000000000000:ℚ) 8 18166302453901206204785487891065925442 18166302453901206204785502662882022897
    FearlessGridWitness.S log_receipt_node_286
  have hE := exp_actual_node_286
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_287_value :
    gridNode 287 = (((29393364188938001889802952660923246372/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 287
       (certifiedNodeIntegers.getD 617 0) =
       29393364188938001889802952660923246372 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_287 :
    (18357525128987383855867893020368593492:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 287))^3 ∧
    (Real.log (gridNode 287))^3 ≤
        (18357525128987383855867907895664697498:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((88220789352779499452121173558037554/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 287) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 287) ≤
        (((88220791945885328044004891579830527/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_287_value]
  have hL := validLogNode_sound (29393364188938001889802952660923246372/100000000000000000000000000000000000:ℚ) 8 18357525128987383855867893020368593492 18357525128987383855867907895664697498
    FearlessGridWitness.S log_receipt_node_287
  have hE := exp_actual_node_287
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_280
#print axioms real_node_pair_281
#print axioms real_node_pair_282
#print axioms real_node_pair_283
#print axioms real_node_pair_284
#print axioms real_node_pair_285
#print axioms real_node_pair_286
#print axioms real_node_pair_287
end GPT6WitnessBridge
