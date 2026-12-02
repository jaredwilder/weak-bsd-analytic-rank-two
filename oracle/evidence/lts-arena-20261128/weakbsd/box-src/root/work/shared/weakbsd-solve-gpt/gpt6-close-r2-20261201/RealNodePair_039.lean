import GridOriginalIndex
import LogReceipt_039
import ExpReceipt_039
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 39, nodes 312 through 319.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_312_value :
    gridNode 312 = (((48222929485856609940908710322347735968/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 312
       (certifiedNodeIntegers.getD 617 0) =
       48222929485856609940908710322347735968 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_312 :
    (23584801382675645621239162393822004707:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 312))^3 ∧
    (Real.log (gridNode 312))^3 ≤
        (23584801382675645621239180008503304174:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((81414799323539703218963292564574684/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 312) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 312) ≤
        (((81414803249599924766246677557015289/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_312_value]
  have hL := validLogNode_sound (48222929485856609940908710322347735968/100000000000000000000000000000000000:ℚ) 8 23584801382675645621239162393822004707 23584801382675645621239180008503304174
    FearlessGridWitness.S log_receipt_node_312
  have hE := exp_actual_node_312
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_313_value :
    gridNode 313 = (((49187388075573742139726884528794690687/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 313
       (certifiedNodeIntegers.getD 617 0) =
       49187388075573742139726884528794690687 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_313 :
    (23812305944750807471982363829127227408:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 313))^3 ∧
    (Real.log (gridNode 313))^3 ≤
        (23812305944750807471982381666796065809:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((81080687754133924897209904314767709/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 313) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 313) ≤
        (((81080691742281276977489811634905858/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_313_value]
  have hL := validLogNode_sound (49187388075573742139726884528794690687/100000000000000000000000000000000000:ℚ) 8 23812305944750807471982363829127227408 23812305944750807471982381666796065809
    FearlessGridWitness.S log_receipt_node_313
  have hE := exp_actual_node_313
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_314_value :
    gridNode 314 = (((50171135837085216982521422219370584500/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 314
       (certifiedNodeIntegers.getD 617 0) =
       50171135837085216982521422219370584500 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_314 :
    (24041268864425500856627430785213896935:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 314))^3 ∧
    (Real.log (gridNode 314))^3 ≤
        (24041268864425500856627449164671405076:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((80741306456160408759868921183819586/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 314) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 314) ≤
        (((80741310507043564254322082553011208/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_314_value]
  have hL := validLogNode_sound (50171135837085216982521422219370584500/100000000000000000000000000000000000:ℚ) 8 24041268864425500856627430785213896935 24041268864425500856627449164671405076
    FearlessGridWitness.S log_receipt_node_314
  have hE := exp_actual_node_314
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_315_value :
    gridNode 315 = (((51174558553826921322171850663757996190/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 315
       (certifiedNodeIntegers.getD 617 0) =
       51174558553826921322171850663757996190 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_315 :
    (24271694800989181147487147933024426955:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 315))^3 ∧
    (Real.log (gridNode 315))^3 ≤
        (24271694800989181147487168020369128473:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((80396600948240069157918960822280735/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 315) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 315) ≤
        (((80396605062500737185023198748299025/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_315_value]
  have hL := validLogNode_sound (51174558553826921322171850663757996190/100000000000000000000000000000000000:ℚ) 8 24271694800989181147487147933024426955 24271694800989181147487168020369128473
    FearlessGridWitness.S log_receipt_node_315
  have hE := exp_actual_node_315
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_316_value :
    gridNode 316 = (((52198049724903459748615287677033156113/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 316
       (certifiedNodeIntegers.getD 617 0) =
       52198049724903459748615287677033156113 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_316 :
    (24503588413731303716874303446896642089:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 316))^3 ∧
    (Real.log (gridNode 316))^3 ≤
        (24503588413731303716874323734395746509:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((80046517367316252715517148815970185/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 316) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 316) ≤
        (((80046521545588455608868443667247256/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_316_value]
  have hL := validLogNode_sound (52198049724903459748615287677033156113/100000000000000000000000000000000000:ℚ) 9 24503588413731303716874303446896642089 24503588413731303716874323734395746509
    FearlessGridWitness.S log_receipt_node_316
  have hE := exp_actual_node_316
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_317_value :
    gridNode 317 = (((53242010719401528943587593430573819235/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 317
       (certifiedNodeIntegers.getD 617 0) =
       53242010719401528943587593430573819235 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_317 :
    (24736954361941323937101681411600025929:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 317))^3 ∧
    (Real.log (gridNode 317))^3 ≤
        (24736954361941323937101701827704191082:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((79691002530812104864828334711257180/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 317) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 317) ≤
        (((79691006773721428800691644694603092/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_317_value]
  have hL := validLogNode_sound (53242010719401528943587593430573819235/100000000000000000000000000000000000:ℚ) 9 24736954361941323937101681411600025929 24736954361941323937101701827704191082
    FearlessGridWitness.S log_receipt_node_317
  have hE := exp_actual_node_317
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_318_value :
    gridNode 318 = (((54306850933789559522459345299185295619/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 318
       (certifiedNodeIntegers.getD 617 0) =
       54306850933789559522459345299185295619 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_318 :
    (24971797304908697180482067269403524475:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 318))^3 ∧
    (Real.log (gridNode 318))^3 ≤
        (24971797304908697180482087814519085352:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((79330004001031192096309966600861281/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 318) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 318) ≤
        (((79330008309194010938617196001070364/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_318_value]
  have hL := validLogNode_sound (54306850933789559522459345299185295619/100000000000000000000000000000000000:ℚ) 9 24971797304908697180482067269403524475 24971797304908697180482087814519085352
    FearlessGridWitness.S log_receipt_node_318
  have hE := exp_actual_node_318
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_319_value :
    gridNode 319 = (((55392987952465350712908532205169001531/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 319
       (certifiedNodeIntegers.getD 617 0) =
       55392987952465350712908532205169001531 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_319 :
    (25208121901922878819328246534166773422:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 319))^3 ∧
    (Real.log (gridNode 319))^3 ≤
        (25208121901922878819328267208700065012:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((78963470151837045461732836653943983/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 319) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 319) ≤
        (((78963474525859717412391080866991420/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_319_value]
  have hL := validLogNode_sound (55392987952465350712908532205169001531/100000000000000000000000000000000000:ℚ) 9 25208121901922878819328246534166773422 25208121901922878819328267208700065012
    FearlessGridWitness.S log_receipt_node_319
  have hE := exp_actual_node_319
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_312
#print axioms real_node_pair_313
#print axioms real_node_pair_314
#print axioms real_node_pair_315
#print axioms real_node_pair_316
#print axioms real_node_pair_317
#print axioms real_node_pair_318
#print axioms real_node_pair_319
end GPT6WitnessBridge
