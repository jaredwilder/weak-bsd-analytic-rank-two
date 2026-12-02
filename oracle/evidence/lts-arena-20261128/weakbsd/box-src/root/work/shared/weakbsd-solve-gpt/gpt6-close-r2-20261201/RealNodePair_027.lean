import GridOriginalIndex
import LogReceipt_027
import ExpReceipt_027
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 27, nodes 216 through 223.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_216_value :
    gridNode 216 = (((7205051685463895623125577440789572363/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 216
       (certifiedNodeIntegers.getD 617 0) =
       7205051685463895623125577440789572363 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_216 :
    (7825817117874622511553640577027115840:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 216))^3 ∧
    (Real.log (gridNode 216))^3 ≤
        (7825817117874622511553646896350663244:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96974616412788174062268884005428428/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 216) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 216) ≤
        (((96974617111495300011553547899638452/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_216_value]
  have hL := validLogNode_sound (7205051685463895623125577440789572363/100000000000000000000000000000000000:ℚ) 6 7825817117874622511553640577027115840 7825817117874622511553646896350663244
    FearlessGridWitness.S log_receipt_node_216
  have hE := exp_actual_node_216
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_217_value :
    gridNode 217 = (((7349152719173173535588088989605363810/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 217
       (certifiedNodeIntegers.getD 617 0) =
       7349152719173173535588088989605363810 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_217 :
    (7935013002098970596047074252060114005:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 217))^3 ∧
    (Real.log (gridNode 217))^3 ≤
        (7935013002098970596047080630031361514:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96915051708937559404941203012594840/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 217) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 217) ≤
        (((96915052421181077817681578293319218/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_217_value]
  have hL := validLogNode_sound (7349152719173173535588088989605363810/100000000000000000000000000000000000:ℚ) 6 7935013002098970596047074252060114005 7935013002098970596047080630031361514
    FearlessGridWitness.S log_receipt_node_217
  have hE := exp_actual_node_217
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_218_value :
    gridNode 218 = (((7496135773556637006299850769397471086/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 218
       (certifiedNodeIntegers.getD 617 0) =
       7496135773556637006299850769397471086 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_218 :
    (8045219952135134472414964434364456947:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 218))^3 ∧
    (Real.log (gridNode 218))^3 ≤
        (8045219952135134472414970871254294574:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96854333402184383520152486275252688/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 218) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 218) ≤
        (((96854334128217619681470199904978151/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_218_value]
  have hL := validLogNode_sound (7496135773556637006299850769397471086/100000000000000000000000000000000000:ℚ) 6 8045219952135134472414964434364456947 8045219952135134472414970871254294574
    FearlessGridWitness.S log_receipt_node_218
  have hE := exp_actual_node_218
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_219_value :
    gridNode 219 = (((7646058489027769746425847784785420507/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 219
       (certifiedNodeIntegers.getD 617 0) =
       7646058489027769746425847784785420507 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_219 :
    (8156442627272569512970096637799780121:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 219))^3 ∧
    (Real.log (gridNode 219))^3 ≤
        (8156442627272569512970103133879098045:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96792439918622960807948267359447511/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 219) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 219) ≤
        (((96792440658703620550795729438326946/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_219_value]
  have hL := validLogNode_sound (7646058489027769746425847784785420507/100000000000000000000000000000000000:ℚ) 6 8156442627272569512970096637799780121 8156442627272569512970103133879098045
    FearlessGridWitness.S log_receipt_node_219
  have hE := exp_actual_node_219
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_220_value :
    gridNode 220 = (((7798979658808325141354364740481128917/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 220
       (certifiedNodeIntegers.getD 617 0) =
       7798979658808325141354364740481128917 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_220 :
    (8268685686800731090025256376225719160:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 220))^3 ∧
    (Real.log (gridNode 220))^3 ≤
        (8268685686800731090025262931765407393:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96729349311907403503960058961282834/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 220) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 220) ≤
        (((96729350066297634139027988963478553/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_220_value]
  have hL := validLogNode_sound (7798979658808325141354364740481128917/100000000000000000000000000000000000:ℚ) 6 8268685686800731090025256376225719160 8268685686800731090025262931765407393
    FearlessGridWitness.S log_receipt_node_220
  have hE := exp_actual_node_220
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_221_value :
    gridNode 221 = (((7954959251984491644181452035290751495/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 221
       (certifiedNodeIntegers.getD 617 0) =
       7954959251984491644181452035290751495 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_221 :
    (8381953790009074575893229163501909686:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 221))^3 ∧
    (Real.log (gridNode 221))^3 ≤
        (8381953790009074575893235778772858249:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96665039258098254728647037504677193/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 221) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 221) ≤
        (((96665040027064706176848238711023328/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_221_value]
  have hL := validLogNode_sound (7954959251984491644181452035290751495/100000000000000000000000000000000000:ℚ) 6 8381953790009074575893229163501909686 8381953790009074575893235778772858249
    FearlessGridWitness.S log_receipt_node_221
  have hE := exp_actual_node_221
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_222_value :
    gridNode 222 = (((8114058437024181477065081075996566524/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 222
       (certifiedNodeIntegers.getD 617 0) =
       8114058437024181477065081075996566524 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_222 :
    (8496251596187055342886800513487987168:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 222))^3 ∧
    (Real.log (gridNode 222))^3 ≤
        (8496251596187055342886807188761086240:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96599487050493409848623966472121821/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 222) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 222) ≤
        (((96599487834307295942844015407225335/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_222_value]
  have hL := validLogNode_sound (8114058437024181477065081075996566524/100000000000000000000000000000000000:ℚ) 6 8496251596187055342886800513487987168 8496251596187055342886807188761086240
    FearlessGridWitness.S log_receipt_node_222
  have hE := exp_actual_node_222
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_223_value :
    gridNode 223 = (((8276339605764665106606382697516497854/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 223
       (certifiedNodeIntegers.getD 617 0) =
       8276339605764665106606382697516497854 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_223 :
    (8611583764624128763318755940043587229:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 223))^3 ∧
    (Real.log (gridNode 223))^3 ≤
        (8611583764624128763318762675589726820:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((96532669594446220732111838288193335/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 223) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 223) ≤
        (((96532670393383380652959172086949019/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_223_value]
  have hL := validLogNode_sound (8276339605764665106606382697516497854/100000000000000000000000000000000000:ℚ) 6 8611583764624128763318755940043587229 8611583764624128763318762675589726820
    FearlessGridWitness.S log_receipt_node_223
  have hE := exp_actual_node_223
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_216
#print axioms real_node_pair_217
#print axioms real_node_pair_218
#print axioms real_node_pair_219
#print axioms real_node_pair_220
#print axioms real_node_pair_221
#print axioms real_node_pair_222
#print axioms real_node_pair_223
end GPT6WitnessBridge
