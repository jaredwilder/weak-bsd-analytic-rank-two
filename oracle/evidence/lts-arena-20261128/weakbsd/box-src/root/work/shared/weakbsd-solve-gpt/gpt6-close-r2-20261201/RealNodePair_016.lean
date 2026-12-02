import GridOriginalIndex
import LogReceipt_016
import ExpReceipt_016
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 16, nodes 128 through 135.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_128_value :
    gridNode 128 = (((1261310425704129504822611571765539225/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 128
       (certifiedNodeIntegers.getD 617 0) =
       1261310425704129504822611571765539225 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_128 :
    (1628539699985492750460992522899421240:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 128))^3 ∧
    (Real.log (gridNode 128))^3 ≤
        (1628539699985492750460993632465148133:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99463645500899416613798229883681501/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 128) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 128) ≤
        (((99463645626353949741740853665910379/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_128_value]
  have hL := validLogNode_sound (1261310425704129504822611571765539225/100000000000000000000000000000000000:ℚ) 3 1628539699985492750460992522899421240 1628539699985492750460993632465148133
    FearlessGridWitness.S log_receipt_node_128
  have hE := exp_actual_node_128
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_129_value :
    gridNode 129 = (((1286536634218212094919063803200850009/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 129
       (certifiedNodeIntegers.getD 617 0) =
       1286536634218212094919063803200850009 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_129 :
    (1667007570277289126870325849707142948:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 129))^3 ∧
    (Real.log (gridNode 129))^3 ≤
        (1667007570277289126870326976677564456:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99452947805433065516007397341903782/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 129) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 129) ≤
        (((99452947933382926330994868072822313/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_129_value]
  have hL := validLogNode_sound (1286536634218212094919063803200850009/100000000000000000000000000000000000:ℚ) 3 1667007570277289126870325849707142948 1667007570277289126870326976677564456
    FearlessGridWitness.S log_receipt_node_129
  have hE := exp_actual_node_129
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_130_value :
    gridNode 130 = (((1312267366902576336817445079264867009/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 130
       (certifiedNodeIntegers.getD 617 0) =
       1312267366902576336817445079264867009 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_130 :
    (1706076488908828531628990464273021363:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 130))^3 ∧
    (Real.log (gridNode 130))^3 ≤
        (1706076488908828531628991608783627533:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99442037341382054979126196416668788/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 130) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 130) ≤
        (((99442037471876595566151161859963960/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_130_value]
  have hL := validLogNode_sound (1312267366902576336817445079264867009/100000000000000000000000000000000000:ℚ) 3 1706076488908828531628990464273021363 1706076488908828531628991608783627533
    FearlessGridWitness.S log_receipt_node_130
  have hE := exp_actual_node_130
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_131_value :
    gridNode 131 = (((1338512714240627863553793980850164349/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 131
       (certifiedNodeIntegers.getD 617 0) =
       1338512714240627863553793980850164349 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_131 :
    (1745751115169566337049771880456455934:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 131))^3 ∧
    (Real.log (gridNode 131))^3 ≤
        (1745751115169566337049773042642973585:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99430909901126501518727721265906567/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 131) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 131) ≤
        (((99430910034216038698970892695989457/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_131_value]
  have hL := validLogNode_sound (1338512714240627863553793980850164349/100000000000000000000000000000000000:ℚ) 3 1745751115169566337049771880456455934 1745751115169566337049773042642973585
    FearlessGridWitness.S log_receipt_node_131
  have hE := exp_actual_node_131
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_132_value :
    gridNode 132 = (((1365282968525440420824869860467167635/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 132
       (certifiedNodeIntegers.getD 617 0) =
       1365282968525440420824869860467167635 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_132 :
    (1786036108348957915445455612115732302:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 132))^3 ∧
    (Real.log (gridNode 132))^3 ≤
        (1786036108348957915445456792115242196:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99419561194815031143094741173494442/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 132) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 132) ≤
        (((99419561330550864873307400160124675/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_132_value]
  have hL := validLogNode_sound (1365282968525440420824869860467167635/100000000000000000000000000000000000:ℚ) 3 1786036108348957915445455612115732302 1786036108348957915445456792115242196
    FearlessGridWitness.S log_receipt_node_132
  have hE := exp_actual_node_132
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_133_value :
    gridNode 133 = (((1392588627895949229241367257676510987/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 133
       (certifiedNodeIntegers.getD 617 0) =
       1392588627895949229241367257676510987 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_133 :
    (1826936127736458639128827173103296914:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 133))^3 ∧
    (Real.log (gridNode 133))^3 ≤
        (1826936127736458639128828371060092237:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99407986848797249560002580161933374/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 133) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 133) ≤
        (((99407986987231681664058815631988706/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_133_value]
  have hL := validLogNode_sound (1392588627895949229241367257676510987/100000000000000000000000000000000000:ℚ) 3 1826936127736458639128827173103296914 1826936127736458639128828371060092237
    FearlessGridWitness.S log_receipt_node_133
  have hE := exp_actual_node_133
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_134_value :
    gridNode 134 = (((1420440400453868213826194602830041206/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 134
       (certifiedNodeIntegers.getD 617 0) =
       1420440400453868213826194602830041206 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_134 :
    (1868455832621523880412672077242942852:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 134))^3 ∧
    (Real.log (gridNode 134))^3 ≤
        (1868455832621523880412673293337284035:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99396182404027945848550051158439133/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 134) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 134) ≤
        (((99396182545214299086386635981738919/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_134_value]
  have hL := validLogNode_sound (1420440400453868213826194602830041206/100000000000000000000000000000000000:ℚ) 3 1868455832621523880412672077242942852 1868455832621523880412673293337284035
    FearlessGridWitness.S log_receipt_node_134
  have hE := exp_actual_node_134
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_135_value :
    gridNode 135 = (((1448849208462945578102718494886642030/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 135
       (certifiedNodeIntegers.getD 617 0) =
       1448849208462945578102718494886642030 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_135 :
    (1910599882293609011609775838226288656:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 135))^3 ∧
    (Real.log (gridNode 135))^3 ≤
        (1910599882293609011609777072807081770:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99384143314442586986294924979961754/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 135) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 135) ≤
        (((99384143458435224465504821170408197/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_135_value]
  have hL := validLogNode_sound (1448849208462945578102718494886642030/100000000000000000000000000000000000:ℚ) 3 1910599882293609011609775838226288656 1910599882293609011609777072807081770
    FearlessGridWitness.S log_receipt_node_135
  have hE := exp_actual_node_135
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_128
#print axioms real_node_pair_129
#print axioms real_node_pair_130
#print axioms real_node_pair_131
#print axioms real_node_pair_132
#print axioms real_node_pair_133
#print axioms real_node_pair_134
#print axioms real_node_pair_135
end GPT6WitnessBridge
