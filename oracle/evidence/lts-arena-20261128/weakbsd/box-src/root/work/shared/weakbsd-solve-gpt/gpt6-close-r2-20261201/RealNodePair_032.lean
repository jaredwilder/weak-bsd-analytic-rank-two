import GridOriginalIndex
import LogReceipt_032
import ExpReceipt_032
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 32, nodes 256 through 263.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_256_value :
    gridNode 256 = (((15909039899899323954614938619487569460/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 256
       (certifiedNodeIntegers.getD 617 0) =
       15909039899899323954614938619487569460 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_256 :
    (13028317599883942003687938710958977244:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 256))^3 ∧
    (Real.log (gridNode 256))^3 ≤
        (13028317599883942003687949066905750841:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((93441648197727437577246059303475135/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 256) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 256) ≤
        (((93441649684294358892173818610804393/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_256_value]
  have hL := validLogNode_sound (15909039899899323954614938619487569460/100000000000000000000000000000000000:ℚ) 7 13028317599883942003687938710958977244 13028317599883942003687949066905750841
    FearlessGridWitness.S log_receipt_node_256
  have hE := exp_actual_node_256
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_257_value :
    gridNode 257 = (((16227220697897310433707237391877320849/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 257
       (certifiedNodeIntegers.getD 617 0) =
       16227220697897310433707237391877320849 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_257 :
    (13181590362356112167132333475837199365:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 257))^3 ∧
    (Real.log (gridNode 257))^3 ≤
        (13181590362356112167132343912847826266:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((93314965551133746099538860139150461/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 257) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 257) ≤
        (((93314967065376298800444902055426198/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_257_value]
  have hL := validLogNode_sound (16227220697897310433707237391877320849/100000000000000000000000000000000000:ℚ) 7 13181590362356112167132333475837199365 13181590362356112167132343912847826266
    FearlessGridWitness.S log_receipt_node_257
  have hE := exp_actual_node_257
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_258_value :
    gridNode 258 = (((16551765111855256642381382139714867265/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 258
       (certifiedNodeIntegers.getD 617 0) =
       16551765111855256642381382139714867265 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_258 :
    (13336060562218313014962605302327259939:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 258))^3 ∧
    (Real.log (gridNode 258))^3 ≤
        (13336060562218313014962615820717778630:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((93185926185644267154352420467473719/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 258) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 258) ≤
        (((93185927728035841874469885379827070/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_258_value]
  have hL := validLogNode_sound (16551765111855256642381382139714867265/100000000000000000000000000000000000:ℚ) 7 13336060562218313014962605302327259939 13336060562218313014962615820717778630
    FearlessGridWitness.S log_receipt_node_258
  have hE := exp_actual_node_258
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_259_value :
    gridNode 259 = (((16882800414092361775229009782509164610/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 259
       (certifiedNodeIntegers.getD 617 0) =
       16882800414092361775229009782509164610 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_259 :
    (13491732858759999919491539704288794621:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 259))^3 ∧
    (Real.log (gridNode 259))^3 ≤
        (13491732858759999919491550304375243594:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((93054489860428457838760036760580257/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 259) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 259) ≤
        (((93054491431448851049166920059295588/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_259_value]
  have hL := validLogNode_sound (16882800414092361775229009782509164610/100000000000000000000000000000000000:ℚ) 7 13491732858759999919491539704288794621 13491732858759999919491550304375243594
    FearlessGridWitness.S log_receipt_node_259
  have hE := exp_actual_node_259
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_260_value :
    gridNode 260 = (((17220456422374209010733589978159347902/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 260
       (certifiedNodeIntegers.getD 617 0) =
       17220456422374209010733589978159347902 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_260 :
    (13648611911270628253031922195581438983:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 260))^3 ∧
    (Real.log (gridNode 260))^3 ≤
        (13648611911270628253031932877679856575:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((92920615793133081646061000264834433/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 260) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 260) ≤
        (((92920617393268510429417102397964274/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_260_value]
  have hL := validLogNode_sound (17220456422374209010733589978159347902/100000000000000000000000000000000000:ℚ) 7 13648611911270628253031922195581438983 13648611911270628253031932877679856575
    FearlessGridWitness.S log_receipt_node_260
  have hE := exp_actual_node_260
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_261_value :
    gridNode 261 = (((17564865550821693190948261777722534860/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 261
       (certifiedNodeIntegers.getD 617 0) =
       17564865550821693190948261777722534860 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_261 :
    (13806702379039653387896538290064828670:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 261))^3 ∧
    (Real.log (gridNode 261))^3 ≤
        (13806702379039653387896549054491253219:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((92784262658788670938499688393027793/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 261) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 261) ≤
        (((92784264288531784085357706644615671/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_261_value]
  have hL := validLogNode_sound (17564865550821693190948261777722534860/100000000000000000000000000000000000:ℚ) 7 13806702379039653387896538290064828670 13806702379039653387896549054491253219
    FearlessGridWitness.S log_receipt_node_261
  have hE := exp_actual_node_261
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_262_value :
    gridNode 262 = (((17916162861838127054767227013276985557/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 262
       (certifiedNodeIntegers.getD 617 0) =
       17916162861838127054767227013276985557 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_262 :
    (13966008921356530696398173501598599100:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 262))^3 ∧
    (Real.log (gridNode 262))^3 ≤
        (13966008921356530696398184348669069176:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((92645388589034851120655115652930841/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 262) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 262) ≤
        (((92645390248884736349153504390471590/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_262_value]
  have hL := validLogNode_sound (17916162861838127054767227013276985557/100000000000000000000000000000000000:ℚ) 7 13966008921356530696398173501598599100 13966008921356530696398184348669069176
    FearlessGridWitness.S log_receipt_node_262
  have hE := exp_actual_node_262
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_263_value :
    gridNode 263 = (((18274486119074889595862571553542525268/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 263
       (certifiedNodeIntegers.getD 617 0) =
       18274486119074889595862571553542525268 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_263 :
    (14126536197510715550849613344042385922:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 263))^3 ∧
    (Real.log (gridNode 263))^3 ≤
        (14126536197510715550849624274072939868:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((92503951171681643985327646338254793/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 263) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 263) ≤
        (((92503952862143831077969058131772314/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_263_value]
  have hL := validLogNode_sound (18274486119074889595862571553542525268/100000000000000000000000000000000000:ℚ) 7 14126536197510715550849613344042385922 14126536197510715550849624274072939868
    FearlessGridWitness.S log_receipt_node_263
  have hE := exp_actual_node_263
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_256
#print axioms real_node_pair_257
#print axioms real_node_pair_258
#print axioms real_node_pair_259
#print axioms real_node_pair_260
#print axioms real_node_pair_261
#print axioms real_node_pair_262
#print axioms real_node_pair_263
end GPT6WitnessBridge
