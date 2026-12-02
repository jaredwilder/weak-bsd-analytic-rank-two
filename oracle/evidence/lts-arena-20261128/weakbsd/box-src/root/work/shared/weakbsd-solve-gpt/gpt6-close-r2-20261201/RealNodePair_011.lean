import GridOriginalIndex
import LogReceipt_011
import ExpReceipt_011
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 11, nodes 88 through 95.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_088_value :
    gridNode 88 = (((571235402374610406713619324926264369/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 88
       (certifiedNodeIntegers.getD 617 0) =
       571235402374610406713619324926264369 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_088 :
    (529195883955246789761616477664619696:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 88))^3 ∧
    (Real.log (gridNode 88))^3 ≤
        (529195883955246789761616827293403077:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99756732796057614450753277909527284/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 88) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 88) ≤
        (((99756732853042191865361547563358227/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_088_value]
  have hL := validLogNode_sound (571235402374610406713619324926264369/100000000000000000000000000000000000:ℚ) 2 529195883955246789761616477664619696 529195883955246789761616827293403077
    FearlessGridWitness.S log_receipt_node_088
  have hE := exp_actual_node_088
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_089_value :
    gridNode 89 = (((582660110422102614847891711424789656/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 89
       (certifiedNodeIntegers.getD 617 0) =
       582660110422102614847891711424789656 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_089 :
    (547442438010727328681819663021679089:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 89))^3 ∧
    (Real.log (gridNode 89))^3 ≤
        (547442438010727328681820020641719528:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99751873493032512756048782148526364/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 89) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 89) ≤
        (((99751873551153950397243238537237812/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_089_value]
  have hL := validLogNode_sound (582660110422102614847891711424789656/100000000000000000000000000000000000:ℚ) 2 547442438010727328681819663021679089 547442438010727328681820020641719528
    FearlessGridWitness.S log_receipt_node_089
  have hE := exp_actual_node_089
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_090_value :
    gridNode 90 = (((594313312630544667144849545653285449/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 90
       (certifiedNodeIntegers.getD 617 0) =
       594313312630544667144849545653285449 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_090 :
    (566103668827736003439933581796446263:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 90))^3 ∧
    (Real.log (gridNode 90))^3 ≤
        (566103668827736003439933947498040450:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99746917247799375422690570727051785/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 90) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 90) ≤
        (((99746917307080296254530749196716052/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_090_value]
  have hL := validLogNode_sound (594313312630544667144849545653285449/100000000000000000000000000000000000:ℚ) 2 566103668827736003439933581796446263 566103668827736003439933947498040450
    FearlessGridWitness.S log_receipt_node_090
  have hE := exp_actual_node_090
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_091_value :
    gridNode 91 = (((606199578883155560487746536566351157/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 91
       (certifiedNodeIntegers.getD 617 0) =
       606199578883155560487746536566351157 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_091 :
    (585184235695728186348743747848556793:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 91))^3 ∧
    (Real.log (gridNode 91))^3 ≤
        (585184235695728186348744121722001429:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99741862131353074259420166791483123/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 91) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 91) ≤
        (((99741862191816549098794627622121910/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_091_value]
  have hL := validLogNode_sound (606199578883155560487746536566351157/100000000000000000000000000000000000:ℚ) 2 585184235695728186348743747848556793 585184235695728186348744121722001429
    FearlessGridWitness.S log_receipt_node_091
  have hE := exp_actual_node_091
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_092_value :
    gridNode 92 = (((618323570460818671697501467297678180/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 92
       (certifiedNodeIntegers.getD 617 0) =
       618323570460818671697501467297678180 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_092 :
    (604688797904159249721035675037646192:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 92))^3 ∧
    (Real.log (gridNode 92))^3 ≤
        (604688797904159249721036057173238014:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99736706176505104439882991528469004/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 92) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 92) ≤
        (((99736706238174660728007084403140227/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_092_value]
  have hL := validLogNode_sound (618323570460818671697501467297678180/100000000000000000000000000000000000:ℚ) 2 604688797904159249721035675037646192 604688797904159249721036057173238014
    FearlessGridWitness.S log_receipt_node_092
  have hE := exp_actual_node_092
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_093_value :
    gridNode 93 = (((630690041870035045131451496643631743/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 93
       (certifiedNodeIntegers.getD 617 0) =
       630690041870035045131451496643631743 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_093 :
    (624622014742484565869594877223349608:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 93))^3 ∧
    (Real.log (gridNode 93))^3 ≤
        (624622014742484565869595267711385790:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99731447377135897562306059815911984/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 93) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 93) ≤
        (((99731447440035528304186181202864099/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_093_value]
  have hL := validLogNode_sound (630690041870035045131451496643631743/100000000000000000000000000000000000:ℚ) 2 624622014742484565869594877223349608 624622014742484565869595267711385790
    FearlessGridWitness.S log_receipt_node_093
  have hE := exp_actual_node_093
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_094_value :
    gridNode 94 = (((643303842707435746034080526576504377/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 94
       (certifiedNodeIntegers.getD 617 0) =
       643303842707435746034080526576504377 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_094 :
    (644988545500159507107206868265299572:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 94))^3 ∧
    (Real.log (gridNode 94))^3 ≤
        (644988545500159507107207267196080338:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99726083687432823705809754717785601/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 94) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 94) ≤
        (((99726083751586996580733926702983350/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_094_value]
  have hL := validLogNode_sound (643303842707435746034080526576504377/100000000000000000000000000000000000:ℚ) 2 644988545500159507107206868265299572 644988545500159507107207267196080338
    FearlessGridWitness.S log_receipt_node_094
  have hE := exp_actual_node_094
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_095_value :
    gridNode 95 = (((656169919561584460954762137108034464/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 95
       (certifiedNodeIntegers.getD 617 0) =
       656169919561584460954762137108034464 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_095 :
    (665793049466639445746657162023111044:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 95))^3 ∧
    (Real.log (gridNode 95))^3 ≤
        (665793049466639445746657569486957286:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99720613021113622053864199557366138/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 95) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 95) ≤
        (((99720613086547288700028018827356020/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_095_value]
  have hL := validLogNode_sound (656169919561584460954762137108034464/100000000000000000000000000000000000:ℚ) 2 665793049466639445746657162023111044 665793049466639445746657569486957286
    FearlessGridWitness.S log_receipt_node_095
  have hE := exp_actual_node_095
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_088
#print axioms real_node_pair_089
#print axioms real_node_pair_090
#print axioms real_node_pair_091
#print axioms real_node_pair_092
#print axioms real_node_pair_093
#print axioms real_node_pair_094
#print axioms real_node_pair_095
end GPT6WitnessBridge
