import GridOriginalIndex
import LogReceipt_015
import ExpReceipt_015
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 15, nodes 120 through 127.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_120_value :
    gridNode 120 = (((1076516303420175107602866385483883369/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 120
       (certifiedNodeIntegers.getD 617 0) =
       1076516303420175107602866385483883369 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_120 :
    (1341875363147226082227990604576576538:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 120))^3 ∧
    (Real.log (gridNode 120))^3 ≤
        (1341875363147226082227991579780827692:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99542046368047028126169057299364561/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 120) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 120) ≤
        (((99542046475205663974857720652929525/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_120_value]
  have hL := validLogNode_sound (1076516303420175107602866385483883369/100000000000000000000000000000000000:ℚ) 3 1341875363147226082227990604576576538 1341875363147226082227991579780827692
    FearlessGridWitness.S log_receipt_node_120
  have hE := exp_actual_node_120
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_121_value :
    gridNode 121 = (((1098046629488578609754923713193561036/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 121
       (certifiedNodeIntegers.getD 617 0) =
       1098046629488578609754923713193561036 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_121 :
    (1375702581141471635102952128265573699:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 121))^3 ∧
    (Real.log (gridNode 121))^3 ≤
        (1375702581141471635102953119790951556:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99532908719078109946119438453304973/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 121) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 121) ≤
        (((99532908828369884948301247809167466/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_121_value]
  have hL := validLogNode_sound (1098046629488578609754923713193561036/100000000000000000000000000000000000:ℚ) 3 1375702581141471635102952128265573699 1375702581141471635102953119790951556
    FearlessGridWitness.S log_receipt_node_121
  have hE := exp_actual_node_121
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_122_value :
    gridNode 122 = (((1120007562078350181950022187457432256/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 122
       (certifiedNodeIntegers.getD 617 0) =
       1120007562078350181950022187457432256 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_122 :
    (1410093573159817237824960828835687875:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 122))^3 ∧
    (Real.log (gridNode 122))^3 ≤
        (1410093573159817237824961836817637470:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99523589181268912017046547058399835/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 122) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 122) ≤
        (((99523589292736084567668846672118766/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_122_value]
  have hL := validLogNode_sound (1120007562078350181950022187457432256/100000000000000000000000000000000000:ℚ) 3 1410093573159817237824960828835687875 1410093573159817237824961836817637470
    FearlessGridWitness.S log_receipt_node_122
  have hE := exp_actual_node_122
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_123_value :
    gridNode 123 = (((1142407713319917185589022631206580901/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 123
       (certifiedNodeIntegers.getD 617 0) =
       1142407713319917185589022631206580901 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_123 :
    (1445052998491718262706802220146554658:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 123))^3 ∧
    (Real.log (gridNode 123))^3 ≤
        (1445052998491718262706803244720521027:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99514084151669656816278009176311163/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 123) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 123) ≤
        (((99514084265355314200050438611730794/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_123_value]
  have hL := validLogNode_sound (1142407713319917185589022631206580901/100000000000000000000000000000000000:ℚ) 3 1445052998491718262706802220146554658 1445052998491718262706803244720521027
    FearlessGridWitness.S log_receipt_node_123
  have hE := exp_actual_node_123
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_124_value :
    gridNode 124 = (((1165255867586315529300803083830712519/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 124
       (certifiedNodeIntegers.getD 617 0) =
       1165255867586315529300803083830712519 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_124 :
    (1480585516426630082061261816057809585:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 124))^3 ∧
    (Real.log (gridNode 124))^3 ≤
        (1480585516426630082061262857359237761:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99504389956673438461653018730653346/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 124) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 124) ≤
        (((99504390072621512776818174718778934/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_124_value]
  have hL := validLogNode_sound (1165255867586315529300803083830712519/100000000000000000000000000000000000:ℚ) 3 1480585516426630082061261816057809585 1480585516426630082061262857359237761
    FearlessGridWitness.S log_receipt_node_124
  have hE := exp_actual_node_124
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_125_value :
    gridNode 125 = (((1188560984938041839886819145507326769/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 125
       (certifiedNodeIntegers.getD 617 0) =
       1188560984938041839886819145507326769 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_125 :
    (1516695786254008068201125130429088247:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 125))^3 ∧
    (Real.log (gridNode 125))^3 ≤
        (1516695786254008068201126188593423265:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99494502850659401375159848958568959/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 125) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 125) ≤
        (((99494502968914685749537207239684533/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_125_value]
  have hL := validLogNode_sound (1188560984938041839886819145507326769/100000000000000000000000000000000000:ℚ) 3 1516695786254008068201125130429088247 1516695786254008068201126188593423265
    FearlessGridWitness.S log_receipt_node_125
  have hE := exp_actual_node_125
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_126_value :
    gridNode 126 = (((1212332204636802676684555528417473304/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 126
       (certifiedNodeIntegers.getD 617 0) =
       1212332204636802676684555528417473304 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_126 :
    (1553388467263307593439177677120026212:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 126))^3 ∧
    (Real.log (gridNode 126))^3 ≤
        (1553388467263307593439178752282713110:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99484419014611038723053638541351068/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 126) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 126) ≤
        (((99484419135219203827157072970268856/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_126_value]
  have hL := validLogNode_sound (1212332204636802676684555528417473304/100000000000000000000000000000000000:ℚ) 3 1553388467263307593439177677120026212 1553388467263307593439178752282713110
    FearlessGridWitness.S log_receipt_node_126
  have hE := exp_actual_node_126
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_127_value :
    gridNode 127 = (((1236578848729538730218246638985822770/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 127
       (certifiedNodeIntegers.getD 617 0) =
       1236578848729538730218246638985822770 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_127 :
    (1590668218743984030088204969990258945:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 127))^3 ∧
    (Real.log (gridNode 127))^3 ≤
        (1590668218743984030088206062286742887:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99474134554709203009670486692602359/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 127) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 127) ≤
        (((99474134677716813871754324634629230/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_127_value]
  have hL := validLogNode_sound (1236578848729538730218246638985822770/100000000000000000000000000000000000:ℚ) 3 1590668218743984030088204969990258945 1590668218743984030088206062286742887
    FearlessGridWitness.S log_receipt_node_127
  have hE := exp_actual_node_127
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_120
#print axioms real_node_pair_121
#print axioms real_node_pair_122
#print axioms real_node_pair_123
#print axioms real_node_pair_124
#print axioms real_node_pair_125
#print axioms real_node_pair_126
#print axioms real_node_pair_127
end GPT6WitnessBridge
