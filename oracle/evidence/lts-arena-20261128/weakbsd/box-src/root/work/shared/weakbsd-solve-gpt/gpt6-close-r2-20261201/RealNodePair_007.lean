import GridOriginalIndex
import LogReceipt_007
import ExpReceipt_007
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 7, nodes 56 through 63.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_056_value :
    gridNode 56 = (((303116528648355301911464506966474560/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 56
       (certifiedNodeIntegers.getD 617 0) =
       303116528648355301911464506966474560 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_056 :
    (136374296165777347023466925177973997:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 56))^3 ∧
    (Real.log (gridNode 56))^3 ≤
        (136374296165777347023466995970578904:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99870840535995650119100101405890558/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 56) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 56) ≤
        (((99870840566268152620152598796539213/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_056_value]
  have hL := validLogNode_sound (303116528648355301911464506966474560/100000000000000000000000000000000000:ℚ) 1 136374296165777347023466925177973997 136374296165777347023466995970578904
    FearlessGridWitness.S log_receipt_node_056
  have hE := exp_actual_node_056
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_057_value :
    gridNode 57 = (((309178859221322407949693797105804051/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 57
       (certifiedNodeIntegers.getD 617 0) =
       309178859221322407949693797105804051 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_057 :
    (143811298684794120281277961594460217:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 57))^3 ∧
    (Real.log (gridNode 57))^3 ≤
        (143811298684794120281278034937946636:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99868259049015003584769796247451901/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 57) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 57) ≤
        (((99868259079892157994737045388134918/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_057_value]
  have hL := validLogNode_sound (309178859221322407949693797105804051/100000000000000000000000000000000000:ℚ) 1 143811298684794120281277961594460217 143811298684794120281278034937946636
    FearlessGridWitness.S log_receipt_node_057
  have hE := exp_actual_node_057
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_058_value :
    gridNode 58 = (((315362436405748856108687673047920132/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 58
       (certifiedNodeIntegers.getD 617 0) =
       315362436405748856108687673047920132 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_058 :
    (151513880702767115367863287965244797:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 58))^3 ∧
    (Real.log (gridNode 58))^3 ≤
        (151513880702767115367863363904761263:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99865626001036820158093253746954069/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 58) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 58) ≤
        (((99865626032530687291931518727525043/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_058_value]
  have hL := validLogNode_sound (315362436405748856108687673047920132/100000000000000000000000000000000000:ℚ) 1 151513880702767115367863287965244797 151513880702767115367863363904761263
    FearlessGridWitness.S log_receipt_node_058
  have hE := exp_actual_node_058
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_059_value :
    gridNode 59 = (((321669685133863833230861426508878534/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 59
       (certifiedNodeIntegers.getD 617 0) =
       321669685133863833230861426508878534 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_059 :
    (159486701509151704596008418149962095:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 59))^3 ∧
    (Real.log (gridNode 59))^3 ≤
        (159486701509151704596008496730658359:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99862940363616443106397449931955643/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 59) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 59) ≤
        (((99862940395739323694870251083555938/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_059_value]
  have hL := validLogNode_sound (321669685133863833230861426508878534/100000000000000000000000000000000000:ℚ) 1 159486701509151704596008418149962095 159486701509151704596008496730658359
    FearlessGridWitness.S log_receipt_node_059
  have hE := exp_actual_node_059
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_060_value :
    gridNode 60 = (((328103078836541109895478655039056104/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 60
       (certifiedNodeIntegers.getD 617 0) =
       328103078836541109895478655039056104 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_060 :
    (167734420393403260278498866008239364:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 60))^3 ∧
    (Real.log (gridNode 60))^3 ≤
        (167734420393403260278498947275273520:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99860201087852329063334060551037681/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 60) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 60) ≤
        (((99860201120616768498869578305886481/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_060_value]
  have hL := validLogNode_sound (328103078836541109895478655039056104/100000000000000000000000000000000000:ℚ) 1 167734420393403260278498866008239364 167734420393403260278498947275273520
    FearlessGridWitness.S log_receipt_node_060
  have hE := exp_actual_node_060
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_061_value :
    gridNode 61 = (((334665140413271932093388228139837226/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 61
       (certifiedNodeIntegers.getD 617 0) =
       334665140413271932093388228139837226 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_061 :
    (176261696644977154728120145399659955:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 61))^3 ∧
    (Real.log (gridNode 61))^3 ≤
        (176261696644977154728120229398242461:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99857407103981428301252713767489406/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 61) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 61) ≤
        (((99857407137400221476603969149950145/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_061_value]
  have hL := validLogNode_sound (334665140413271932093388228139837226/100000000000000000000000000000000000:ℚ) 1 176261696644977154728120145399659955 176261696644977154728120229398242461
    FearlessGridWitness.S log_receipt_node_061
  have hE := exp_actual_node_061
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_062_value :
    gridNode 62 = (((341358443221537370735255992702633970/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 62
       (certifiedNodeIntegers.getD 617 0) =
       341358443221537370735255992702633970 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_062 :
    (185073189553328760257657770183555588:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 62))^3 ∧
    (Real.log (gridNode 62))^3 ≤
        (185073189553328760257657856959201661:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99854557320966654704806365016571275/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 62) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 62) ≤
        (((99854557355052850946285115048178971/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_062_value]
  have hL := validLogNode_sound (341358443221537370735255992702633970/100000000000000000000000000000000000:ℚ) 1 185073189553328760257657770183555588 185073189553328760257657856959201661
    FearlessGridWitness.S log_receipt_node_062
  have hE := exp_actual_node_062
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_063_value :
    gridNode 63 = (((348185612085968118149961112556686649/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 63
       (certifiedNodeIntegers.getD 617 0) =
       348185612085968118149961112556686649 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_063 :
    (194173558407913449179897254217915522:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 63))^3 ∧
    (Real.log (gridNode 63))^3 ≤
        (194173558407913449179897343817792018:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99851650626076294570094402528451394/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 63) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 63) ≤
        (((99851650660843202667181687398232383/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_063_value]
  have hL := validLogNode_sound (348185612085968118149961112556686649/100000000000000000000000000000000000:ℚ) 1 194173558407913449179897254217915522 194173558407913449179897343817792018
    FearlessGridWitness.S log_receipt_node_063
  have hE := exp_actual_node_063
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_056
#print axioms real_node_pair_057
#print axioms real_node_pair_058
#print axioms real_node_pair_059
#print axioms real_node_pair_060
#print axioms real_node_pair_061
#print axioms real_node_pair_062
#print axioms real_node_pair_063
end GPT6WitnessBridge
