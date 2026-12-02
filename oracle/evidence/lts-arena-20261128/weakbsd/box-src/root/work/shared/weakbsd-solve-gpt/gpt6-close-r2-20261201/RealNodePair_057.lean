import GridOriginalIndex
import LogReceipt_057
import ExpReceipt_057
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 57, nodes 456 through 463.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_456_value :
    gridNode 456 = (((834984326539997107742073174212783830702/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 456
       (certifiedNodeIntegers.getD 617 0) =
       834984326539997107742073174212783830702 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_456 :
    (73631384926614589584014292980425803910:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 456))^3 ∧
    (Real.log (gridNode 456))^3 ≤
        (73631384926614589584014354002206478423:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2843286707922621325608058142755493/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 456) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 456) ≤
        (((2843289082023449468856112212453686/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_456_value]
  have hL := validLogNode_sound (834984326539997107742073174212783830702/100000000000000000000000000000000000:ℚ) 13 73631384926614589584014292980425803910 73631384926614589584014354002206478423
    FearlessGridWitness.S log_receipt_node_456
  have hE := exp_actual_node_456
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_457_value :
    gridNode 457 = (((851684013070797049896914637697039507316/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 457
       (certifiedNodeIntegers.getD 617 0) =
       851684013070797049896914637697039507316 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_457 :
    (74116865027254805649065825751358851062:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 457))^3 ∧
    (Real.log (gridNode 457))^3 ≤
        (74116865027254805649065887041072378735:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2647872491929462786224199548055895/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 457) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 457) ≤
        (((2647874747081093150639737681311330/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_457_value]
  have hL := validLogNode_sound (851684013070797049896914637697039507316/100000000000000000000000000000000000:ℚ) 13 74116865027254805649065825751358851062 74116865027254805649065887041072378735
    FearlessGridWitness.S log_receipt_node_457
  have hE := exp_actual_node_457
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_458_value :
    gridNode 458 = (((868717693332212990894852930450980297462/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 458
       (certifiedNodeIntegers.getD 617 0) =
       868717693332212990894852930450980297462 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_458 :
    (74604474423176126861060338355561276981:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 458))^3 ∧
    (Real.log (gridNode 458))^3 ≤
        (74604474423176126861060399913794586051:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2462379626642105076242111092239163/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 458) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 458) ≤
        (((2462381765755783583823227166227150/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_458_value]
  have hL := validLogNode_sound (868717693332212990894852930450980297462/100000000000000000000000000000000000:ℚ) 13 74604474423176126861060338355561276981 74604474423176126861060399913794586051
    FearlessGridWitness.S log_receipt_node_458
  have hE := exp_actual_node_458
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_459_value :
    gridNode 459 = (((886092047198857250712749989059999903411/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 459
       (certifiedNodeIntegers.getD 617 0) =
       886092047198857250712749989059999903411 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_459 :
    (75094217773668008592310616306892716729:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 459))^3 ∧
    (Real.log (gridNode 459))^3 ≤
        (75094217773668008592310678134232735936:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2286557407092888687353227506776974/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 459) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 459) ≤
        (((2286559433194120231963281288472674/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_459_value]
  have hL := validLogNode_sound (886092047198857250712749989059999903411/100000000000000000000000000000000000:ℚ) 13 75094217773668008592310616306892716729 75094217773668008592310678134232735936
    FearlessGridWitness.S log_receipt_node_459
  have hE := exp_actual_node_459
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_460_value :
    gridNode 460 = (((903813888142834395727004988841199901479/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 460
       (certifiedNodeIntegers.getD 617 0) =
       903813888142834395727004988841199901479 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_460 :
    (75586099738019906215129445119212806143:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 460))^3 ∧
    (Real.log (gridNode 460))^3 ≤
        (75586099738019906215129507216246464218:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2120145915685948109478043192712073/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 460) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 460) ≤
        (((2120147831904137547920471610122941/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_460_value]
  have hL := validLogNode_sound (903813888142834395727004988841199901479/100000000000000000000000000000000000:ℚ) 13 75586099738019906215129445119212806143 75586099738019906215129507216246464218
    FearlessGridWitness.S log_receipt_node_460
  have hE := exp_actual_node_460
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_461_value :
    gridNode 461 = (((921890165905691083641545088618023899508/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 461
       (certifiedNodeIntegers.getD 617 0) =
       921890165905691083641545088618023899508 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_461 :
    (76080124975521275101829610306381181042:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 461))^3 ∧
    (Real.log (gridNode 461))^3 ≤
        (76080124975521275101829672673695405967:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1962876911479543155010790181870079/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 461) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 461) ≤
        (((1962878721037298837958982598832473/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_461_value]
  have hL := validLogNode_sound (921890165905691083641545088618023899508/100000000000000000000000000000000000:ℚ) 13 76080124975521275101829610306381181042 76080124975521275101829672673695405967
    FearlessGridWitness.S log_receipt_node_461
  have hE := exp_actual_node_461
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_462_value :
    gridNode 462 = (((940327969223804905314375990390384377498/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 462
       (certifiedNodeIntegers.getD 617 0) =
       940327969223804905314375990390384377498 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_462 :
    (76576298145461570624723897382257476497:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 462))^3 ∧
    (Real.log (gridNode 462))^3 ≤
        (76576298145461570624723960020439197011:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1814474745654045550051357234388155/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 462) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 462) ≤
        (((1814476451856200533477953981564416/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_462_value]
  have hL := validLogNode_sound (940327969223804905314375990390384377498/100000000000000000000000000000000000:ℚ) 13 76576298145461570624723897382257476497 76576298145461570624723960020439197011
    FearlessGridWitness.S log_receipt_node_462
  have hE := exp_actual_node_462
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_463_value :
    gridNode 463 = (((959134528608281003420663510198192065047/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 463
       (certifiedNodeIntegers.getD 617 0) =
       959134528608281003420663510198192065047 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_463 :
    (77074623907130248156125091860701328325:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 463))^3 ∧
    (Real.log (gridNode 463))^3 ≤
        (77074623907130248156125154770337473163:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1674657298393515506426050275504053/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 463) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 463) ≤
        (((1674658904615924273071226312683850/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_463_value]
  have hL := validLogNode_sound (959134528608281003420663510198192065047/100000000000000000000000000000000000:ℚ) 13 77074623907130248156125091860701328325 77074623907130248156125154770337473163
    FearlessGridWitness.S log_receipt_node_463
  have hE := exp_actual_node_463
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_456
#print axioms real_node_pair_457
#print axioms real_node_pair_458
#print axioms real_node_pair_459
#print axioms real_node_pair_460
#print axioms real_node_pair_461
#print axioms real_node_pair_462
#print axioms real_node_pair_463
end GPT6WitnessBridge
