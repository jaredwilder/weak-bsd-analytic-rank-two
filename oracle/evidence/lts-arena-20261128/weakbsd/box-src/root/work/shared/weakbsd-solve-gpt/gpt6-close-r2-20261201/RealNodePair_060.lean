import GridOriginalIndex
import LogReceipt_060
import ExpReceipt_060
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 60, nodes 480 through 487.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_480_value :
    gridNode 480 = (((1343019893534916400103538825214233666060/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 480
       (certifiedNodeIntegers.getD 617 0) =
       1343019893534916400103538825214233666060 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_480 :
    (85880023241422469262591393517069014145:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 480))^3 ∧
    (Real.log (gridNode 480))^3 ≤
        (85880023241422469262591461131231220517:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((325887383023441019296685051514353/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 480) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 480) ≤
        (((325887820696973373875591925914577/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_480_value]
  have hL := validLogNode_sound (1343019893534916400103538825214233666060/100000000000000000000000000000000000:ℚ) 13 85880023241422469262591393517069014145 85880023241422469262591461131231220517
    FearlessGridWitness.S log_receipt_node_480
  have hE := exp_actual_node_480
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_481_value :
    gridNode 481 = (((1369880291405614728105609601718518339381/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 481
       (certifiedNodeIntegers.getD 617 0) =
       1369880291405614728105609601718518339381 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_481 :
    (86417892392698891612603244111722295864:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 481))^3 ∧
    (Real.log (gridNode 481))^3 ≤
        (86417892392698891612603312007907918296:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((290622274709443455811040510721597/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 481) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 481) ≤
        (((290622672827442510684078606529026/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_481_value]
  have hL := validLogNode_sound (1369880291405614728105609601718518339381/100000000000000000000000000000000000:ℚ) 13 86417892392698891612603244111722295864 86417892392698891612603312007907918296
    FearlessGridWitness.S log_receipt_node_481
  have hE := exp_actual_node_481
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_482_value :
    gridNode 482 = (((1397277897233727022667721793752888706168/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 482
       (certifiedNodeIntegers.getD 617 0) =
       1397277897233727022667721793752888706168 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_482 :
    (86958002662203348045064926872255568958:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 482))^3 ∧
    (Real.log (gridNode 482))^3 ≤
        (86958002662203348045064995051072237862:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((258580324209634632474731011446043/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 482) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 482) ≤
        (((258580685518458734486618827172873/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_482_value]
  have hL := validLogNode_sound (1397277897233727022667721793752888706168/100000000000000000000000000000000000:ℚ) 13 86958002662203348045064926872255568958 86958002662203348045064995051072237862
    FearlessGridWitness.S log_receipt_node_482
  have hE := exp_actual_node_482
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_483_value :
    gridNode 483 = (((1425223455178401563121076229627946480291/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 483
       (certifiedNodeIntegers.getD 617 0) =
       1425223455178401563121076229627946480291 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_483 :
    (87500358709225293932289227312438530816:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 483))^3 ∧
    (Real.log (gridNode 483))^3 ≤
        (87500358709225293932289295774584104547:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((229534190332160849011465004344125/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 483) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 483) ≤
        (((229534517469905797928818673485615/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_483_value]
  have hL := validLogNode_sound (1425223455178401563121076229627946480291/100000000000000000000000000000000000:ℚ) 13 87500358709225293932289227312438530816 87500358709225293932289295774584104547
    FearlessGridWitness.S log_receipt_node_483
  have hE := exp_actual_node_483
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_484_value :
    gridNode 484 = (((1453727924281969594383497754220505409896/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 484
       (certifiedNodeIntegers.getD 617 0) =
       1453727924281969594383497754220505409896 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_484 :
    (88044965193054184646588930945686711718:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 484))^3 ∧
    (Real.log (gridNode 484))^3 ≤
        (88044965193054184646588999692304698513:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((203265809008969798064612248615556/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 484) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 484) ≤
        (((203266104502367189619126949604193/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_484_value]
  have hL := validLogNode_sound (1453727924281969594383497754220505409896/100000000000000000000000000000000000:ℚ) 13 88044965193054184646588930945686711718 88044965193054184646588999692304698513
    FearlessGridWitness.S log_receipt_node_484
  have hE := exp_actual_node_484
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_485_value :
    gridNode 485 = (((1482802482767608986271167709304915518093/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 485
       (certifiedNodeIntegers.getD 617 0) =
       1482802482767608986271167709304915518093 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_485 :
    (88591826772979475560276823283797914610:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 485))^3 ∧
    (Real.log (gridNode 485))^3 ≤
        (88591826772979475560276892318101359379:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((179566624776890484152181360461221/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 485) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 485) ≤
        (((179566891038924932479129751207155/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_485_value]
  have hL := validLogNode_sound (1482802482767608986271167709304915518093/100000000000000000000000000000000000:ℚ) 13 88591826772979475560276823283797914610 88591826772979475560276892318101359379
    FearlessGridWitness.S log_receipt_node_485
  have hE := exp_actual_node_485
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_486_value :
    gridNode 486 = (((1512458532422961165996591063491013828454/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 486
       (certifiedNodeIntegers.getD 617 0) =
       1512458532422961165996591063491013828454 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_486 :
    (89140948108290622045665689831596302400:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 486))^3 ∧
    (Real.log (gridNode 486))^3 ≤
        (89140948108290622045665759165869922364:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((158237761982673133969956678316213/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 486) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 486) ≤
        (((158238001310907383146950016517144/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_486_value]
  have hL := validLogNode_sound (1512458532422961165996591063491013828454/100000000000000000000000000000000000:ℚ) 13 89140948108290622045665689831596302400 89140948108290622045665759165869922364
    FearlessGridWitness.S log_receipt_node_486
  have hE := exp_actual_node_486
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_487_value :
    gridNode 487 = (((1542707703071420389316522884760834105023/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 487
       (certifiedNodeIntegers.getD 617 0) =
       1542707703071420389316522884760834105023 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_487 :
    (89692333858277079475068316065433747719:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 487))^3 ∧
    (Real.log (gridNode 487))^3 ≤
        (89692333858277079475068385749630808413:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((139090136887501418789879395900311/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 487) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 487) ≤
        (((139090351463092530062726999532687/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_487_value]
  have hL := validLogNode_sound (1542707703071420389316522884760834105023/100000000000000000000000000000000000:ℚ) 13 89692333858277079475068316065433747719 89692333858277079475068385749630808413
    FearlessGridWitness.S log_receipt_node_487
  have hE := exp_actual_node_487
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_480
#print axioms real_node_pair_481
#print axioms real_node_pair_482
#print axioms real_node_pair_483
#print axioms real_node_pair_484
#print axioms real_node_pair_485
#print axioms real_node_pair_486
#print axioms real_node_pair_487
end GPT6WitnessBridge
