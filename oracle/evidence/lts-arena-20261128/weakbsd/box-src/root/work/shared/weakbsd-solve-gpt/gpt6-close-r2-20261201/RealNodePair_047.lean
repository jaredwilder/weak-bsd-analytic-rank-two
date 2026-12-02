import GridOriginalIndex
import LogReceipt_047
import ExpReceipt_047
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 47, nodes 376 through 383.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_376_value :
    gridNode 376 = (((171263408240036928476199066240518666506/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 376
       (certifiedNodeIntegers.getD 617 0) =
       171263408240036928476199066240518666506 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_376 :
    (41279266912010208454861233217081390061:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 376))^3 ∧
    (Real.log (gridNode 376))^3 ≤
        (41279266912010208454861265131546623235:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((48179642683695335668939104261487988/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 376) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 376) ≤
        (((48179650935105856048085854800897891/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_376_value]
  have hL := validLogNode_sound (171263408240036928476199066240518666506/100000000000000000000000000000000000:ℚ) 10 41279266912010208454861233217081390061 41279266912010208454861265131546623235
    FearlessGridWitness.S log_receipt_node_376
  have hE := exp_actual_node_376
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_377_value :
    gridNode 377 = (((174688676404837667045723047565329039836/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 377
       (certifiedNodeIntegers.getD 617 0) =
       174688676404837667045723047565329039836 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_377 :
    (41609499487997419057899444282415354465:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 377))^3 ∧
    (Real.log (gridNode 377))^3 ≤
        (41609499487997419057899476366879614561:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((47481108150406943686307729371379368/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 377) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 377) ≤
        (((47481116444819605185810239149131892/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_377_value]
  have hL := validLogNode_sound (174688676404837667045723047565329039836/100000000000000000000000000000000000:ℚ) 10 41609499487997419057899444282415354465 41609499487997419057899476366879614561
    FearlessGridWitness.S log_receipt_node_377
  have hE := exp_actual_node_377
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_378_value :
    gridNode 378 = (((178182449932934420386637508516635620632/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 378
       (certifiedNodeIntegers.getD 617 0) =
       178182449932934420386637508516635620632 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_378 :
    (41941488616109305022857794072313940180:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 378))^3 ∧
    (Real.log (gridNode 378))^3 ≤
        (41941488616109305022857826327297627638:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((46779035503561789113781466737346850/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 378) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 378) ≤
        (((46779043838765683231644866986321954/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_378_value]
  have hL := validLogNode_sound (178182449932934420386637508516635620632/100000000000000000000000000000000000:ℚ) 10 41941488616109305022857794072313940180 41941488616109305022857826327297627638
    FearlessGridWitness.S log_receipt_node_378
  have hE := exp_actual_node_378
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_379_value :
    gridNode 379 = (((181746098931593108794370258686968333044/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 379
       (certifiedNodeIntegers.getD 617 0) =
       181746098931593108794370258686968333044 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_379 :
    (42275238955635321722049068100360650101:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 379))^3 ∧
    (Real.log (gridNode 379))^3 ≤
        (42275238955635321722049100526661258631:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((46073614952100905674069679781893769/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 379) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 379) ≤
        (((46073623325801447838408905041733656/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_379_value]
  have hL := validLogNode_sound (181746098931593108794370258686968333044/100000000000000000000000000000000000:ℚ) 10 42275238955635321722049068100360650101 42275238955635321722049100526661258631
    FearlessGridWitness.S log_receipt_node_379
  have hE := exp_actual_node_379
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_380_value :
    gridNode 380 = (((185381020910224970970257663860707699704/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 380
       (certifiedNodeIntegers.getD 617 0) =
       185381020910224970970257663860707699704 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_380 :
    (42610755165864924527786051879132221832:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 380))^3 ∧
    (Real.log (gridNode 380))^3 ≤
        (42610755165864924527786084478834939203:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((45365043772047209300790165633391504/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 380) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 380) ≤
        (((45365052181866116910328261422195933/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_380_value]
  have hL := validLogNode_sound (185381020910224970970257663860707699704/100000000000000000000000000000000000:ℚ) 10 42610755165864924527786051879132221832 42610755165864924527786084478834939203
    FearlessGridWitness.S log_receipt_node_380
  have hE := exp_actual_node_380
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_381_value :
    gridNode 381 = (((189088641328429470389662817137921853698/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 381
       (certifiedNodeIntegers.getD 617 0) =
       189088641328429470389662817137921853698 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_381 :
    (42948041906087568812381530916862169309:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 381))^3 ∧
    (Real.log (gridNode 381))^3 ≤
        (42948041906087568812381563697700856258:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((44653526302213749067580722201075566/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 381) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 381) ≤
        (((44653534745689166359090034497785266/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_381_value]
  have hL := validLogNode_sound (189088641328429470389662817137921853698/100000000000000000000000000000000000:ℚ) 10 42948041906087568812381530916862169309 42948041906087568812381563697700856258
    FearlessGridWitness.S log_receipt_node_381
  have hE := exp_actual_node_381
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_382_value :
    gridNode 382 = (((192870414154998059797456073480680290771/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 382
       (certifiedNodeIntegers.getD 617 0) =
       192870414154998059797456073480680290771 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_382 :
    (43287103835592709948148290704037424802:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 382))^3 ∧
    (Real.log (gridNode 382))^3 ≤
        (43287103835592709948148323697218884992:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((43939273927197548616796428073095870/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 382) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 382) ≤
        (((43939282401784325873800187708189727/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_382_value]
  have hL := validLogNode_sound (192870414154998059797456073480680290771/100000000000000000000000000000000000:ℚ) 10 43287103835592709948148290704037424802 43287103835592709948148323697218884992
    FearlessGridWitness.S log_receipt_node_382
  have hE := exp_actual_node_382
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_383_value :
    gridNode 383 = (((196727822438098020993405194950293896586/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 383
       (certifiedNodeIntegers.getD 617 0) =
       196727822438098020993405194950293896586 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_383 :
    (43627945613669803307399116662241206241:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 383))^3 ∧
    (Real.log (gridNode 383))^3 ≤
        (43627945613669803307399149991671282426:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((43222505047024418576201486016878111/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 383) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 383) ≤
        (((43222513550094553192225243823642696/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_383_value]
  have hL := validLogNode_sound (196727822438098020993405194950293896586/100000000000000000000000000000000000:ℚ) 10 43627945613669803307399116662241206241 43627945613669803307399149991671282426
    FearlessGridWitness.S log_receipt_node_383
  have hE := exp_actual_node_383
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_376
#print axioms real_node_pair_377
#print axioms real_node_pair_378
#print axioms real_node_pair_379
#print axioms real_node_pair_380
#print axioms real_node_pair_381
#print axioms real_node_pair_382
#print axioms real_node_pair_383
end GPT6WitnessBridge
