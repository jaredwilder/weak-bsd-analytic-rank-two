import GridOriginalIndex
import LogReceipt_075
import ExpReceipt_075
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 75, nodes 600 through 607.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_600_value :
    gridNode 600 = (((14457828112079653327323540888344943730096/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 600
       (certifiedNodeIntegers.getD 617 0) =
       14457828112079653327323540888344943730096 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_600 :
    (167734420393403260278498809397599893151:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 600))^3 ∧
    (Real.log (gridNode 600))^3 ≤
        (167734420393403260278498947551535470391:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((168953302/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 600) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 600) ≤
        (((168955746/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_600_value]
  have hL := validLogNode_sound (14457828112079653327323540888344943730096/100000000000000000000000000000000000:ℚ) 17 167734420393403260278498809397599893151 167734420393403260278498947551535470391
    FearlessGridWitness.S log_receipt_node_600
  have hE := exp_actual_node_600
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_601_value :
    gridNode 601 = (((14746984674321246393870011706111842604697/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 601
       (certifiedNodeIntegers.getD 617 0) =
       14746984674321246393870011706111842604697 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_601 :
    (168574491058755130835779088750211629097:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 601))^3 ∧
    (Real.log (gridNode 601))^3 ≤
        (168574491058755130835779227365044085867:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((49240450/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 601) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 601) ≤
        (((49241177/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_601_value]
  have hL := validLogNode_sound (14746984674321246393870011706111842604697/100000000000000000000000000000000000:ℚ) 17 168574491058755130835779088750211629097 168574491058755130835779227365044085867
    FearlessGridWitness.S log_receipt_node_601
  have hE := exp_actual_node_601
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_602_value :
    gridNode 602 = (((15041924367807671321747411940234079456790/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 602
       (certifiedNodeIntegers.getD 617 0) =
       15041924367807671321747411940234079456790 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_602 :
    (169417361957069680153043461931700550090:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 602))^3 ∧
    (Real.log (gridNode 602))^3 ≤
        (169417361957069680153043601008197408242:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((14001303/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 602) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 602) ≤
        (((14001514/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_602_value]
  have hL := validLogNode_sound (15041924367807671321747411940234079456790/100000000000000000000000000000000000:ℚ) 17 169417361957069680153043461931700550090 169417361957069680153043601008197408242
    FearlessGridWitness.S log_receipt_node_602
  have hE := exp_actual_node_602
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_603_value :
    gridNode 603 = (((15342762855163824748182360179038761045925/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 603
       (certifiedNodeIntegers.getD 617 0) =
       15342762855163824748182360179038761045925 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_603 :
    (170263037747636363602604714455926290835:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 603))^3 ∧
    (Real.log (gridNode 603))^3 ≤
        (170263037747636363602604853994855072245:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3882324/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 603) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 603) ≤
        (((3882385/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_603_value]
  have hL := validLogNode_sound (15342762855163824748182360179038761045925/100000000000000000000000000000000000:ℚ) 17 170263037747636363602604714455926290835 170263037747636363602604853994855072245
    FearlessGridWitness.S log_receipt_node_603
  have hE := exp_actual_node_603
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_604_value :
    gridNode 604 = (((15649618112267101243146007382619536266843/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 604
       (certifiedNodeIntegers.getD 617 0) =
       15649618112267101243146007382619536266843 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_604 :
    (171111523089744636556775631836748487343:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 604))^3 ∧
    (Real.log (gridNode 604))^3 ≤
        (171111523089744636556775771838876713865:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1049237/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 604) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 604) ≤
        (((1049254/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_604_value]
  have hL := validLogNode_sound (15649618112267101243146007382619536266843/100000000000000000000000000000000000:ℚ) 17 171111523089744636556775631836748487343 171111523089744636556775771838876713865
    FearlessGridWitness.S log_receipt_node_604
  have hE := exp_actual_node_604
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_605_value :
    gridNode 605 = (((15962610474512443268008927530271926992179/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 605
       (certifiedNodeIntegers.getD 617 0) =
       15962610474512443268008927530271926992179 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_605 :
    (171962822642683954387868999588026775175:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 605))^3 ∧
    (Real.log (gridNode 605))^3 ≤
        (171962822642683954387869140054121969104:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((276242/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 605) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 605) ≤
        (((276248/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_605_value]
  have hL := validLogNode_sound (15962610474512443268008927530271926992179/100000000000000000000000000000000000:ℚ) 17 171962822642683954387868999588026775175 171962822642683954387869140054121969104
    FearlessGridWitness.S log_receipt_node_605
  have hE := exp_actual_node_605
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_606_value :
    gridNode 606 = (((16281862684002692133369106080877365532022/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 606
       (certifiedNodeIntegers.getD 617 0) =
       16281862684002692133369106080877365532022 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_606 :
    (172816941065743772468197603223620790349:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 606))^3 ∧
    (Real.log (gridNode 606))^3 ≤
        (172816941065743772468197744154450472686:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((70813/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 606) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 606) ≤
        (((70815/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_606_value]
  have hL := validLogNode_sound (16281862684002692133369106080877365532022/100000000000000000000000000000000000:ℚ) 17 172816941065743772468197603223620790349 172816941065743772468197744154450472686
    FearlessGridWitness.S log_receipt_node_606
  have hE := exp_actual_node_606
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_607_value :
    gridNode 607 = (((16607499937682745976036488202494912842662/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 607
       (certifiedNodeIntegers.getD 617 0) =
       16607499937682745976036488202494912842662 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_607 :
    (173673883018213546170074228257390167549:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 607))^3 ∧
    (Real.log (gridNode 607))^3 ≤
        (173673883018213546170074369653721860602:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((17665/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 607) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 607) ≤
        (((17666/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_607_value]
  have hL := validLogNode_sound (16607499937682745976036488202494912842662/100000000000000000000000000000000000:ℚ) 17 173673883018213546170074228257390167549 173673883018213546170074369653721860602
    FearlessGridWitness.S log_receipt_node_607
  have hE := exp_actual_node_607
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_600
#print axioms real_node_pair_601
#print axioms real_node_pair_602
#print axioms real_node_pair_603
#print axioms real_node_pair_604
#print axioms real_node_pair_605
#print axioms real_node_pair_606
#print axioms real_node_pair_607
end GPT6WitnessBridge
