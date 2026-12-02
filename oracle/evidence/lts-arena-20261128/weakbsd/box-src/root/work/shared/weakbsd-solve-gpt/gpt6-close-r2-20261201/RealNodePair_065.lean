import GridOriginalIndex
import LogReceipt_065
import ExpReceipt_065
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 65, nodes 520 through 527.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_520_value :
    gridNode 520 = (((2965441193948891420082550653247322260289/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 520
       (certifiedNodeIntegers.getD 617 0) =
       2965441193948891420082550653247322260289 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_520 :
    (109188895290165026024255377559887396429:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 520))^3 ∧
    (Real.log (gridNode 520))^3 ≤
        (109188895290165026024255463021455731977:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((322666963784671550382778679401/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 520) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 520) ≤
        (((322667920635996626329622130712/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_520_value]
  have hL := validLogNode_sound (2965441193948891420082550653247322260289/100000000000000000000000000000000000:ℚ) 14 109188895290165026024255377559887396429 109188895290165026024255463021455731977
    FearlessGridWitness.S log_receipt_node_520
  have hE := exp_actual_node_520
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_521_value :
    gridNode 521 = (((3024750017827869248484201666312268705494/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 521
       (certifiedNodeIntegers.getD 617 0) =
       3024750017827869248484201666312268705494 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_521 :
    (109820043416338002076233215560581610951:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 521))^3 ∧
    (Real.log (gridNode 521))^3 ≤
        (109820043416338002076233301368330757013:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((250570299764972877757713251674/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 521) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 521) ≤
        (((250571057678637808101868908612/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_521_value]
  have hL := validLogNode_sound (3024750017827869248484201666312268705494/100000000000000000000000000000000000:ℚ) 14 109820043416338002076233215560581610951 109820043416338002076233301368330757013
    FearlessGridWitness.S log_receipt_node_521
  have hE := exp_actual_node_521
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_522_value :
    gridNode 522 = (((3085245018184426633453885699638514079603/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 522
       (certifiedNodeIntegers.getD 617 0) =
       3085245018184426633453885699638514079603 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_522 :
    (110453619032317227103172306225268237526:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 522))^3 ∧
    (Real.log (gridNode 522))^3 ≤
        (110453619032317227103172392436315319287:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((193601262197717697115869378900/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 522) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 522) ≤
        (((193601859505968827520612992090/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_522_value]
  have hL := validLogNode_sound (3085245018184426633453885699638514079603/100000000000000000000000000000000000:ℚ) 14 110453619032317227103172306225268237526 110453619032317227103172392436315319287
    FearlessGridWitness.S log_receipt_node_522
  have hE := exp_actual_node_522
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_523_value :
    gridNode 523 = (((3146949918548115166122963413631284361195/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 523
       (certifiedNodeIntegers.getD 617 0) =
       3146949918548115166122963413631284361195 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_523 :
    (111089626797392156477385434898536458257:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 523))^3 ∧
    (Real.log (gridNode 523))^3 ≤
        (111089626797392156477385521740043832860:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((148814876435573095250248829636/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 523) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 523) ≤
        (((148815344749273252418618866643/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_523_value]
  have hL := validLogNode_sound (3146949918548115166122963413631284361195/100000000000000000000000000000000000:ℚ) 14 111089626797392156477385434898536458257 111089626797392156477385521740043832860
    FearlessGridWitness.S log_receipt_node_523
  have hE := exp_actual_node_523
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_524_value :
    gridNode 524 = (((3209888916919077469445422681903910048418/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 524
       (certifiedNodeIntegers.getD 617 0) =
       3209888916919077469445422681903910048418 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_524 :
    (111728071370852245571185386457888046121:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 524))^3 ∧
    (Real.log (gridNode 524))^3 ≤
        (111728071370852245571185474796480851255:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((113788736490617502585672109063/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 524) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 524) ≤
        (((113789101740407839357540992494/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_524_value]
  have hL := validLogNode_sound (3209888916919077469445422681903910048418/100000000000000000000000000000000000:ℚ) 14 111728071370852245571185386457888046121 111728071370852245571185474796480851255
    FearlessGridWitness.S log_receipt_node_524
  have hE := exp_actual_node_524
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_525_value :
    gridNode 525 = (((3274086695257459018834331135541988249386/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 525
       (certifiedNodeIntegers.getD 617 0) =
       3274086695257459018834331135541988249386 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_525 :
    (112368957411986949756884944130898656530:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 525))^3 ∧
    (Real.log (gridNode 525))^3 ≤
        (112368957411986949756885037131357090364:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((86540870732656218658640145746/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 525) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 525) ≤
        (((86541154075433524599571537535/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_525_value]
  have hL := validLogNode_sound (3274086695257459018834331135541988249386/100000000000000000000000000000000000:ℚ) 14 112368957411986949756884944130898656530 112368957411986949756885037131357090364
    FearlessGridWitness.S log_receipt_node_525
  have hE := exp_actual_node_525
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_526_value :
    gridNode 526 = (((3339568429162608199211017758252828014373/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 526
       (certifiedNodeIntegers.getD 617 0) =
       3339568429162608199211017758252828014373 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_526 :
    (113012289580085724406796900536938717958:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 526))^3 ∧
    (Real.log (gridNode 526))^3 ≤
        (113012289580085724406796994222914893866:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((65458445234937115882586109754/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 526) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 526) ≤
        (((65458663838259264721556756302/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_526_value]
  have hL := validLogNode_sound (3339568429162608199211017758252828014373/100000000000000000000000000000000000:ℚ) 15 113012289580085724406796900536938717958 113012289580085724406796994222914893866
    FearlessGridWitness.S log_receipt_node_526
  have hE := exp_actual_node_526
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_527_value :
    gridNode 527 = (((3406359797745860363195238113417884574660/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 527
       (certifiedNodeIntegers.getD 617 0) =
       3406359797745860363195238113417884574660 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_527 :
    (113658072534438024893234037560437837810:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 527))^3 ∧
    (Real.log (gridNode 527))^3 ≤
        (113658072534438024893234131602973068033:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((49236253548146973383930600433/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 527) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 527) ≤
        (((49236421264827302930225450981/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_527_value]
  have hL := validLogNode_sound (3406359797745860363195238113417884574660/100000000000000000000000000000000000:ℚ) 15 113658072534438024893234037560437837810 113658072534438024893234131602973068033
    FearlessGridWitness.S log_receipt_node_527
  have hE := exp_actual_node_527
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_520
#print axioms real_node_pair_521
#print axioms real_node_pair_522
#print axioms real_node_pair_523
#print axioms real_node_pair_524
#print axioms real_node_pair_525
#print axioms real_node_pair_526
#print axioms real_node_pair_527
end GPT6WitnessBridge
