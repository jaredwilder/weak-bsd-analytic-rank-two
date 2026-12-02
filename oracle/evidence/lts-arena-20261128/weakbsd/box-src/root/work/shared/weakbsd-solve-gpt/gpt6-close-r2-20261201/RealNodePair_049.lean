import GridOriginalIndex
import LogReceipt_049
import ExpReceipt_049
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 49, nodes 392 through 399.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_392_value :
    gridNode 392 = (((235107958637020455541953368487488498077/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 392
       (certifiedNodeIntegers.getD 617 0) =
       235107958637020455541953368487488498077 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_392 :
    (46776383584861630029049141528077891182:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 392))^3 ∧
    (Real.log (gridNode 392))^3 ≤
        (46776383584861630029049179685291930904:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((36697767843937307820603261145663504/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 392) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 392) ≤
        (((36697776471875606392435740896810138/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_392_value]
  have hL := validLogNode_sound (235107958637020455541953368487488498077/100000000000000000000000000000000000:ℚ) 11 46776383584861630029049141528077891182 46776383584861630029049179685291930904
    FearlessGridWitness.S log_receipt_node_392
  have hE := exp_actual_node_392
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_393_value :
    gridNode 393 = (((239810117809760864652792435857238268038/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 393
       (certifiedNodeIntegers.getD 617 0) =
       239810117809760864652792435857238268038 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_393 :
    (47135280109578291100343833833082039771:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 393))^3 ∧
    (Real.log (gridNode 393))^3 ≤
        (47135280109578291100343872185224058675:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((35969337752456596083723055192443196/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 393) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 393) ≤
        (((35969346378268754317892035962485501/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_393_value]
  have hL := validLogNode_sound (239810117809760864652792435857238268038/100000000000000000000000000000000000:ℚ) 11 47135280109578291100343833833082039771 47135280109578291100343872185224058675
    FearlessGridWitness.S log_receipt_node_393
  have hE := exp_actual_node_393
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_394_value :
    gridNode 394 = (((244606320165956081945848284574383033398/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 394
       (certifiedNodeIntegers.getD 617 0) =
       244606320165956081945848284574383033398 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_394 :
    (47496007735050913490563233084428748228:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 394))^3 ∧
    (Real.log (gridNode 394))^3 ≤
        (47496007735050913490563271631995378292:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((35241232666408418119569097896591776/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 394) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 394) ≤
        (((35241241286637713043257195789450117/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_394_value]
  have hL := validLogNode_sound (244606320165956081945848284574383033398/100000000000000000000000000000000000:ℚ) 11 47496007735050913490563233084428748228 47496007735050913490563271631995378292
    FearlessGridWitness.S log_receipt_node_394
  have hE := exp_actual_node_394
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_395_value :
    gridNode 395 = (((249498446569275203584765250265870694065/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 395
       (certifiedNodeIntegers.getD 617 0) =
       249498446569275203584765250265870694065 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_395 :
    (47858571120568952572020124795977652302:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 395))^3 ∧
    (Real.log (gridNode 395))^3 ≤
        (47858571120568952572020163539465525507:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((34513747106040192960895344150322809/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 395) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 395) ≤
        (((34513755717167555434146515479724836/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_395_value]
  have hL := validLogNode_sound (249498446569275203584765250265870694065/100000000000000000000000000000000000:ℚ) 11 47858571120568952572020124795977652302 47858571120568952572020163539465525507
    FearlessGridWitness.S log_receipt_node_395
  have hE := exp_actual_node_395
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_396_value :
    gridNode 396 = (((254488415500660707656460555271188107946/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 396
       (certifiedNodeIntegers.getD 617 0) =
       254488415500660707656460555271188107946 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_396 :
    (48222974925421863717027294481588387760:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 396))^3 ∧
    (Real.log (gridNode 396))^3 ≤
        (48222974925421863717027333421494135521:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((33787180723829206517374341723482093/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 396) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 396) ≤
        (((33787189322276387261688640745840945/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_396_value]
  have hL := validLogNode_sound (254488415500660707656460555271188107946/100000000000000000000000000000000000:ℚ) 11 48222974925421863717027294481588387760 48222974925421863717027333421494135521
    FearlessGridWitness.S log_receipt_node_396
  have hE := exp_actual_node_396
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_397_value :
    gridNode 397 = (((259578183810673921809589766376611870104/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 397
       (certifiedNodeIntegers.getD 617 0) =
       259578183810673921809589766376611870104 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_397 :
    (48589223808899102297897527655120589794:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 397))^3 ∧
    (Real.log (gridNode 397))^3 ≤
        (48589223808899102297897566791940844099:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((33061838026768621350772685307058825/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 397) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 397) ≤
        (((33061846608901603649244866436768701/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_397_value]
  have hL := validLogNode_sound (259578183810673921809589766376611870104/100000000000000000000000000000000000:ℚ) 11 48589223808899102297897527655120589794 48589223808899102297897566791940844099
    FearlessGridWitness.S log_receipt_node_397
  have hE := exp_actual_node_397
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_398_value :
    gridNode 398 = (((264769747486887400245781561704144107506/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 398
       (certifiedNodeIntegers.getD 617 0) =
       264769747486887400245781561704144107506 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_398 :
    (48957322430290123686943609830433894171:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 398))^3 ∧
    (Real.log (gridNode 398))^3 ≤
        (48957322430290123686943649164665287003:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((32338028077703435760542550374626884/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 398) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 398) ≤
        (((32338036639836097614757392458921154/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_398_value]
  have hL := validLogNode_sound (264769747486887400245781561704144107506/100000000000000000000000000000000000:ℚ) 11 48957322430290123686943609830433894171 48957322430290123686943649164665287003
    FearlessGridWitness.S log_receipt_node_398
  have hE := exp_actual_node_398
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_399_value :
    gridNode 399 = (((270065142436625148250697192938226989656/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 399
       (certifiedNodeIntegers.getD 617 0) =
       270065142436625148250697192938226989656 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_399 :
    (49327275448884383256478326521387936455:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 399))^3 ∧
    (Real.log (gridNode 399))^3 ≤
        (49327275448884383256478366053527099413:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((31616064175511296867094054114073026/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 399) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 399) ≤
        (((31616072713909324673821957177191895/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_399_value]
  have hL := validLogNode_sound (270065142436625148250697192938226989656/100000000000000000000000000000000000:ℚ) 11 49327275448884383256478326521387936455 49327275448884383256478366053527099413
    FearlessGridWitness.S log_receipt_node_399
  have hE := exp_actual_node_399
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_392
#print axioms real_node_pair_393
#print axioms real_node_pair_394
#print axioms real_node_pair_395
#print axioms real_node_pair_396
#print axioms real_node_pair_397
#print axioms real_node_pair_398
#print axioms real_node_pair_399
end GPT6WitnessBridge
