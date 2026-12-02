import GridOriginalIndex
import LogReceipt_056
import ExpReceipt_056
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 56, nodes 448 through 455.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_448_value :
    gridNode 448 = (((712651082796547442527487701928785695925/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 448
       (certifiedNodeIntegers.getD 617 0) =
       712651082796547442527487701928785695925 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_448 :
    (69823639636878001676015047656083756231:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 448))^3 ∧
    (Real.log (gridNode 448))^3 ≤
        (69823639636878001676015102024947768644:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((4790168788840952962877744492292457/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 448) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 448) ≤
        (((4790172202561143504159696646694407/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_448_value]
  have hL := validLogNode_sound (712651082796547442527487701928785695925/100000000000000000000000000000000000:ℚ) 12 69823639636878001676015047656083756231 69823639636878001676015102024947768644
    FearlessGridWitness.S log_receipt_node_448
  have hE := exp_actual_node_448
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_449_value :
    gridNode 449 = (((726904104452478391378037455967361409843/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 449
       (certifiedNodeIntegers.getD 617 0) =
       726904104452478391378037455967361409843 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_449 :
    (70292253109689769968783020279362699451:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 449))^3 ∧
    (Real.log (gridNode 449))^3 ≤
        (70292253109689769968783074891813762344:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((4507729355151154923118175612506978/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 449) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 449) ≤
        (((4507732631839315862308675067631918/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_449_value]
  have hL := validLogNode_sound (726904104452478391378037455967361409843/100000000000000000000000000000000000:ℚ) 12 70292253109689769968783020279362699451 70292253109689769968783074891813762344
    FearlessGridWitness.S log_receipt_node_449
  have hE := exp_actual_node_449
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_450_value :
    gridNode 450 = (((741442186541527959205598205086708638039/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 450
       (certifiedNodeIntegers.getD 617 0) =
       741442186541527959205598205086708638039 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_450 :
    (70762958603467000429991688622816427817:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 450))^3 ∧
    (Real.log (gridNode 450))^3 ≤
        (70762958603467000429991743481667061205:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((4236790500779158402249336369608628/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 450) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 450) ≤
        (((4236793642115535777836001797955702/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_450_value]
  have hL := validLogNode_sound (741442186541527959205598205086708638039/100000000000000000000000000000000000:ℚ) 12 70762958603467000429991688622816427817 70762958603467000429991743481667061205
    FearlessGridWitness.S log_receipt_node_450
  have hE := exp_actual_node_450
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_451_value :
    gridNode 451 = (((756271030272358518389710169188442810799/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 451
       (certifiedNodeIntegers.getD 617 0) =
       756271030272358518389710169188442810799 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_451 :
    (71235760777499148431953838192490042657:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 451))^3 ∧
    (Real.log (gridNode 451))^3 ≤
        (71235760777499148431953893308398613787:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3977202735936335411538131329492560/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 451) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 451) ≤
        (((3977205743780683492782222734193707/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_451_value]
  have hL := validLogNode_sound (756271030272358518389710169188442810799/100000000000000000000000000000000000:ℚ) 12 71235760777499148431953838192490042657 71235760777499148431953893308398613787
    FearlessGridWitness.S log_receipt_node_451
  have hE := exp_actual_node_451
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_452_value :
    gridNode 452 = (((771396450877805688757504372572211667014/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 452
       (certifiedNodeIntegers.getD 617 0) =
       771396450877805688757504372572211667014 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_452 :
    (71710664291075669346982254469797540143:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 452))^3 ∧
    (Real.log (gridNode 452))^3 ≤
        (71710664291075669346982309886007164218:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3728801667046569642795559308958939/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 452) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 452) ≤
        (((3728804543432051046397904254295181/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_452_value]
  have hL := validLogNode_sound (771396450877805688757504372572211667014/100000000000000000000000000000000000:ℚ) 12 71710664291075669346982254469797540143 71710664291075669346982309886007164218
    FearlessGridWitness.S log_receipt_node_452
  have hE := exp_actual_node_452
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_453_value :
    gridNode 453 = (((786824379895361802532654460023655900354/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 453
       (certifiedNodeIntegers.getD 617 0) =
       786824379895361802532654460023655900354 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_453 :
    (72187673803486018547389722840576307674:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 453))^3 ∧
    (Real.log (gridNode 453))^3 ≤
        (72187673803486018547389778728938509588:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3491408539221349341775025670511239/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 453) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 453) ≤
        (((3491411286347788928871142106234019/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_453_value]
  have hL := validLogNode_sound (786824379895361802532654460023655900354/100000000000000000000000000000000000:ℚ) 12 72187673803486018547389722840576307674 72187673803486018547389778728938509588
    FearlessGridWitness.S log_receipt_node_453
  have hE := exp_actual_node_453
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_454_value :
    gridNode 454 = (((802560867493269038583307549224129018361/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 454
       (certifiedNodeIntegers.getD 617 0) =
       802560867493269038583307549224129018361 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_454 :
    (72666793974019651405489028337220967748:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 454))^3 ∧
    (Real.log (gridNode 454))^3 ≤
        (72666793974019651405489085353402157396:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3264830832320510606676642447362983/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 454) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 454) ≤
        (((3264833452547027058089617156635444/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_454_value]
  have hL := validLogNode_sound (802560867493269038583307549224129018361/100000000000000000000000000000000000:ℚ) 12 72666793974019651405489028337220967748 72666793974019651405489085353402157396
    FearlessGridWitness.S log_receipt_node_454
  have hE := exp_actual_node_454
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_455_value :
    gridNode 455 = (((818612084843134419354973700208611598728/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 455
       (certifiedNodeIntegers.getD 617 0) =
       818612084843134419354973700208611598728 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_455 :
    (73148029461966023293592954743145663136:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 455))^3 ∧
    (Real.log (gridNode 455))^3 ≤
        (73148029461966023293593015282245339641:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3048862908393331891519719987299017/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 455) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 455) ≤
        (((3048865404230375293330876254709181/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_455_value]
  have hL := validLogNode_sound (818612084843134419354973700208611598728/100000000000000000000000000000000000:ℚ) 12 73148029461966023293592954743145663136 73148029461966023293593015282245339641
    FearlessGridWitness.S log_receipt_node_455
  have hE := exp_actual_node_455
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_448
#print axioms real_node_pair_449
#print axioms real_node_pair_450
#print axioms real_node_pair_451
#print axioms real_node_pair_452
#print axioms real_node_pair_453
#print axioms real_node_pair_454
#print axioms real_node_pair_455
end GPT6WitnessBridge
