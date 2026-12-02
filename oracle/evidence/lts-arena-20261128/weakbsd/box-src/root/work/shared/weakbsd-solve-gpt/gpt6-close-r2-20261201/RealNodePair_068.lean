import GridOriginalIndex
import LogReceipt_068
import ExpReceipt_068
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 68, nodes 544 through 551.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_544_value :
    gridNode 544 = (((4769726077475683350845263251844236666780/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 544
       (certifiedNodeIntegers.getD 617 0) =
       4769726077475683350845263251844236666780 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_544 :
    (125015867906698841922107114182549098413:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 544))^3 ∧
    (Real.log (gridNode 544))^3 ≤
        (125015867906698841922107214390203703769:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((147121517490793653699503808/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 544) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 544) ≤
        (((147122219221805718356284987/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_544_value]
  have hL := validLogNode_sound (4769726077475683350845263251844236666780/100000000000000000000000000000000000:ℚ) 15 125015867906698841922107114182549098413 125015867906698841922107214390203703769
    FearlessGridWitness.S log_receipt_node_544
  have hE := exp_actual_node_544
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_545_value :
    gridNode 545 = (((4865120599025197017862168516881121400115/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 545
       (certifiedNodeIntegers.getD 617 0) =
       4865120599025197017862168516881121400115 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_545 :
    (125706561752111476131483819286944648398:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 545))^3 ∧
    (Real.log (gridNode 545))^3 ≤
        (125706561752111476131483919863348361208:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97955701633457975955825119/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 545) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 545) ≤
        (((97956178200919063004237550/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_545_value]
  have hL := validLogNode_sound (4865120599025197017862168516881121400115/100000000000000000000000000000000000:ℚ) 15 125706561752111476131483819286944648398 125706561752111476131483919863348361208
    FearlessGridWitness.S log_receipt_node_545
  have hE := exp_actual_node_545
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_546_value :
    gridNode 546 = (((4962423011005700958219411887218743828117/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 546
       (certifiedNodeIntegers.getD 617 0) =
       4962423011005700958219411887218743828117 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_546 :
    (126399794910277288251328629444167648749:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 546))^3 ∧
    (Real.log (gridNode 546))^3 ≤
        (126399794910277288251328730389997694553:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((64691960709896234857819075/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 546) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 546) ≤
        (((64692281739567230578082081/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_546_value]
  have hL := validLogNode_sound (4962423011005700958219411887218743828117/100000000000000000000000000000000000:ℚ) 15 126399794910277288251328629444167648749 126399794910277288251328730389997694553
    FearlessGridWitness.S log_receipt_node_546
  have hE := exp_actual_node_546
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_547_value :
    gridNode 547 = (((5061671471225814977383800124963118704679/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 547
       (certifiedNodeIntegers.getD 617 0) =
       5061671471225814977383800124963118704679 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_547 :
    (127095572040485733653954330168077733990:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 547))^3 ∧
    (Real.log (gridNode 547))^3 ≤
        (127095572040485733653954431484011339710:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((42370864043166929209938863/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 547) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 547) ≤
        (((42371078511103450355665214/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_547_value]
  have hL := validLogNode_sound (5061671471225814977383800124963118704679/100000000000000000000000000000000000:ℚ) 15 127095572040485733653954330168077733990 127095572040485733653954431484011339710
    FearlessGridWitness.S log_receipt_node_547
  have hE := exp_actual_node_547
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_548_value :
    gridNode 548 = (((5162904900650331276931476127462381078772/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 548
       (certifiedNodeIntegers.getD 617 0) =
       5162904900650331276931476127462381078772 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_548 :
    (127793897802026267711673706972534525532:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 548))^3 ∧
    (Real.log (gridNode 548))^3 ≤
        (127793897802026267711673808659248931563:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((27517480462763762299963532/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 548) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 548) ≤
        (((27517622533265244981328003/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_548_value]
  have hL := validLogNode_sound (5162904900650331276931476127462381078772/100000000000000000000000000000000000:ℚ) 15 127793897802026267711673706972534525532 127793897802026267711673808659248931563
    FearlessGridWitness.S log_receipt_node_548
  have hE := exp_actual_node_548
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_549_value :
    gridNode 549 = (((5266162998663337902470105650011628700347/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 549
       (certifiedNodeIntegers.getD 617 0) =
       5266162998663337902470105650011628700347 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_549 :
    (128494776854188345796799545371397563063:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 549))^3 ∧
    (Real.log (gridNode 549))^3 ≤
        (128494776854188345796799647429570106386:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((17717434673562863065293805/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 549) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 549) ≤
        (((17717527976707446785103678/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_549_value]
  have hL := validLogNode_sound (5266162998663337902470105650011628700347/100000000000000000000000000000000000:ℚ) 15 128494776854188345796799545371397563063 128494776854188345796799647429570106386
    FearlessGridWitness.S log_receipt_node_549
  have hE := exp_actual_node_549
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_550_value :
    gridNode 550 = (((5371486258636604660519507763011861274353/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 550
       (certifiedNodeIntegers.getD 617 0) =
       5371486258636604660519507763011861274353 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_550 :
    (129198213856261423281644630878525841785:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 550))^3 ∧
    (Real.log (gridNode 550))^3 ≤
        (129198213856261423281644733308834501545:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((11307558856197836828383825/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 550) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 550) ≤
        (((11307619594757979644255279/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_550_value]
  have hL := validLogNode_sound (5371486258636604660519507763011861274353/100000000000000000000000000000000000:ℚ) 15 129198213856261423281644630878525841785 129198213856261423281644733308834501545
    FearlessGridWitness.S log_receipt_node_550
  have hE := exp_actual_node_550
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_551_value :
    gridNode 551 = (((5478915983809336753729897918272098499840/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 551
       (certifiedNodeIntegers.getD 617 0) =
       5478915983809336753729897918272098499840 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_551 :
    (129904213467534955538521749007775085241:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 551))^3 ∧
    (Real.log (gridNode 551))^3 ≤
        (129904213467534955538521851810901762978:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((7152143739716370572086708/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 551) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 551) ≤
        (((7152182925818373188271045/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_551_value]
  have hL := validLogNode_sound (5478915983809336753729897918272098499840/100000000000000000000000000000000000:ℚ) 15 129904213467534955538521749007775085241 129904213467534955538521851810901762978
    FearlessGridWitness.S log_receipt_node_551
  have hE := exp_actual_node_551
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_544
#print axioms real_node_pair_545
#print axioms real_node_pair_546
#print axioms real_node_pair_547
#print axioms real_node_pair_548
#print axioms real_node_pair_549
#print axioms real_node_pair_550
#print axioms real_node_pair_551
end GPT6WitnessBridge
