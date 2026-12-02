import GridOriginalIndex
import LogReceipt_051
import ExpReceipt_051
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 51, nodes 408 through 415.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_408_value :
    gridNode 408 = (((322752844769936610765452514308963733202/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 408
       (certifiedNodeIntegers.getD 617 0) =
       322752844769936610765452514308963733202 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_408 :
    (52741069273138573935888939730647381871:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 408))^3 ∧
    (Real.log (gridNode 408))^3 ≤
        (52741069273138573935888981066304917944:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((25254776734832196441616752940510359/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 408) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 408) ≤
        (((25254784885884547025915474455863688/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_408_value]
  have hL := validLogNode_sound (322752844769936610765452514308963733202/100000000000000000000000000000000000:ℚ) 11 52741069273138573935888939730647381871 52741069273138573935888981066304917944
    FearlessGridWitness.S log_receipt_node_408
  have hE := exp_actual_node_408
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_409_value :
    gridNode 409 = (((329207901665335342980761564595143007866/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 409
       (certifiedNodeIntegers.getD 617 0) =
       329207901665335342980761564595143007866 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_409 :
    (53129822524685260787513204840288686688:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 409))^3 ∧
    (Real.log (gridNode 409))^3 ≤
        (53129822524685260787513246378820384102:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((24569165408197319777623581659117141/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 409) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 409) ≤
        (((24569173496562040855521328120603560/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_409_value]
  have hL := validLogNode_sound (329207901665335342980761564595143007866/100000000000000000000000000000000000:ℚ) 11 53129822524685260787513204840288686688 53129822524685260787513246378820384102
    FearlessGridWitness.S log_receipt_node_409
  have hE := exp_actual_node_409
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_410_value :
    gridNode 410 = (((335792059698642049840376795887045868023/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 410
       (certifiedNodeIntegers.getD 617 0) =
       335792059698642049840376795887045868023 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_410 :
    (53520481425619194915066745118026294027:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 410))^3 ∧
    (Real.log (gridNode 410))^3 ≤
        (53520481425619194915066786859929212452:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((23889013299807061395667374515989749/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 410) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 410) ≤
        (((23889021321549388324747834224289550/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_410_value]
  have hL := validLogNode_sound (335792059698642049840376795887045868023/100000000000000000000000000000000000:ℚ) 11 53520481425619194915066745118026294027 53520481425619194915066786859929212452
    FearlessGridWitness.S log_receipt_node_410
  have hE := exp_actual_node_410
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_411_value :
    gridNode 411 = (((342507900892614890837184331804786785383/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 411
       (certifiedNodeIntegers.getD 617 0) =
       342507900892614890837184331804786785383 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_411 :
    (53913050635229831690862346077717617837:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 411))^3 ∧
    (Real.log (gridNode 411))^3 ≤
        (53913050635229831690862388023491044343:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((23214651932190412706687245504534216/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 411) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 411) ≤
        (((23214659883393477628769840037569650/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_411_value]
  have hL := validLogNode_sound (342507900892614890837184331804786785383/100000000000000000000000000000000000:ℚ) 11 53913050635229831690862346077717617837 53913050635229831690862388023491044343
    FearlessGridWitness.S log_receipt_node_411
  have hE := exp_actual_node_411
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_412_value :
    gridNode 412 = (((349358058910467188653928018440882521090/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 412
       (certifiedNodeIntegers.getD 617 0) =
       349358058910467188653928018440882521090 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_412 :
    (54307534812806626487212793233209712575:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 412))^3 ∧
    (Real.log (gridNode 412))^3 ≤
        (54307534812806626487212835383365553401:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((22546411025241693751781656441806363/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 412) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 412) ≤
        (((22546418902013460834543626960610377/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_412_value]
  have hL := validLogNode_sound (349358058910467188653928018440882521090/100000000000000000000000000000000000:ℚ) 11 54307534812806626487212793233209712575 54307534812806626487212835383365553401
    FearlessGridWitness.S log_receipt_node_412
  have hE := exp_actual_node_412
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_413_value :
    gridNode 413 = (((356345220088676532427006578809700171511/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 413
       (certifiedNodeIntegers.getD 617 0) =
       356345220088676532427006578809700171511 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_413 :
    (54703938617639034676430872098295824301:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 413))^3 ∧
    (Real.log (gridNode 413))^3 ≤
        (54703938617639034676430914453412589347:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((21884617903277903626903467798240296/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 413) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 413) ≤
        (((21884625701758276402578660839828013/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_413_value]
  have hL := validLogNode_sound (356345220088676532427006578809700171511/100000000000000000000000000000000000:ℚ) 11 54703938617639034676430872098295824301 54703938617639034676430914453412589347
    FearlessGridWitness.S log_receipt_node_413
  have hE := exp_actual_node_413
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_414_value :
    gridNode 414 = (((363472124490450063075546710385894174941/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 414
       (certifiedNodeIntegers.getD 617 0) =
       363472124490450063075546710385894174941 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_414 :
    (55102266709016511630829368186507641114:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 414))^3 ∧
    (Real.log (gridNode 414))^3 ≤
        (55102266709016511630829410747492928755:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((21229596888206031760527316392210451/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 414) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 414) ≤
        (((21229604604574117134887081495248319/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_414_value]
  have hL := validLogNode_sound (363472124490450063075546710385894174941/100000000000000000000000000000000000:ℚ) 11 55102266709016511630829368186507641114 55102266709016511630829410747492928755
    FearlessGridWitness.S log_receipt_node_414
  have hE := exp_actual_node_414
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_415_value :
    gridNode 415 = (((370741566980259064337057644593612058439/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 415
       (certifiedNodeIntegers.getD 617 0) =
       370741566980259064337057644593612058439 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_415 :
    (55502523746228512722721067010181632601:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 415))^3 ∧
    (Real.log (gridNode 415))^3 ≤
        (55502523746228512722721109779471900170:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((20581668680165427960030997727909686/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 415) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 415) ≤
        (((20581676310646939981331071573008106/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_415_value]
  have hL := validLogNode_sound (370741566980259064337057644593612058439/100000000000000000000000000000000000:ℚ) 11 55502523746228512722721067010181632601 55502523746228512722721109779471900170
    FearlessGridWitness.S log_receipt_node_415
  have hE := exp_actual_node_415
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_408
#print axioms real_node_pair_409
#print axioms real_node_pair_410
#print axioms real_node_pair_411
#print axioms real_node_pair_412
#print axioms real_node_pair_413
#print axioms real_node_pair_414
#print axioms real_node_pair_415
end GPT6WitnessBridge
