import GridOriginalIndex
import LogReceipt_003
import ExpReceipt_003
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 3, nodes 24 through 31.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_024_value :
    gridNode 24 = (((160843724947522540369494517170840443/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 24
       (certifiedNodeIntegers.getD 617 0) =
       160843724947522540369494517170840443 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_024 :
    (10735002905177808657823932600358959:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 24))^3 ∧
    (Real.log (gridNode 24))^3 ≤
        (10735002905177808657823932600359271:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99931442899345947747145798069095332/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 24) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 24) ≤
        (((99931442915419293263749900490427960/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_024_value]
  have hL := validLogNode_sound (160843724947522540369494517170840443/100000000000000000000000000000000000:ℚ) 0 10735002905177808657823932600358959 10735002905177808657823932600359271
    FearlessGridWitness.S log_receipt_node_024
  have hE := exp_actual_node_024
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_025_value :
    gridNode 25 = (((164060599446472991176884407514257251/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 25
       (certifiedNodeIntegers.getD 617 0) =
       164060599446472991176884407514257251 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_025 :
    (12133566290032064545609009467634674:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 25))^3 ∧
    (Real.log (gridNode 25))^3 ≤
        (12133566290032064545609009467636983:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99930072236848025160385099913313758/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 25) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 25) ≤
        (((99930072253242612715636587984160629/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_025_value]
  have hL := validLogNode_sound (164060599446472991176884407514257251/100000000000000000000000000000000000:ℚ) 0 12133566290032064545609009467634674 12133566290032064545609009467636983
    FearlessGridWitness.S log_receipt_node_025
  have hE := exp_actual_node_025
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_026_value :
    gridNode 26 = (((167341811435402451000422095664542396/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 26
       (certifiedNodeIntegers.getD 617 0) =
       167341811435402451000422095664542396 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_026 :
    (13648611911270628253031932825788210:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 26))^3 ∧
    (Real.log (gridNode 26))^3 ≤
        (13648611911270628253031932825804043:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99928674180467949326253588081097857/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 26) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 26) ≤
        (((99928674197190194679350390626495912/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_026_value]
  have hL := validLogNode_sound (167341811435402451000422095664542396/100000000000000000000000000000000000:ℚ) 0 13648611911270628253031932825788210 13648611911270628253031932825804043
    FearlessGridWitness.S log_receipt_node_026
  have hE := exp_actual_node_026
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_027_value :
    gridNode 27 = (((170688647664110500020430537577833243/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 27
       (certifiedNodeIntegers.getD 617 0) =
       170688647664110500020430537577833243 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_027 :
    (15284799058348872092878216534395756:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 27))^3 ∧
    (Real.log (gridNode 27))^3 ≤
        (15284799058348872092878216534496199:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99927248183110254564030850339542082/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 27) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 27) ≤
        (((99927248200166701422657553623538561/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_027_value]
  have hL := validLogNode_sound (170688647664110500020430537577833243/100000000000000000000000000000000000:ℚ) 0 15284799058348872092878216534395756 15284799058348872092878216534496199
    FearlessGridWitness.S log_receipt_node_027
  have hE := exp_actual_node_027
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_028_value :
    gridNode 28 = (((174102420617392710020839148329389907/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 28
       (certifiedNodeIntegers.getD 617 0) =
       174102420617392710020839148329389907 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_028 :
    (17046787020722168377933374452757539:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 28))^3 ∧
    (Real.log (gridNode 28))^3 ≤
        (17046787020722168377933374453350104:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99925793686769148592580921789741008/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 28) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 28) ≤
        (((99925793704166471157076067091632756/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_028_value]
  have hL := validLogNode_sound (174102420617392710020839148329389907/100000000000000000000000000000000000:ℚ) 0 17046787020722168377933374452757539 17046787020722168377933374453350104
    FearlessGridWitness.S log_receipt_node_028
  have hE := exp_actual_node_028
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_029_value :
    gridNode 29 = (((177584469029740564221255931295977705/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 29
       (certifiedNodeIntegers.getD 617 0) =
       177584469029740564221255931295977705 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_029 :
    (18939235087845889420982920438740661:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 29))^3 ∧
    (Real.log (gridNode 29))^3 ≤
        (18939235087845889420982920442007474:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99924310122311580884276510136627336/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 29) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 29) ≤
        (((99924310140056586442085961337879493/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_029_value]
  have hL := validLogNode_sound (177584469029740564221255931295977705/100000000000000000000000000000000000:ℚ) 0 18939235087845889420982920438740661 18939235087845889420982920442007474
    FearlessGridWitness.S log_receipt_node_029
  have hE := exp_actual_node_029
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_030_value :
    gridNode 30 = (((181136158410335375505681049921897259/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 30
       (certifiedNodeIntegers.getD 617 0) =
       181136158410335375505681049921897259 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_030 :
    (20966802549175407534812368343232084:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 30))^3 ∧
    (Real.log (gridNode 30))^3 ≤
        (20966802549175407534812368360136519:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99922796909256023826805997531257413/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 30) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 30) ≤
        (((99922796927355655398204015582632228/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_030_value]
  have hL := validLogNode_sound (181136158410335375505681049921897259/100000000000000000000000000000000000:ℚ) 0 20966802549175407534812368343232084 20966802549175407534812368360136519
    FearlessGridWitness.S log_receipt_node_030
  have hE := exp_actual_node_030
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_031_value :
    gridNode 31 = (((184758881578542083015794670920335204/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 31
       (certifiedNodeIntegers.getD 617 0) =
       184758881578542083015794670920335204 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_031 :
    (23134148694166095032207231985102592:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 31))^3 ∧
    (Real.log (gridNode 31))^3 ≤
        (23134148694166095032207232067535847:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99921253455546883023278470301056574/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 31) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 31) ≤
        (((99921253474008222059356793939518207/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_031_value]
  have hL := validLogNode_sound (184758881578542083015794670920335204/100000000000000000000000000000000000:ℚ) 0 23134148694166095032207231985102592 23134148694166095032207232067535847
    FearlessGridWitness.S log_receipt_node_031
  have hE := exp_actual_node_031
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_024
#print axioms real_node_pair_025
#print axioms real_node_pair_026
#print axioms real_node_pair_027
#print axioms real_node_pair_028
#print axioms real_node_pair_029
#print axioms real_node_pair_030
#print axioms real_node_pair_031
end GPT6WitnessBridge
