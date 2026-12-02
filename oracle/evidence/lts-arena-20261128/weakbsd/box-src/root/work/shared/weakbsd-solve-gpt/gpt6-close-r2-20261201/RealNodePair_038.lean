import GridOriginalIndex
import LogReceipt_038
import ExpReceipt_038
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 38, nodes 304 through 311.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_304_value :
    gridNode 304 = (((41157805986758333150464580834318471110/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 304
       (certifiedNodeIntegers.getD 617 0) =
       41157805986758333150464580834318471110 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_304 :
    (21816706644922841358226458563440952115:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 304))^3 ∧
    (Real.log (gridNode 304))^3 ≤
        (21816706644922841358226475253158790877:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((83904677951194781608712698761382611/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 304) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 304) ≤
        (((83904681404527309171221796982260410/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_304_value]
  have hL := validLogNode_sound (41157805986758333150464580834318471110/100000000000000000000000000000000000:ℚ) 8 21816706644922841358226458563440952115 21816706644922841358226475253158790877
    FearlessGridWitness.S log_receipt_node_304
  have hE := exp_actual_node_304
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_305_value :
    gridNode 305 = (((41980962106493499813473872451004840532/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 305
       (certifiedNodeIntegers.getD 617 0) =
       41980962106493499813473872451004840532 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_305 :
    (22032712080622144341015011905675160714:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 305))^3 ∧
    (Real.log (gridNode 305))^3 ≤
        (22032712080622144341015028705374649587:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((83610707483440116469173107335811408/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 305) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 305) ≤
        (((83610710993498132706390898009217603/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_305_value]
  have hL := validLogNode_sound (41980962106493499813473872451004840532/100000000000000000000000000000000000:ℚ) 8 22032712080622144341015011905675160714 22032712080622144341015028705374649587
    FearlessGridWitness.S log_receipt_node_305
  have hE := exp_actual_node_305
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_306_value :
    gridNode 306 = (((42820581348623369809743349900024937342/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 306
       (certifiedNodeIntegers.getD 617 0) =
       42820581348623369809743349900024937342 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_306 :
    (22250138599605335879203146974737295438:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 306))^3 ∧
    (Real.log (gridNode 306))^3 ≤
        (22250138599605335879203163884781116182:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((83311918648451257011346716800397062/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 306) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 306) ≤
        (((83311922215916123187705326865855017/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_306_value]
  have hL := validLogNode_sound (42820581348623369809743349900024937342/100000000000000000000000000000000000:ℚ) 8 22250138599605335879203146974737295438 22250138599605335879203163884781116182
    FearlessGridWitness.S log_receipt_node_306
  have hE := exp_actual_node_306
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_307_value :
    gridNode 307 = (((43676992975595837205938216898025436088/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 307
       (certifiedNodeIntegers.getD 617 0) =
       43676992975595837205938216898025436088 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_307 :
    (22468990861161871345103649284479898855:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 307))^3 ∧
    (Real.log (gridNode 307))^3 ≤
        (22468990861161871345103666305237847263:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((83008253999622111184479298707654403/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 307) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 307) ≤
        (((83008257625173117219031642951709473/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_307_value]
  have hL := validLogNode_sound (43676992975595837205938216898025436088/100000000000000000000000000000000000:ℚ) 8 22468990861161871345103649284479898855 22468990861161871345103666305237847263
    FearlessGridWitness.S log_receipt_node_307
  have hE := exp_actual_node_307
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_308_value :
    gridNode 308 = (((44550532835107753950056981235985944809/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 308
       (certifiedNodeIntegers.getD 617 0) =
       44550532835107753950056981235985944809 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_308 :
    (22689273524581206111029304348725135732:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 308))^3 ∧
    (Real.log (gridNode 308))^3 ≤
        (22689273524581206111029321480604599429:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((82699656287438568040029547299142428/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 308) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 308) ≤
        (((82699659971752402994758515571248452/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_308_value]
  have hL := validLogNode_sound (44550532835107753950056981235985944809/100000000000000000000000000000000000:ℚ) 8 22689273524581206111029304348725135732 22689273524581206111029321480604599429
    FearlessGridWitness.S log_receipt_node_308
  have hE := exp_actual_node_308
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_309_value :
    gridNode 309 = (((45441543491809909029058120860705663705/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 309
       (certifiedNodeIntegers.getD 617 0) =
       45441543491809909029058120860705663705 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_309 :
    (22910991249152795549292897681147320598:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 309))^3 ∧
    (Real.log (gridNode 309))^3 ≤
        (22910991249152795549292914924741653509:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((82386068505130058665677461894223608/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 309) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 309) ≤
        (((82386072248880258821668727326773759/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_309_value]
  have hL := validLogNode_sound (45441543491809909029058120860705663705/100000000000000000000000000000000000:ℚ) 8 22910991249152795549292897681147320598 22910991249152795549292914924741653509
    FearlessGridWitness.S log_receipt_node_309
  have hE := exp_actual_node_309
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_310_value :
    gridNode 310 = (((46350374361646107209639283277919776979/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 310
       (certifiedNodeIntegers.getD 617 0) =
       46350374361646107209639283277919776979 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_310 :
    (23134148694166095032207214794744299170:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 310))^3 ∧
    (Real.log (gridNode 310))^3 ≤
        (23134148694166095032207232151511867566:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((82067433936235554492638904681868549/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 310) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 310) ≤
        (((82067437740091928491899814633108879/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_310_value]
  have hL := validLogNode_sound (46350374361646107209639283277919776979/100000000000000000000000000000000000:ℚ) 8 23134148694166095032207214794744299170 23134148694166095032207232151511867566
    FearlessGridWitness.S log_receipt_node_310
  have hE := exp_actual_node_310
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_311_value :
    gridNode 311 = (((47277381848879029353832068943478172518/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 311
       (certifiedNodeIntegers.getD 617 0) =
       47277381848879029353832068943478172518 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_311 :
    (23358750518910559932085041199592792066:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 311))^3 ∧
    (Real.log (gridNode 311))^3 ≤
        (23358750518910559932085058674790044966:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((81743696204127880013776151029137589/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 311) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 311) ≤
        (((81743700068755910549840028649181153/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_311_value]
  have hL := validLogNode_sound (47277381848879029353832068943478172518/100000000000000000000000000000000000:ℚ) 8 23358750518910559932085041199592792066 23358750518910559932085058674790044966
    FearlessGridWitness.S log_receipt_node_311
  have hE := exp_actual_node_311
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_304
#print axioms real_node_pair_305
#print axioms real_node_pair_306
#print axioms real_node_pair_307
#print axioms real_node_pair_308
#print axioms real_node_pair_309
#print axioms real_node_pair_310
#print axioms real_node_pair_311
end GPT6WitnessBridge
