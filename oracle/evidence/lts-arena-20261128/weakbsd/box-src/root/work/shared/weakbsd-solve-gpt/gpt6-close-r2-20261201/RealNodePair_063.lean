import GridOriginalIndex
import LogReceipt_063
import ExpReceipt_063
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 63, nodes 504 through 511.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_504_value :
    gridNode 504 = (((2160163223547810991102992234523212879557/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 504
       (certifiedNodeIntegers.getD 617 0) =
       2160163223547810991102992234523212879557 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_504 :
    (99416861904851685980107359922974107922:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 504))^3 ∧
    (Real.log (gridNode 504))^3 ≤
        (99416861904851685980107440201788061237:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((9998277935893584569874959622404/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 504) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 504) ≤
        (((9998299533829208021435154579846/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_504_value]
  have hL := validLogNode_sound (2160163223547810991102992234523212879557/100000000000000000000000000000000000:ℚ) 14 99416861904851685980107359922974107922 99416861904851685980107440201788061237
    FearlessGridWitness.S log_receipt_node_504
  have hE := exp_actual_node_504
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_505_value :
    gridNode 505 = (((2203366488018767210925052079213677137148/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 505
       (certifiedNodeIntegers.getD 617 0) =
       2203366488018767210925052079213677137148 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_505 :
    (100009803857490609067243984301839524065:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 505))^3 ∧
    (Real.log (gridNode 505))^3 ≤
        (100009803857490609067244064899536238120:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((8316176715996845736097932685326/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 505) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 505) ≤
        (((8316195039602117006996828623017/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_505_value]
  have hL := validLogNode_sound (2203366488018767210925052079213677137148/100000000000000000000000000000000000:ℚ) 14 100009803857490609067243984301839524065 100009803857490609067244064899536238120
    FearlessGridWitness.S log_receipt_node_505
  have hE := exp_actual_node_505
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_506_value :
    gridNode 506 = (((2247433817779142555143553120797950679890/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 506
       (certifiedNodeIntegers.getD 617 0) =
       2247433817779142555143553120797950679890 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_506 :
    (100605098751304495172337293179191897415:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 506))^3 ∧
    (Real.log (gridNode 506))^3 ≤
        (100605098751304495172337374096403448460:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((6891633660807715708785314658932/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 506) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 506) ≤
        (((6891649149315669444879958645820/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_506_value]
  have hL := validLogNode_sound (2247433817779142555143553120797950679890/100000000000000000000000000000000000:ℚ) 14 100605098751304495172337293179191897415 100605098751304495172337374096403448460
    FearlessGridWitness.S log_receipt_node_506
  have hE := exp_actual_node_506
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_507_value :
    gridNode 507 = (((2292382494134725406246424183213909693487/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 507
       (certifiedNodeIntegers.getD 617 0) =
       2292382494134725406246424183213909693487 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_507 :
    (101202751245582799667700072068890862943:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 507))^3 ∧
    (Real.log (gridNode 507))^3 ≤
        (101202751245582799667700153306249328098:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((5689690294959889451582085060376/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 507) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 507) ≤
        (((5689703337921268388331558217890/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_507_value]
  have hL := validLogNode_sound (2292382494134725406246424183213909693487/100000000000000000000000000000000000:ℚ) 14 101202751245582799667700072068890862943 101202751245582799667700153306249328098
    FearlessGridWitness.S log_receipt_node_507
  have hE := exp_actual_node_507
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_508_value :
    gridNode 508 = (((2338230144017419914371352666878187887356/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 508
       (certifiedNodeIntegers.getD 617 0) =
       2338230144017419914371352666878187887356 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_508 :
    (101802765999614977925645106484796056533:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 508))^3 ∧
    (Real.log (gridNode 508))^3 ≤
        (101802765999614977925645188042933512929:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((4679402467943384133607576810968/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 508) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 508) ≤
        (((4679413409476082574140384741358/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_508_value]
  have hL := validLogNode_sound (2338230144017419914371352666878187887356/100000000000000000000000000000000000:ℚ) 14 101802765999614977925645106484796056533 101802765999614977925645188042933512929
    FearlessGridWitness.S log_receipt_node_508
  have hE := exp_actual_node_508
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_509_value :
    gridNode 509 = (((2384994746897768312658779720215751645103/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 509
       (certifiedNodeIntegers.getD 617 0) =
       2384994746897768312658779720215751645103 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_509 :
    (102405147672690485318485181940767114060:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 509))^3 ∧
    (Real.log (gridNode 509))^3 ≤
        (102405147672690485318485263820315637913:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3833488879614264122445272559369/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 509) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 509) ≤
        (((3833498022476007127757025612731/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_509_value]
  have hL := validLogNode_sound (2384994746897768312658779720215751645103/100000000000000000000000000000000000:ℚ) 14 102405147672690485318485181940767114060 102405147672690485318485263820315637913
    FearlessGridWitness.S log_receipt_node_509
  have hE := exp_actual_node_509
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_510_value :
    gridNode 510 = (((2432694641835723678911955314620066678005/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 510
       (certifiedNodeIntegers.getD 617 0) =
       2432694641835723678911955314620066678005 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_510 :
    (103009900924098777218533083950663670472:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 510))^3 ∧
    (Real.log (gridNode 510))^3 ≤
        (103009900924098777218533166152255338932:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((3127995300650971498498600207544/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 510) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 510) ≤
        (((3128002910117634830077336123699/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_510_value]
  have hL := validLogNode_sound (2432694641835723678911955314620066678005/100000000000000000000000000000000000:ℚ) 14 103009900924098777218533083950663670472 103009900924098777218533166152255338932
    FearlessGridWitness.S log_receipt_node_510
  have hE := exp_actual_node_510
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_511_value :
    gridNode 511 = (((2481348534672438152490194420912468011565/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 511
       (certifiedNodeIntegers.getD 617 0) =
       2481348534672438152490194420912468011565 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_511 :
    (103617030413129308998101598028345361662:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 511))^3 ∧
    (Real.log (gridNode 511))^3 ≤
        (103617030413129308998101680552612251864:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((2541975812152536295619626837358/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 511) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 511) ≤
        (((2541982119688318547195470032682/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_511_value]
  have hL := validLogNode_sound (2481348534672438152490194420912468011565/100000000000000000000000000000000000:ℚ) 14 103617030413129308998101598028345361662 103617030413129308998101680552612251864
    FearlessGridWitness.S log_receipt_node_511
  have hE := exp_actual_node_511
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_504
#print axioms real_node_pair_505
#print axioms real_node_pair_506
#print axioms real_node_pair_507
#print axioms real_node_pair_508
#print axioms real_node_pair_509
#print axioms real_node_pair_510
#print axioms real_node_pair_511
end GPT6WitnessBridge
