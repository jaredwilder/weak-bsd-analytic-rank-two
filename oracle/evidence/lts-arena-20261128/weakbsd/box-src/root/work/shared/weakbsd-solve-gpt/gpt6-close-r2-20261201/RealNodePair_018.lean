import GridOriginalIndex
import LogReceipt_018
import ExpReceipt_018
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 18, nodes 144 through 151.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_144_value :
    gridNode 144 = (((1731508922088383636048076194750641864/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 144
       (certifiedNodeIntegers.getD 617 0) =
       1731508922088383636048076194750641864 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_144 :
    (2318760627518406670089967578378404586:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 144))^3 ∧
    (Real.log (gridNode 144))^3 ≤
        (2318760627518406670089969450770566766:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99264437136388920294054016774865478/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 144) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 144) ≤
        (((99264437308266178990596418435982376/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_144_value]
  have hL := validLogNode_sound (1731508922088383636048076194750641864/100000000000000000000000000000000000:ℚ) 4 2318760627518406670089967578378404586 2318760627518406670089969450770566766
    FearlessGridWitness.S log_receipt_node_144
  have hE := exp_actual_node_144
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_145_value :
    gridNode 145 = (((1766139100530151308769037718645654701/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 145
       (certifiedNodeIntegers.getD 617 0) =
       1766139100530151308769037718645654701 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_145 :
    (2367404385980736177622863165981374746:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 145))^3 ∧
    (Real.log (gridNode 145))^3 ≤
        (2367404385980736177622865064469280339:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99249781199586102504280509170774388/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 145) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 145) ≤
        (((99249781374875021954724137238183523/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_145_value]
  have hL := validLogNode_sound (1766139100530151308769037718645654701/100000000000000000000000000000000000:ℚ) 4 2367404385980736177622863165981374746 2367404385980736177622865064469280339
    FearlessGridWitness.S log_receipt_node_145
  have hE := exp_actual_node_145
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_146_value :
    gridNode 146 = (((1801461882540754334944418473018567795/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 146
       (certifiedNodeIntegers.getD 617 0) =
       1801461882540754334944418473018567795 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_146 :
    (2416723741414094670509658263051786577:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 146))^3 ∧
    (Real.log (gridNode 146))^3 ≤
        (2416723741414094670509660187816028935:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99234834373275801430239057690990846/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 146) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 146) ≤
        (((99234834552043573134962103533465222/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_146_value]
  have hL := validLogNode_sound (1801461882540754334944418473018567795/100000000000000000000000000000000000:ℚ) 4 2416723741414094670509658263051786577 2416723741414094670509660187816028935
    FearlessGridWitness.S log_receipt_node_146
  have hE := exp_actual_node_146
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_147_value :
    gridNode 147 = (((1837491120191569421643306842478939150/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 147
       (certifiedNodeIntegers.getD 617 0) =
       1837491120191569421643306842478939150 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_147 :
    (2466723353107937521063138383449275648:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 147))^3 ∧
    (Real.log (gridNode 147))^3 ≤
        (2466723353107937521063140334670448153:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99219590929379375750282906718598065/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 147) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 147) ≤
        (((99219591111694493199558701064479611/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_147_value]
  have hL := validLogNode_sound (1837491120191569421643306842478939150/100000000000000000000000000000000000:ℚ) 4 2466723353107937521063138383449275648 2466723353107937521063140334670448153
    FearlessGridWitness.S log_receipt_node_147
  have hE := exp_actual_node_147
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_148_value :
    gridNode 148 = (((1874240942595400810076172979328517933/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 148
       (certifiedNodeIntegers.getD 617 0) =
       1874240942595400810076172979328517933 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_148 :
    (2517407880351720101596089041033477558:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 148))^3 ∧
    (Real.log (gridNode 148))^3 ≤
        (2517407880351720101596091018892173591:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99204045028859631104224766122244636/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 148) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 148) ≤
        (((99204045214791914142632175737797054/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_148_value]
  have hL := validLogNode_sound (1874240942595400810076172979328517933/100000000000000000000000000000000000:ℚ) 4 2517407880351720101596089041033477558 2517407880351720101596091018892173591
    FearlessGridWitness.S log_receipt_node_148
  have hE := exp_actual_node_148
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_149_value :
    gridNode 149 = (((1911725761447308826277696438915088291/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 149
       (certifiedNodeIntegers.getD 617 0) =
       1911725761447308826277696438915088291 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_149 :
    (2568781982434897784421295749664027831:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 149))^3 ∧
    (Real.log (gridNode 149))^3 ≤
        (2568781982434897784421297754340840768:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99188190719645910401817548568452314/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 149) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 149) ≤
        (((99188190909266530013164829101874122/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_149_value]
  have hL := validLogNode_sound (1911725761447308826277696438915088291/100000000000000000000000000000000000:ℚ) 4 2568781982434897784421295749664027831 2568781982434897784421297754340840768
    FearlessGridWitness.S log_receipt_node_149
  have hE := exp_actual_node_149
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_150_value :
    gridNode 150 = (((1949960276676255002803250367693390056/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 150
       (certifiedNodeIntegers.getD 617 0) =
       1949960276676255002803250367693390056 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_150 :
    (2620850318646925941851544023200562062:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 150))^3 ∧
    (Real.log (gridNode 150))^3 ≤
        (2620850318646925941851546054876085286:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99172021934523434869224104981910863/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 150) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 150) ≤
        (((99172022127904938387754176930562549/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_150_value]
  have hL := validLogNode_sound (1949960276676255002803250367693390056/100000000000000000000000000000000000:ℚ) 4 2620850318646925941851544023200562062 2620850318646925941851546054876085286
    FearlessGridWitness.S log_receipt_node_150
  have hE := exp_actual_node_150
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_151_value :
    gridNode 151 = (((1988959482209780102859315375047257857/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 151
       (certifiedNodeIntegers.getD 617 0) =
       1988959482209780102859315375047257857 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_151 :
    (2673617548277259946199619375502715851:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 151))^3 ∧
    (Real.log (gridNode 151))^3 ≤
        (2673617548277259946199621434357542715:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99155532488986408287068964143003838/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 151) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 151) ≤
        (((99155532686202745040726050730719510/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_151_value]
  have hL := validLogNode_sound (1988959482209780102859315375047257857/100000000000000000000000000000000000:ℚ) 4 2673617548277259946199619375502715851 2673617548277259946199621434357542715
    FearlessGridWitness.S log_receipt_node_151
  have hE := exp_actual_node_151
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_144
#print axioms real_node_pair_145
#print axioms real_node_pair_146
#print axioms real_node_pair_147
#print axioms real_node_pair_148
#print axioms real_node_pair_149
#print axioms real_node_pair_150
#print axioms real_node_pair_151
end GPT6WitnessBridge
