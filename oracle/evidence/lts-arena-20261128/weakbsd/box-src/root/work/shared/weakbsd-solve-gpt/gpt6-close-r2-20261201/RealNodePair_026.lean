import GridOriginalIndex
import LogReceipt_026
import ExpReceipt_026
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 26, nodes 208 through 215.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_208_value :
    gridNode 208 = (((6149442237470519127599904594331995557/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 208
       (certifiedNodeIntegers.getD 617 0) =
       6149442237470519127599904594331995557 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_208 :
    (6988089298570561665552344682725151348:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 208))^3 ∧
    (Real.log (gridNode 208))^3 ≤
        (6988089298570561665552349630805006794:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97412074348099556772907650695444334/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 208) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 208) ≤
        (((97412074947129483050579513228365202/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_208_value]
  have hL := validLogNode_sound (6149442237470519127599904594331995557/100000000000000000000000000000000000:ℚ) 5 6988089298570561665552344682725151348 6988089298570561665552349630805006794
    FearlessGridWitness.S log_receipt_node_208
  have hE := exp_actual_node_208
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_209_value :
    gridNode 209 = (((6272431082219929510151902686218635468/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 209
       (certifiedNodeIntegers.getD 617 0) =
       6272431082219929510151902686218635468 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_209 :
    (7089364390720776818310404616602500572:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 209))^3 ∧
    (Real.log (gridNode 209))^3 ≤
        (7089364390720776818310409803945048548:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97361004815951008633786651294688737/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 209) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 209) ≤
        (((97361005426641203352778082814524454/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_209_value]
  have hL := validLogNode_sound (6272431082219929510151902686218635468/100000000000000000000000000000000000:ℚ) 5 7089364390720776818310404616602500572 7089364390720776818310409803945048548
    FearlessGridWitness.S log_receipt_node_209
  have hE := exp_actual_node_209
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_210_value :
    gridNode 210 = (((6397879703864328100354940739943008177/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 210
       (certifiedNodeIntegers.getD 617 0) =
       6397879703864328100354940739943008177 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_210 :
    (7191613274367164784440636424712138859:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 210))^3 ∧
    (Real.log (gridNode 210))^3 ≤
        (7191613274367164784440642376405068042:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97308941475492302720527246684424135/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 210) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 210) ≤
        (((97308942098063206382668046980487503/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_210_value]
  have hL := validLogNode_sound (6397879703864328100354940739943008177/100000000000000000000000000000000000:ℚ) 5 7191613274367164784440636424712138859 7191613274367164784440642376405068042
    FearlessGridWitness.S log_receipt_node_210
  have hE := exp_actual_node_210
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_211_value :
    gridNode 211 = (((6525837297941614662362039554741868340/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 211
       (certifiedNodeIntegers.getD 617 0) =
       6525837297941614662362039554741868340 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_211 :
    (7294840608799180936255826825845050617:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 211))^3 ∧
    (Real.log (gridNode 211))^3 ≤
        (7294840608799180936255832855993448547:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97255865549536099447506612577147697/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 211) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 211) ≤
        (((97255866184212056365160254029358122/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_211_value]
  have hL := validLogNode_sound (6525837297941614662362039554741868340/100000000000000000000000000000000000:ℚ) 6 7294840608799180936255826825845050617 7294840608799180936255832855993448547
    FearlessGridWitness.S log_receipt_node_211
  have hE := exp_actual_node_211
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_212_value :
    gridNode 212 = (((6656354043900446955609280345836705706/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 212
       (certifiedNodeIntegers.getD 617 0) =
       6656354043900446955609280345836705706 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_212 :
    (7399051053306280646068760672415858839:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 212))^3 ∧
    (Real.log (gridNode 212))^3 ≤
        (7399051053306280646068766759857506475:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97201757928819474004013262360845968/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 212) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 212) ≤
        (((97201758575828790621104639535266390/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_212_value]
  have hL := validLogNode_sound (6656354043900446955609280345836705706/100000000000000000000000000000000000:ℚ) 6 7399051053306280646068760672415858839 7399051053306280646068766759857506475
    FearlessGridWitness.S log_receipt_node_212
  have hE := exp_actual_node_212
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_213_value :
    gridNode 213 = (((6789481124778455894721465952753439820/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 213
       (certifiedNodeIntegers.getD 617 0) =
       6789481124778455894721465952753439820 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_213 :
    (7504249267177919286192223456959833860:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 213))^3 ∧
    (Real.log (gridNode 213))^3 ≤
        (7504249267177919286192229601965621376:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97146599167062279204785613539871385/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 213) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 213) ≤
        (((97146599826637282825059439700984177/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_213_value]
  have hL := validLogNode_sound (6789481124778455894721465952753439820/100000000000000000000000000000000000:ℚ) 6 7504249267177919286192223456959833860 7504249267177919286192229601965621376
    FearlessGridWitness.S log_receipt_node_213
  have hE := exp_actual_node_213
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_214_value :
    gridNode 214 = (((6925270747274025012615895271808508616/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 214
       (certifiedNodeIntegers.getD 617 0) =
       6925270747274025012615895271808508616 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_214 :
    (7610439909703552228939000693336611313:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 214))^3 ∧
    (Real.log (gridNode 214))^3 ≤
        (7610439909703552228939006896177428721:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97090369475991967059526254684203260/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 214) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 214) ≤
        (((97090370148369064961837053621774653/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_214_value]
  have hL := validLogNode_sound (6925270747274025012615895271808508616/100000000000000000000000000000000000:ℚ) 6 7610439909703552228939000693336611313 7610439909703552228939006896177428721
    FearlessGridWitness.S log_receipt_node_214
  have hE := exp_actual_node_214
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_215_value :
    gridNode 215 = (((7063776162219505512868213177244678788/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 215
       (certifiedNodeIntegers.getD 617 0) =
       7063776162219505512868213177244678788 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_215 :
    (7717627640172634846621877895405826817:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 215))^3 ∧
    (Real.log (gridNode 215))^3 ≤
        (7717627640172634846621884156352564134:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((97033048720336633708262779292116438/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 215) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 215) ≤
        (((97033049405756372627286389815821947/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_215_value]
  have hL := validLogNode_sound (7063776162219505512868213177244678788/100000000000000000000000000000000000:ℚ) 6 7717627640172634846621877895405826817 7717627640172634846621884156352564134
    FearlessGridWitness.S log_receipt_node_215
  have hE := exp_actual_node_215
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_208
#print axioms real_node_pair_209
#print axioms real_node_pair_210
#print axioms real_node_pair_211
#print axioms real_node_pair_212
#print axioms real_node_pair_213
#print axioms real_node_pair_214
#print axioms real_node_pair_215
end GPT6WitnessBridge
