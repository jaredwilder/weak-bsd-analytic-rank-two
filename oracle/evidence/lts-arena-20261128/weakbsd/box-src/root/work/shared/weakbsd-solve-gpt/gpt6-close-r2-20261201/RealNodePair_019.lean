import GridOriginalIndex
import LogReceipt_019
import ExpReceipt_019
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 19, nodes 152 through 159.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_152_value :
    gridNode 152 = (((2028738671853975704916501682548203014/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 152
       (certifiedNodeIntegers.getD 617 0) =
       2028738671853975704916501682548203014 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_152 :
    (2727088330615355169778307320430124720:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 152))^3 ∧
    (Real.log (gridNode 152))^3 ≤
        (2727088330615355169778309406644848657:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99138716079054396018938186726335165/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 152) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 152) ≤
        (((99138716280180943410483990236498351/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_152_value]
  have hL := validLogNode_sound (2028738671853975704916501682548203014/100000000000000000000000000000000000:ℚ) 4 2727088330615355169778307320430124720 2727088330615355169778309406644848657
    FearlessGridWitness.S log_receipt_node_152
  have hE := exp_actual_node_152
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_153_value :
    gridNode 153 = (((2069313445291055219014831716199167074/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 153
       (certifiedNodeIntegers.getD 617 0) =
       2069313445291055219014831716199167074 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_153 :
    (2781267324950666984900393371842424264:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 153))^3 ∧
    (Real.log (gridNode 153))^3 ≤
        (2781267324950666984900395485597638629:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99121566279051489899096781730131087/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 153) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 153) ≤
        (((99121566484165079930868655567195330/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_153_value]
  have hL := validLogNode_sound (2069313445291055219014831716199167074/100000000000000000000000000000000000:ℚ) 4 2781267324950666984900393371842424264 2781267324950666984900395485597638629
    FearlessGridWitness.S log_receipt_node_153
  have hE := exp_actual_node_153
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_154_value :
    gridNode 154 = (((2110699714196876323395128350523150415/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 154
       (certifiedNodeIntegers.getD 617 0) =
       2110699714196876323395128350523150415 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_154 :
    (2836159190572650763878663043599250088:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 154))^3 ∧
    (Real.log (gridNode 154))^3 ≤
        (2836159190572650763878665185075548231:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99104076539347769861960007042292231/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 154) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 154) ≤
        (((99104076748526716110063671812284690/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_154_value]
  have hL := validLogNode_sound (2110699714196876323395128350523150415/100000000000000000000000000000000000:ℚ) 4 2836159190572650763878663043599250088 2836159190572650763878665185075548231
    FearlessGridWitness.S log_receipt_node_154
  have hE := exp_actual_node_154
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_155_value :
    gridNode 155 = (((2152913708480813849863030917533613423/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 155
       (certifiedNodeIntegers.getD 617 0) =
       2152913708480813849863030917533613423 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_155 :
    (2891768586770761879025901849560237706:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 155))^3 ∧
    (Real.log (gridNode 155))^3 ≤
        (2891768586770761879025904018938213063:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99086240184062573373554206367447391/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 155) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 155) ≤
        (((99086240397386698417279216820238456/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_155_value]
  have hL := validLogNode_sound (2152913708480813849863030917533613423/100000000000000000000000000000000000:ℚ) 4 2891768586770761879025901849560237706 2891768586770761879025904018938213063
    FearlessGridWitness.S log_receipt_node_155
  have hE := exp_actual_node_155
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_156_value :
    gridNode 156 = (((2195971982650430126860291535884285691/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 156
       (certifiedNodeIntegers.getD 617 0) =
       2195971982650430126860291535884285691 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_156 :
    (2948100172834455702654895303585022721:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 156))^3 ∧
    (Real.log (gridNode 156))^3 ≤
        (2948100172834455702654897501045268641:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99068050408729084287770302814489083/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 156) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 156) ≤
        (((99068050626279747600007445367020884/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_156_value]
  have hL := validLogNode_sound (2195971982650430126860291535884285691/100000000000000000000000000000000000:ℚ) 4 2948100172834455702654895303585022721 2948100172834455702654897501045268641
    FearlessGridWitness.S log_receipt_node_156
  have hE := exp_actual_node_156
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_157_value :
    gridNode 157 = (((2239891422303438729397497366601971404/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 157
       (certifiedNodeIntegers.getD 617 0) =
       2239891422303438729397497366601971404 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_157 :
    (3005158608053187607078428919533240702:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 157))^3 ∧
    (Real.log (gridNode 157))^3 ≤
        (3005158608053187607078431145256350565:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99049500277919753719483242425895906/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 157) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 157) ≤
        (((99049500499779880023909066135770386/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_157_value]
  have hL := validLogNode_sound (2239891422303438729397497366601971404/100000000000000000000000000000000000:ℚ) 4 3005158608053187607078428919533240702 3005158608053187607078431145256350565
    FearlessGridWitness.S log_receipt_node_157
  have hE := exp_actual_node_157
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_158_value :
    gridNode 158 = (((2284689250749507503985447313934010832/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 158
       (certifiedNodeIntegers.getD 617 0) =
       2284689250749507503985447313934010832 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_158 :
    (3062948551716412964609288211264527250:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 158))^3 ∧
    (Real.log (gridNode 158))^3 ≤
        (3062948551716412964609290465431094442:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99030582722832066925350143262051512/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 158) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 158) ≤
        (((99030582949086175026124625255955167/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_158_value]
  have hL := validLogNode_sound (2284689250749507503985447313934010832/100000000000000000000000000000000000:ℚ) 4 3062948551716412964609288211264527250 3062948551716412964609290465431094442
    FearlessGridWitness.S log_receipt_node_158
  have hE := exp_actual_node_158
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_159_value :
    gridNode 159 = (((2330383035764497654065156260212691048/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 159
       (certifiedNodeIntegers.getD 617 0) =
       2330383035764497654065156260212691048 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_159 :
    (3121474663113587147560258692638517885:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 159))^3 ∧
    (Real.log (gridNode 159))^3 ≤
        (3121474663113587147560260975429135780:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((99011290538834172035041415514421497/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 159) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 159) ≤
        (((99011290769568404124740048057626386/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_159_value]
  have hL := validLogNode_sound (2330383035764497654065156260212691048/100000000000000000000000000000000000:ℚ) 4 3121474663113587147560258692638517885 3121474663113587147560260975429135780
    FearlessGridWitness.S log_receipt_node_159
  have hE := exp_actual_node_159
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_152
#print axioms real_node_pair_153
#print axioms real_node_pair_154
#print axioms real_node_pair_155
#print axioms real_node_pair_156
#print axioms real_node_pair_157
#print axioms real_node_pair_158
#print axioms real_node_pair_159
end GPT6WitnessBridge
