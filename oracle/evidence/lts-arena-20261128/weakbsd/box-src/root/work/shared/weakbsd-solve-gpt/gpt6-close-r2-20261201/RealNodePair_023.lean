import GridOriginalIndex
import LogReceipt_023
import ExpReceipt_023
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 23, nodes 184 through 191.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_184_value :
    gridNode 184 = (((3823240377874149926256679828645269276/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 184
       (certifiedNodeIntegers.getD 617 0) =
       3823240377874149926256679828645269276 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_184 :
    (4837510383233273997768284639741544410:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 184))^3 ∧
    (Real.log (gridNode 184))^3 ≤
        (4837510383233273997768288461097461859:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98383060354726913022289042652410557/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 184) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 184) ≤
        (((98383060730869002588351276147068554/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_184_value]
  have hL := validLogNode_sound (3823240377874149926256679828645269276/100000000000000000000000000000000000:ℚ) 5 4837510383233273997768284639741544410 4837510383233273997768288461097461859
    FearlessGridWitness.S log_receipt_node_184
  have hE := exp_actual_node_184
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_185_value :
    gridNode 185 = (((3899705185431632924781813425218174661/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 185
       (certifiedNodeIntegers.getD 617 0) =
       3899705185431632924781813425218174661 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_185 :
    (4916812266311953323429861408268510997:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 185))^3 ∧
    (Real.log (gridNode 185))^3 ≤
        (4916812266311953323429865271273776632:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98350989660170653929533022708505973/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 185) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 185) ≤
        (((98350990043710519047479635068591330/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_185_value]
  have hL := validLogNode_sound (3899705185431632924781813425218174661/100000000000000000000000000000000000:ℚ) 5 4916812266311953323429861408268510997 4916812266311953323429865271273776632
    FearlessGridWitness.S log_receipt_node_185
  have hE := exp_actual_node_185
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_186_value :
    gridNode 186 = (((3977699289140265583277449693722538154/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 186
       (certifiedNodeIntegers.getD 617 0) =
       3977699289140265583277449693722538154 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_186 :
    (4996976117939876526956758240603413028:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 186))^3 ∧
    (Real.log (gridNode 186))^3 ≤
        (4996976117939876526956762145483768655:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98318288321755549584355586138939842/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 186) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 186) ≤
        (((98318288712836135929090795645089826/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_186_value]
  have hL := validLogNode_sound (3977699289140265583277449693722538154/100000000000000000000000000000000000:ℚ) 5 4996976117939876526956758240603413028 4996976117939876526956762145483768655
    FearlessGridWitness.S log_receipt_node_186
  have hE := exp_actual_node_186
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_187_value :
    gridNode 187 = (((4057253274923070894942998687596988917/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 187
       (certifiedNodeIntegers.getD 617 0) =
       4057253274923070894942998687596988917 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_187 :
    (5078006597406498980661760650605886117:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 187))^3 ∧
    (Real.log (gridNode 187))^3 ≤
        (5078006597406498980661764597587073419:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98284944157987576427221168181131322/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 187) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 187) ≤
        (((98284944556754488796796587279327803/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_187_value]
  have hL := validLogNode_sound (4057253274923070894942998687596988917/100000000000000000000000000000000000:ℚ) 5 5078006597406498980661760650605886117 5078006597406498980661764597587073419
    FearlessGridWitness.S log_receipt_node_187
  have hE := exp_actual_node_187
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_188_value :
    gridNode 188 = (((4138398340421532312841858661348928695/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 188
       (certifiedNodeIntegers.getD 617 0) =
       4138398340421532312841858661348928695 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_188 :
    (5159908364001276056857654152135565873:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 188))^3 ∧
    (Real.log (gridNode 188))^3 ≤
        (5159908364001276056857658141443326534:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98250944760943967753955273778542030/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 188) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 188) ≤
        (((98250945167545515338833019037245129/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_188_value]
  have hL := validLogNode_sound (4138398340421532312841858661348928695/100000000000000000000000000000000000:ℚ) 5 5159908364001276056857654152135565873 5159908364001276056857658141443326534
    FearlessGridWitness.S log_receipt_node_188
  have hE := exp_actual_node_188
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_189_value :
    gridNode 189 = (((4221166307229962959098695834575907268/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 189
       (certifiedNodeIntegers.getD 617 0) =
       4221166307229962959098695834575907268 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_189 :
    (5242686077013663127857224259052087793:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 189))^3 ∧
    (Real.log (gridNode 189))^3 ≤
        (5242686077013663127857228290912163619:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98216277492425795368248885623793234/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 189) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 189) ≤
        (((98216277907013037615846055109609457/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_189_value]
  have hL := validLogNode_sound (4221166307229962959098695834575907268/100000000000000000000000000000000000:ℚ) 5 5242686077013663127857224259052087793 5242686077013663127857228290912163619
    FearlessGridWitness.S log_receipt_node_189
  have hE := exp_actual_node_189
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_190_value :
    gridNode 190 = (((4305589633374562218280669751267425413/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 190
       (certifiedNodeIntegers.getD 617 0) =
       4305589633374562218280669751267425413 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_190 :
    (5326344395733115565973256485215087485:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 190))^3 ∧
    (Real.log (gridNode 190))^3 ≤
        (5326344395733115565973260559853220160:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98180929480060287725193311141597635/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 190) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 190) ≤
        (((98180929902787080799663881277607541/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_190_value]
  have hL := validLogNode_sound (4305589633374562218280669751267425413/100000000000000000000000000000000000:ℚ) 5 5326344395733115565973256485215087485 5326344395733115565973260559853220160
    FearlessGridWitness.S log_receipt_node_190
  have hE := exp_actual_node_190
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_191_value :
    gridNode 191 = (((4391701426042053462646283146292773921/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 191
       (certifiedNodeIntegers.getD 617 0) =
       4391701426042053462646283146292773921 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_191 :
    (5410887979449088743518536344484200523:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 191))^3 ∧
    (Real.log (gridNode 191))^3 ≤
        (5410887979449088743518540462126131772:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((98144887613352907055927817873996307/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 191) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 191) ≤
        (((98144888044375950892689106242614023/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_191_value]
  have hL := validLogNode_sound (4391701426042053462646283146292773921/100000000000000000000000000000000000:ℚ) 5 5410887979449088743518536344484200523 5410887979449088743518540462126131772
    FearlessGridWitness.S log_receipt_node_191
  have hE := exp_actual_node_191
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_184
#print axioms real_node_pair_185
#print axioms real_node_pair_186
#print axioms real_node_pair_187
#print axioms real_node_pair_188
#print axioms real_node_pair_189
#print axioms real_node_pair_190
#print axioms real_node_pair_191
end GPT6WitnessBridge
