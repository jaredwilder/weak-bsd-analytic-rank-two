import GridOriginalIndex
import LogReceipt_030
import ExpReceipt_030
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 30, nodes 240 through 247.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_240_value :
    gridNode 240 = (((11588873515294385160750769480572464773/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 240
       (certifiedNodeIntegers.getD 617 0) =
       11588873515294385160750769480572464773 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_240 :
    (10735002905177808657823924835562106470:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 240))^3 ∧
    (Real.log (gridNode 240))^3 ≤
        (10735002905177808657823932638250348868:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95178825966235430560751943760570788/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 240) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 240) ≤
        (((95178827069250812409024103709949151/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_240_value]
  have hL := validLogNode_sound (11588873515294385160750769480572464773/100000000000000000000000000000000000:ℚ) 6 10735002905177808657823924835562106470 10735002905177808657823932638250348868
    FearlessGridWitness.S log_receipt_node_240
  have hE := exp_actual_node_240
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_241_value :
    gridNode 241 = (((11820650985600272863965784870183914068/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 241
       (certifiedNodeIntegers.getD 617 0) =
       11820650985600272863965784870183914068 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_241 :
    (10869750332775418505633116506576396002:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 241))^3 ∧
    (Real.log (gridNode 241))^3 ≤
        (10869750332775418505633124378218742865:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((95084811601510425465348042156794123/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 241) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 241) ≤
        (((95084812725474804081353819447237235/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_241_value]
  have hL := validLogNode_sound (11820650985600272863965784870183914068/100000000000000000000000000000000000:ℚ) 6 10869750332775418505633116506576396002 10869750332775418505633124378218742865
    FearlessGridWitness.S log_receipt_node_241
  have hE := exp_actual_node_241
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_242_value :
    gridNode 242 = (((12057064005312278321245100567587592349/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 242
       (certifiedNodeIntegers.getD 617 0) =
       12057064005312278321245100567587592349 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_242 :
    (11005620649131773080823617004984113825:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 242))^3 ∧
    (Real.log (gridNode 242))^3 ≤
        (11005620649131773080823624958413249500:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94989012617508145446142085225622039/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 242) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 242) ≤
        (((94989013762796757281262422726695535/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_242_value]
  have hL := validLogNode_sound (12057064005312278321245100567587592349/100000000000000000000000000000000000:ℚ) 6 11005620649131773080823617004984113825 11005620649131773080823624958413249500
    FearlessGridWitness.S log_receipt_node_242
  have hE := exp_actual_node_242
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_243_value :
    gridNode 243 = (((12298205285418523887670002578939344195/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 243
       (certifiedNodeIntegers.getD 617 0) =
       12298205285418523887670002578939344195 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_243 :
    (11142618513536327755708211806825524486:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 243))^3 ∧
    (Real.log (gridNode 243))^3 ≤
        (11142618513536327755708219892866797949:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94891397086537585001928476619192177/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 243) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 243) ≤
        (((94891398253531473368298111526760112/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_243_value]
  have hL := validLogNode_sound (12298205285418523887670002578939344195/100000000000000000000000000000000000:ℚ) 6 11142618513536327755708211806825524486 11142618513536327755708219892866797949
    FearlessGridWitness.S log_receipt_node_243
  have hE := exp_actual_node_243
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_244_value :
    gridNode 244 = (((12544169391126894365423402630518131078/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 244
       (certifiedNodeIntegers.getD 617 0) =
       12544169391126894365423402630518131078 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_244 :
    (11280748585278537902599686283266491486:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 244))^3 ∧
    (Real.log (gridNode 244))^3 ≤
        (11280748585278537902599694696135972318:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94791932588417146170629826565097250/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 244) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 244) ≤
        (((94791933777503212930064660268432604/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_244_value]
  have hL := validLogNode_sound (12544169391126894365423402630518131078/100000000000000000000000000000000000:ℚ) 6 11280748585278537902599686283266491486 11280748585278537902599694696135972318
    FearlessGridWitness.S log_receipt_node_244
  have hE := exp_actual_node_244
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_245_value :
    gridNode 245 = (((12795052778949432252731870683128493699/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 245
       (certifiedNodeIntegers.getD 617 0) =
       12795052778949432252731870683128493699 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_245 :
    (11420015523647858893810825433626822143:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 245))^3 ∧
    (Real.log (gridNode 245))^3 ≤
        (11420015523647858893810834884754662410:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94690586206165479245729204140539903/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 245) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 245) ≤
        (((94690587417736535174335383163336095/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_245_value]
  have hL := validLogNode_sound (12795052778949432252731870683128493699/100000000000000000000000000000000000:ℚ) 6 11420015523647858893810825433626822143 11420015523647858893810834884754662410
    FearlessGridWitness.S log_receipt_node_245
  have hE := exp_actual_node_245
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_246_value :
    gridNode 246 = (((13050953834528420897786508096791063572/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 246
       (certifiedNodeIntegers.getD 617 0) =
       13050953834528420897786508096791063572 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_246 :
    (11560423987933746101654416401708049852:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 246))^3 ∧
    (Real.log (gridNode 246))^3 ≤
        (11560423987933746101654425964398402497:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94587324521808643039692080038479752/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 246) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 246) ≤
        (((94587325756263456760781100295592083/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_246_value]
  have hL := validLogNode_sound (13050953834528420897786508096791063572/100000000000000000000000000000000000:ℚ) 7 11560423987933746101654416401708049852 11560423987933746101654425964398402497
    FearlessGridWitness.S log_receipt_node_246
  have hE := exp_actual_node_246
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_247_value :
    gridNode 247 = (((13311972911218989315742238258726884843/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 247
       (certifiedNodeIntegers.getD 617 0) =
       13311972911218989315742238258726884843 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_247 :
    (11701978637425654898443243812747843070:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 247))^3 ∧
    (Real.log (gridNode 247))^3 ≤
        (11701978637425654898443253453341664948:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((94482113612312843599203407073056701/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 247) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 247) ≤
        (((94482114870056188972549563397259282/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_247_value]
  have hL := validLogNode_sound (13311972911218989315742238258726884843/100000000000000000000000000000000000:ℚ) 7 11701978637425654898443243812747843070 11701978637425654898443253453341664948
    FearlessGridWitness.S log_receipt_node_247
  have hE := exp_actual_node_247
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_240
#print axioms real_node_pair_241
#print axioms real_node_pair_242
#print axioms real_node_pair_243
#print axioms real_node_pair_244
#print axioms real_node_pair_245
#print axioms real_node_pair_246
#print axioms real_node_pair_247
end GPT6WitnessBridge
