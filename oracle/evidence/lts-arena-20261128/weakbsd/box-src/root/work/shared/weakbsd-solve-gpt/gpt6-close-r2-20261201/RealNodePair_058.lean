import GridOriginalIndex
import LogReceipt_058
import ExpReceipt_058
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 58, nodes 464 through 471.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_464_value :
    gridNode 464 = (((978317219180446623489076780402155906347/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 464
       (certifiedNodeIntegers.getD 617 0) =
       978317219180446623489076780402155906347 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_464 :
    (77575106919816763068345979255572372360:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 464))^3 ∧
    (Real.log (gridNode 464))^3 ≤
        (77575106919816763068346042437249869498:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1543136932198962996826545951285012/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 464) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 464) ≤
        (((1543138441877133792315973729278753/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_464_value]
  have hL := validLogNode_sound (978317219180446623489076780402155906347/100000000000000000000000000000000000:ℚ) 13 77575106919816763068345979255572372360 77575106919816763068346042437249869498
    FearlessGridWitness.S log_receipt_node_464
  have hE := exp_actual_node_464
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_465_value :
    gridNode 465 = (((997883563564055555958858316010199024473/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 465
       (certifiedNodeIntegers.getD 617 0) =
       997883563564055555958858316010199024473 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_465 :
    (78077751842810570733699345080730243664:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 465))^3 ∧
    (Real.log (gridNode 465))^3 ≤
        (78077751842810570733699408535036021846:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1419621456478096157533138026465370/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 465) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 465) ≤
        (((1419622873095720869494758356540442/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_465_value]
  have hL := validLogNode_sound (997883563564055555958858316010199024473/100000000000000000000000000000000000:ℚ) 13 78077751842810570733699345080730243664 78077751842810570733699408535036021846
    FearlessGridWitness.S log_receipt_node_465
  have hE := exp_actual_node_465
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_466_value :
    gridNode 466 = (((1017841234835336667078035482330403004962/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 466
       (certifiedNodeIntegers.getD 617 0) =
       1017841234835336667078035482330403004962 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_466 :
    (78582563335401126524497974850034578061:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 466))^3 ∧
    (Real.log (gridNode 466))^3 ≤
        (78582563335401126524498038577555566031:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1303815098122633256013940218862579/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 466) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 466) ≤
        (((1303816425200078103068636920492231/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_466_value]
  have hL := validLogNode_sound (1017841234835336667078035482330403004962/100000000000000000000000000000000000:ℚ) 13 78582563335401126524497974850034578061 78582563335401126524498038577555566031
    FearlessGridWitness.S log_receipt_node_466
  have hE := exp_actual_node_466
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_467_value :
    gridNode 467 = (((1038198059532043400419596191977011065061/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 467
       (certifiedNodeIntegers.getD 617 0) =
       1038198059532043400419596191977011065061 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_467 :
    (79089546056877885813054654077345011393:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 467))^3 ∧
    (Real.log (gridNode 467))^3 ≤
        (79089546056877885813054718078668137105:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1195419472692778617421831905234242/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 467) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 467) ≤
        (((1195420713775599738659964688179016/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_467_value]
  have hL := validLogNode_sound (1038198059532043400419596191977011065061/100000000000000000000000000000000000:ℚ) 13 79089546056877885813054654077345011393 79089546056877885813054718078668137105
    FearlessGridWitness.S log_receipt_node_467
  have hE := exp_actual_node_467
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_468_value :
    gridNode 468 = (((1058962020722684268427988115816551286362/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 468
       (certifiedNodeIntegers.getD 617 0) =
       1058962020722684268427988115816551286362 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_468 :
    (79598704666530303971682168276521178701:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 468))^3 ∧
    (Real.log (gridNode 468))^3 ≤
        (79598704666530303971682232552233370910:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((1094134550781529408409091263617187/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 468) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 468) ≤
        (((1094135709429077728290141110258294/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_468_value]
  have hL := validLogNode_sound (1058962020722684268427988115816551286362/100000000000000000000000000000000000:ℚ) 13 79598704666530303971682168276521178701 79598704666530303971682232552233370910
    FearlessGridWitness.S log_receipt_node_468
  have hE := exp_actual_node_468
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_469_value :
    gridNode 469 = (((1080141261137137953796547878132882312089/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 469
       (certifiedNodeIntegers.getD 617 0) =
       1080141261137137953796547878132882312089 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_469 :
    (80110043823647836372693302961422715819:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 469))^3 ∧
    (Real.log (gridNode 469))^3 ≤
        (80110043823647836372693367512110903272:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((999659614130937288261799990482877/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 469) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 469) ≤
        (((999660693905116757734091850071212/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_469_value]
  have hL := validLogNode_sound (1080141261137137953796547878132882312089/100000000000000000000000000000000000:ℚ) 13 80110043823647836372693302961422715819 80110043823647836372693367512110903272
    FearlessGridWitness.S log_receipt_node_469
  have hE := exp_actual_node_469
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_470_value :
    gridNode 470 = (((1101744086359880712872478835695539958330/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 470
       (certifiedNodeIntegers.getD 617 0) =
       1101744086359880712872478835695539958330 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_470 :
    (80623568187519938388400843645909258592:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 470))^3 ∧
    (Real.log (gridNode 470))^3 ≤
        (80623568187519938388400908472160369239:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((911694196119650357904402838086234/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 470) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 470) ≤
        (((911695200573892827013716088282123/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_470_value]
  have hL := validLogNode_sound (1101744086359880712872478835695539958330/100000000000000000000000000000000000:ℚ) 13 80623568187519938388400843645909258592 80623568187519938388400908472160369239
    FearlessGridWitness.S log_receipt_node_470
  have hE := exp_actual_node_470
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_471_value :
    gridNode 471 = (((1123778968087078327129928412409450757496/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 471
       (certifiedNodeIntegers.getD 617 0) =
       1123778968087078327129928412409450757496 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_471 :
    (81139282417436065391117575843840442058:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 471))^3 ∧
    (Real.log (gridNode 471))^3 ≤
        (81139282417436065391117640946241404655:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((829939001336820995669831213062488/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 471) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 471) ≤
        (((829939934005339549717369999422274/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_471_value]
  have hL := validLogNode_sound (1123778968087078327129928412409450757496/100000000000000000000000000000000000:ℚ) 13 81139282417436065391117575843840442058 81139282417436065391117640946241404655
    FearlessGridWitness.S log_receipt_node_471
  have hE := exp_actual_node_471
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_464
#print axioms real_node_pair_465
#print axioms real_node_pair_466
#print axioms real_node_pair_467
#print axioms real_node_pair_468
#print axioms real_node_pair_469
#print axioms real_node_pair_470
#print axioms real_node_pair_471
end GPT6WitnessBridge
