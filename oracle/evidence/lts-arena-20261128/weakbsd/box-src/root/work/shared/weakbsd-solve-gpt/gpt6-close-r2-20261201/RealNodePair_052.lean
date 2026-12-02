import GridOriginalIndex
import LogReceipt_052
import ExpReceipt_052
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 52, nodes 416 through 423.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_416_value :
    gridNode 416 = (((378156398319864245623798797485484299607/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 416
       (certifiedNodeIntegers.getD 617 0) =
       378156398319864245623798797485484299607 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_416 :
    (55904714388564493324418754076499711718:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 416))^3 ∧
    (Real.log (gridNode 416))^3 ≤
        (55904714388564493324418797063235901811:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((19941149727135995672369278453329709/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 416) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 416) ≤
        (((19941157268010780658195644549677558/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_416_value]
  have hL := validLogNode_sound (378156398319864245623798797485484299607/100000000000000000000000000000000000:ℚ) 11 55904714388564493324418754076499711718 55904714388564493324418797063235901811
    FearlessGridWitness.S log_receipt_node_416
  have hE := exp_actual_node_416
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_417_value :
    gridNode 417 = (((385719526286261530536274773435193985599/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 417
       (certifiedNodeIntegers.getD 617 0) =
       385719526286261530536274773435193985599 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_417 :
    (56308843295313908808235214871588997765:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 417))^3 ∧
    (Real.log (gridNode 417))^3 ≤
        (56308843295313908808235258112763488740:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((19308351585128971728221635842703334/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 417) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 417) ≤
        (((19308359032738634856898812430178578/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_417_value]
  have hL := validLogNode_sound (385719526286261530536274773435193985599/100000000000000000000000000000000000:ℚ) 11 56308843295313908808235214871588997765 56308843295313908808235258112763488740
    FearlessGridWitness.S log_receipt_node_417
  have hE := exp_actual_node_417
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_418_value :
    gridNode 418 = (((393433916811986761147000268903897865310/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 418
       (certifiedNodeIntegers.getD 617 0) =
       393433916811986761147000268903897865310 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_418 :
    (56714915125766214546483234799855756701:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 418))^3 ∧
    (Real.log (gridNode 418))^3 ≤
        (56714915125766214546483278442415514881:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((18683580270702620373072680402263814/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 418) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 418) ≤
        (((18683587621458232364955673936102914/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_418_value]
  have hL := validLogNode_sound (393433916811986761147000268903897865310/100000000000000000000000000000000000:ℚ) 11 56714915125766214546483234799855756701 56714915125766214546483278442415514881
    FearlessGridWitness.S log_receipt_node_418
  have hE := exp_actual_node_418
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_419_value :
    gridNode 419 = (((401302595148226496369940274281975822616/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 419
       (certifiedNodeIntegers.getD 617 0) =
       401302595148226496369940274281975822616 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_419 :
    (57122934539210865911475598963420643865:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 419))^3 ∧
    (Real.log (gridNode 419))^3 ≤
        (57122934539210865911475643568061466761:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((18067135607669471428885463583474270/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 419) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 419) ≤
        (((18067142858059332481610696751481674/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_419_value]
  have hL := validLogNode_sound (401302595148226496369940274281975822616/100000000000000000000000000000000000:ℚ) 11 57122934539210865911475598963420643865 57122934539210865911475643568061466761
    FearlessGridWitness.S log_receipt_node_419
  have hE := exp_actual_node_419
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_420_value :
    gridNode 420 = (((409328647051191026297339079767615339068/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 420
       (certifiedNodeIntegers.getD 617 0) =
       409328647051191026297339079767615339068 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_420 :
    (57532906194937318275525091395906324039:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 420))^3 ∧
    (Real.log (gridNode 420))^3 ≤
        (57532906194937318275525139011250103235:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((17459310569983883542774728842910841/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 420) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 420) ≤
        (((17459317716581320254266727714566269/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_420_value]
  have hL := validLogNode_sound (409328647051191026297339079767615339068/100000000000000000000000000000000000:ℚ) 11 57532906194937318275525091395906324039 57532906194937318275525139011250103235
    FearlessGridWitness.S log_receipt_node_420
  have hE := exp_actual_node_420
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_421_value :
    gridNode 421 = (((417515219992214846823285861362967645849/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 421
       (certifiedNodeIntegers.getD 617 0) =
       417515219992214846823285861362967645849 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_421 :
    (57944834752235027010944502249747587435:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 421))^3 ∧
    (Real.log (gridNode 421))^3 ≤
        (57944834752235027010944550262574441861:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((16860390622917767150163342978736390/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 421) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 421) ≤
        (((16860397662388936775425961001574411/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_421_value]
  have hL := validLogNode_sound (417515219992214846823285861362967645849/100000000000000000000000000000000000:ℚ) 12 57944834752235027010944502249747587435 57944834752235027010944550262574441861
    FearlessGridWitness.S log_receipt_node_421
  have hE := exp_actual_node_421
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_422_value :
    gridNode 422 = (((425865524392059143759751578590226998765/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 422
       (certifiedNodeIntegers.getD 617 0) =
       425865524392059143759751578590226998765 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_422 :
    (58358724870393447490046614606760408710:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 422))^3 ∧
    (Real.log (gridNode 422))^3 ≤
        (58358724870393447490046662847947591730:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((16270653064747256379117915482546599/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 422) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 422) ≤
        (((16270659993858931433756301247423106/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_422_value]
  have hL := validLogNode_sound (425865524392059143759751578590226998765/100000000000000000000000000000000000:ℚ) 12 58358724870393447490046614606760408710 58358724870393447490046662847947591730
    FearlessGridWitness.S log_receipt_node_422
  have hE := exp_actual_node_422
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_423_value :
    gridNode 423 = (((434382834879900326634946610162031538740/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 423
       (certifiedNodeIntegers.getD 617 0) =
       434382834879900326634946610162031538740 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_423 :
    (58774581208702035085144213812000292341:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 423))^3 ∧
    (Real.log (gridNode 423))^3 ≤
        (58774581208702035085144262282089584306:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((15690366371282921745124071682418578/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 423) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 423) ≤
        (((15690373186910226702902267273020120/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_423_value]
  have hL := validLogNode_sound (434382834879900326634946610162031538740/100000000000000000000000000000000000:ℚ) 12 58774581208702035085144213812000292341 58774581208702035085144262282089584306
    FearlessGridWitness.S log_receipt_node_423
  have hE := exp_actual_node_423
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_416
#print axioms real_node_pair_417
#print axioms real_node_pair_418
#print axioms real_node_pair_419
#print axioms real_node_pair_420
#print axioms real_node_pair_421
#print axioms real_node_pair_422
#print axioms real_node_pair_423
end GPT6WitnessBridge
