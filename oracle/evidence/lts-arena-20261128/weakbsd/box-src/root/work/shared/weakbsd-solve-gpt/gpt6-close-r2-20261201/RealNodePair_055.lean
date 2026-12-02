import GridOriginalIndex
import LogReceipt_055
import ExpReceipt_055
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 55, nodes 440 through 447.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_440_value :
    gridNode 440 = (((608240837185060196335987198951951107479/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 440
       (certifiedNodeIntegers.getD 617 0) =
       608240837185060196335987198951951107479 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_440 :
    (66149485494405848720202051009805757159:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 440))^3 ∧
    (Real.log (gridNode 440))^3 ≤
        (66149485494405848720202103454123262787:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((7476393112184237569832024302228263/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 440) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 440) ≤
        (((7476397659633226221340119400202765/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_440_value]
  have hL := validLogNode_sound (608240837185060196335987198951951107479/100000000000000000000000000000000000:ℚ) 12 66149485494405848720202051009805757159 66149485494405848720202103454123262787
    FearlessGridWitness.S log_receipt_node_440
  have hE := exp_actual_node_440
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_441_value :
    gridNode 441 = (((620405653928761400262706942930990129628/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 441
       (certifiedNodeIntegers.getD 617 0) =
       620405653928761400262706942930990129628 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_441 :
    (66601530533914313068704736353130449838:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 441))^3 ∧
    (Real.log (gridNode 441))^3 ≤
        (66601530533914313068704789036102106933:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((7098489941592563942333063072569454/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 441) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 441) ≤
        (((7098494345537224178745155897968313/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_441_value]
  have hL := validLogNode_sound (620405653928761400262706942930990129628/100000000000000000000000000000000000:ℚ) 12 66601530533914313068704736353130449838 66601530533914313068704789036102106933
    FearlessGridWitness.S log_receipt_node_441
  have hE := exp_actual_node_441
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_442_value :
    gridNode 442 = (((632813767007336628267961081789609932220/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 442
       (certifiedNodeIntegers.getD 617 0) =
       632813767007336628267961081789609932220 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_442 :
    (67055630320072596607145833308015279588:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 442))^3 ∧
    (Real.log (gridNode 442))^3 ≤
        (67055630320072596607145886230182869657:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((6732700424549909524566702908418467/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 442) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 442) ≤
        (((6732704685096775382103217059690342/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_442_value]
  have hL := validLogNode_sound (632813767007336628267961081789609932220/100000000000000000000000000000000000:ℚ) 12 67055630320072596607145833308015279588 67055630320072596607145886230182869657
    FearlessGridWitness.S log_receipt_node_442
  have hE := exp_actual_node_442
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_443_value :
    gridNode 443 = (((645470042347483360833320303425402130864/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 443
       (certifiedNodeIntegers.getD 617 0) =
       645470042347483360833320303425402130864 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_443 :
    (67511789512170154707838127388319873408:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 443))^3 ∧
    (Real.log (gridNode 443))^3 ≤
        (67511789512170154707838180550225186767:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((6379006967701967057448597177646950/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 443) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 443) ≤
        (((6379011085161193483076364347136908/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_443_value]
  have hL := validLogNode_sound (645470042347483360833320303425402130864/100000000000000000000000000000000000:ℚ) 12 67511789512170154707838127388319873408 67511789512170154707838180550225186767
    FearlessGridWitness.S log_receipt_node_443
  have hE := exp_actual_node_443
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_444_value :
    gridNode 444 = (((658379443194433028049986709493910173481/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 444
       (certifiedNodeIntegers.getD 617 0) =
       658379443194433028049986709493910173481 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_444 :
    (67970012769496442743094404107903802270:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 444))^3 ∧
    (Real.log (gridNode 444))^3 ≤
        (67970012769496442743094457510088693603:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((6037374805278242420567990028467410/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 444) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 444) ≤
        (((6037378780163013566823373796251450/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_444_value]
  have hL := validLogNode_sound (658379443194433028049986709493910173481/100000000000000000000000000000000000:ℚ) 12 67970012769496442743094404107903802270 67970012769496442743094457510088693603
    FearlessGridWitness.S log_receipt_node_444
  have hE := exp_actual_node_444
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_445_value :
    gridNode 445 = (((671547032058321688610986443683788376950/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 445
       (certifiedNodeIntegers.getD 617 0) =
       671547032058321688610986443683788376950 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_445 :
    (68430304751340916085227448980626276514:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 445))^3 ∧
    (Real.log (gridNode 445))^3 ≤
        (68430304751340916085227502623633026909:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((5707752077805539518779278578649490/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 445) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 445) ≤
        (((5707755910830794122030871613980083/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_445_value]
  have hL := validLogNode_sound (671547032058321688610986443683788376950/100000000000000000000000000000000000:ℚ) 12 68430304751340916085227448980626276514 68430304751340916085227502623633026909
    FearlessGridWitness.S log_receipt_node_445
  have hE := exp_actual_node_445
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_446_value :
    gridNode 446 = (((684977972699488122383206172557464144489/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 446
       (certifiedNodeIntegers.getD 617 0) =
       684977972699488122383206172557464144489 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_446 :
    (68892670116993030106550047520344329085:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 446))^3 ∧
    (Real.log (gridNode 446))^3 ≤
        (68892670116993030106550101404717829763:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((5390069968902319144014027262373311/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 446) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 446) ≤
        (((5390073660982783647869033551614702/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_446_value]
  have hL := validLogNode_sound (684977972699488122383206172557464144489/100000000000000000000000000000000000:ℚ) 12 68892670116993030106550047520344329085 68892670116993030106550101404717829763
    FearlessGridWitness.S log_receipt_node_446
  have hE := exp_actual_node_446
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_447_value :
    gridNode 447 = (((698677532153477884830870296008613427378/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 447
       (certifiedNodeIntegers.getD 617 0) =
       698677532153477884830870296008613427378 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_447 :
    (69357113525742240179374985240902858711:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 447))^3 ∧
    (Real.log (gridNode 447))^3 ≤
        (69357113525742240179375039367202781328:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((5084242900789991129341345077157556/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 447) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 447) ≤
        (((5084246453037514859754280584696999/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_447_value]
  have hL := validLogNode_sound (698677532153477884830870296008613427378/100000000000000000000000000000000000:ℚ) 12 69357113525742240179374985240902858711 69357113525742240179375039367202781328
    FearlessGridWitness.S log_receipt_node_447
  have hE := exp_actual_node_447
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_440
#print axioms real_node_pair_441
#print axioms real_node_pair_442
#print axioms real_node_pair_443
#print axioms real_node_pair_444
#print axioms real_node_pair_445
#print axioms real_node_pair_446
#print axioms real_node_pair_447
end GPT6WitnessBridge
