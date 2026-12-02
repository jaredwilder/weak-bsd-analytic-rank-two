import GridOriginalIndex
import LogReceipt_046
import ExpReceipt_046
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 46, nodes 368 through 375.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_368_value :
    gridNode 368 = (((146171669870072727169963596672506304957/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 368
       (certifiedNodeIntegers.getD 617 0) =
       146171669870072727169963596672506304957 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_368 :
    (38700083065866191982146277117932358002:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 368))^3 ∧
    (Real.log (gridNode 368))^3 ≤
        (38700083065866191982146307688779697243:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((53620037668148087680091434376306801/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 368) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 368) ≤
        (((53620045505879104956599393318226589/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_368_value]
  have hL := validLogNode_sound (146171669870072727169963596672506304957/100000000000000000000000000000000000:ℚ) 10 38700083065866191982146277117932358002 38700083065866191982146307688779697243
    FearlessGridWitness.S log_receipt_node_368
  have hE := exp_actual_node_368
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_369_value :
    gridNode 369 = (((149095103267474181713362868605956431056/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 369
       (certifiedNodeIntegers.getD 617 0) =
       149095103267474181713362868605956431056 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_369 :
    (39016430959276393093083656885162106509:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 369))^3 ∧
    (Real.log (gridNode 369))^3 ≤
        (39016430959276393093083687622381097088:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((52955815089642940161264522514609829/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 369) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 369) ≤
        (((52955822985096248151544750413849643/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_369_value]
  have hL := validLogNode_sound (149095103267474181713362868605956431056/100000000000000000000000000000000000:ℚ) 10 39016430959276393093083656885162106509 39016430959276393093083687622381097088
    FearlessGridWitness.S log_receipt_node_369
  have hE := exp_actual_node_369
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_370_value :
    gridNode 370 = (((152077005332823665347630125978075559677/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 370
       (certifiedNodeIntegers.getD 617 0) =
       152077005332823665347630125978075559677 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_370 :
    (39334498130495626587438891266148090415:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 370))^3 ∧
    (Real.log (gridNode 370))^3 ≤
        (39334498130495626587438922170190215618:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((52286783957585636735561943789844091/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 370) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 370) ≤
        (((52286791909203764118632551830282576/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_370_value]
  have hL := validLogNode_sound (152077005332823665347630125978075559677/100000000000000000000000000000000000:ℚ) 10 39334498130495626587438891266148090415 39334498130495626587438922170190215618
    FearlessGridWitness.S log_receipt_node_370
  have hE := exp_actual_node_370
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_371_value :
    gridNode 371 = (((155118545439480138654582728497637070870/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 371
       (certifiedNodeIntegers.getD 617 0) =
       155118545439480138654582728497637070870 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_371 :
    (39654289238813347837524765774749945284:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 371))^3 ∧
    (Real.log (gridNode 371))^3 ≤
        (39654289238813347837524796846066688562:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((51613079108755310508511680099022136/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 371) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 371) ≤
        (((51613087114901688462329678687800746/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_371_value]
  have hL := validLogNode_sound (155118545439480138654582728497637070870/100000000000000000000000000000000000:ℚ) 10 39654289238813347837524765774749945284 39654289238813347837524796846066688562
    FearlessGridWitness.S log_receipt_node_371
  have hE := exp_actual_node_371
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_372_value :
    gridNode 372 = (((158220916348269741427674383067589812287/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 372
       (certifiedNodeIntegers.getD 617 0) =
       158220916348269741427674383067589812287 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_372 :
    (39975808943519012215654065924827305717:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 372))^3 ∧
    (Real.log (gridNode 372))^3 ≤
        (39975808943519012215654097163870151665:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((50934842098517702998689381905648089/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 372) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 372) ≤
        (((50934850157475731428432102849503636/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_372_value]
  have hL := validLogNode_sound (158220916348269741427674383067589812287/100000000000000000000000000000000000:ℚ) 10 39975808943519012215654065924827305717 39975808943519012215654097163870151665
    FearlessGridWitness.S log_receipt_node_372
  have hE := exp_actual_node_372
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_373_value :
    gridNode 373 = (((161385334675235136256227870728941608532/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 373
       (certifiedNodeIntegers.getD 617 0) =
       161385334675235136256227870728941608532 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_373 :
    (40299061903902075094139577230239801043:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 373))^3 ∧
    (Real.log (gridNode 373))^3 ≤
        (40299061903902075094139608637460240162:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((50252221275938568256791146789958524/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 373) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 373) ≤
        (((50252229385910771463380137333456673/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_373_value]
  have hL := validLogNode_sound (161385334675235136256227870728941608532/100000000000000000000000000000000000:ℚ) 10 40299061903902075094139577230239801043 40299061903902075094139608637460240162
    FearlessGridWitness.S log_receipt_node_373
  have hE := exp_actual_node_373
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_374_value :
    gridNode 374 = (((164613041368739838981352428143520440702/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 374
       (certifiedNodeIntegers.getD 617 0) =
       164613041368739838981352428143520440702 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_374 :
    (40624052779251991845294085204847020822:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 374))^3 ∧
    (Real.log (gridNode 374))^3 ≤
        (40624052779251991845294116780696589957:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((49565371851062049827937708316160885/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 374) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 374) ≤
        (((49565380010169328351501607138434962/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_374_value]
  have hL := validLogNode_sound (164613041368739838981352428143520440702/100000000000000000000000000000000000:ℚ) 10 40624052779251991845294085204847020822 40624052779251991845294116780696589957
    FearlessGridWitness.S log_receipt_node_374
  have hE := exp_actual_node_374
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_375_value :
    gridNode 375 = (((167905302196114635760979476706390849516/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 375
       (certifiedNodeIntegers.getD 617 0) =
       167905302196114635760979476706390849516 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_375 :
    (40950786228858217841430375362508294863:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 375))^3 ∧
    (Real.log (gridNode 375))^3 ≤
        (40950786228858217841430407107438837456:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((48874455953778719005701712772920360/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 375) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 375) ≤
        (((48874464160059704534636807302655517/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_375_value]
  have hL := validLogNode_sound (167905302196114635760979476706390849516/100000000000000000000000000000000000:ℚ) 10 40950786228858217841430375362508294863 40950786228858217841430407107438837456
    FearlessGridWitness.S log_receipt_node_375
  have hE := exp_actual_node_375
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_368
#print axioms real_node_pair_369
#print axioms real_node_pair_370
#print axioms real_node_pair_371
#print axioms real_node_pair_372
#print axioms real_node_pair_373
#print axioms real_node_pair_374
#print axioms real_node_pair_375
end GPT6WitnessBridge
