import GridOriginalIndex
import LogReceipt_036
import ExpReceipt_036
/-! Exact original E2605 signed heat-kernel endpoint data:
    block 36, nodes 288 through 295.
    True real log-cube + true exp(-C*t) on the ACTUAL gridNode i.
    All numeric data are checked against the original 617 rows.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem real_grid_node_288_value :
    gridNode 288 = (((29981231472716761927599011714141711299/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 288
       (certifiedNodeIntegers.getD 617 0) =
       29981231472716761927599011714141711299 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_288 :
    (18550085020147253360719740627027238071:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 288))^3 ∧
    (Real.log (gridNode 288))^3 ≤
        (18550085020147253360719755606164535584:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((87999936361202867017324065097137787/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 288) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 288) ≤
        (((87999938999549368197330006435008095/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_288_value]
  have hL := validLogNode_sound (29981231472716761927599011714141711299/100000000000000000000000000000000000:ℚ) 8 18550085020147253360719740627027238071 18550085020147253360719755606164535584
    FearlessGridWitness.S log_receipt_node_288
  have hE := exp_actual_node_288
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_289_value :
    gridNode 289 = (((30580856102171097166150991948424545524/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 289
       (certifiedNodeIntegers.getD 617 0) =
       30580856102171097166150991948424545524 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_289 :
    (18743986786670270091653816224901494835:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 289))^3 ∧
    (Real.log (gridNode 289))^3 ≤
        (18743986786670270091653831308241172519:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((87775235883493144654522490380821010/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 289) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 289) ≤
        (((87775238567735043584958696397821679/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_289_value]
  have hL := validLogNode_sound (30580856102171097166150991948424545524/100000000000000000000000000000000000:ℚ) 8 18743986786670270091653816224901494835 18743986786670270091653831308241172519
    FearlessGridWitness.S log_receipt_node_289
  have hE := exp_actual_node_289
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_290_value :
    gridNode 290 = (((31192473224214519109474011787393036434/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 290
       (certifiedNodeIntegers.getD 617 0) =
       31192473224214519109474011787393036434 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_290 :
    (18939235087845889420982905327850999470:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 290))^3 ∧
    (Real.log (gridNode 290))^3 ≤
        (18939235087845889420982920515754243983:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((87546632467405402776704880654558013/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 290) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 290) ≤
        (((87546635198201434476538213533068137/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_290_value]
  have hL := validLogNode_sound (31192473224214519109474011787393036434/100000000000000000000000000000000000:ℚ) 8 18939235087845889420982905327850999470 18939235087845889420982920515754243983
    FearlessGridWitness.S log_receipt_node_290
  have hE := exp_actual_node_290
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_291_value :
    gridNode 291 = (((31816322688698809491663492023140897162/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 291
       (certifiedNodeIntegers.getD 617 0) =
       31816322688698809491663492023140897162 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_291 :
    (19135834582963566721019793449735387346:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 291))^3 ∧
    (Real.log (gridNode 291))^3 ≤
        (19135834582963566721019808742563385638:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((87314070331664174700534235660630854/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 291) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 291) ≤
        (((87314073109676855829578416791567338/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_291_value]
  have hL := validLogNode_sound (31816322688698809491663492023140897162/100000000000000000000000000000000000:ℚ) 8 19135834582963566721019793449735387346 19135834582963566721019808742563385638
    FearlessGridWitness.S log_receipt_node_291
  have hE := exp_actual_node_291
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_292_value :
    gridNode 292 = (((32452649142472785681496761863603715105/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 292
       (certifiedNodeIntegers.getD 617 0) =
       32452649142472785681496761863603715105 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_292 :
    (19333789931312757364077266104414294123:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 292))^3 ∧
    (Real.log (gridNode 292))^3 ≤
        (19333789931312757364077281502528232872:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((87077493385809290854830398152736549/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 292) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 292) ≤
        (((87077496211704677764389452382569166/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_292_value]
  have hL := validLogNode_sound (32452649142472785681496761863603715105/100000000000000000000000000000000000:ℚ) 8 19333789931312757364077266104414294123 19333789931312757364077281502528232872
    FearlessGridWitness.S log_receipt_node_292
  have hE := exp_actual_node_292
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_293_value :
    gridNode 293 = (((33101702125322241395126697100875789407/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 293
       (certifiedNodeIntegers.getD 617 0) =
       33101702125322241395126697100875789407 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_293 :
    (19533105792182916722468108805747355491:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 293))^3 ∧
    (Real.log (gridNode 293))^3 ≤
        (19533105792182916722468124309508421340:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((86836845251220948223052336365368819/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 293) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 293) ≤
        (((86836848125668380806222464833303383/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_293_value]
  have hL := validLogNode_sound (33101702125322241395126697100875789407/100000000000000000000000000000000000:ℚ) 8 19533105792182916722468108805747355491 19533105792182916722468124309508421340
    FearlessGridWitness.S log_receipt_node_293
  have hE := exp_actual_node_293
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_294_value :
    gridNode 294 = (((33763736167828686223029231042893305195/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 294
       (certifiedNodeIntegers.getD 617 0) =
       33763736167828686223029231042893305195 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_294 :
    (19733786824863500168505107067594206816:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 294))^3 ∧
    (Real.log (gridNode 294))^3 ≤
        (19733786824863500168505122677363586731:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((86592069283363766744142203345056566/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 294) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 294) ≤
        (((86592072207035597611020732424930482/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_294_value]
  have hL := validLogNode_sound (33763736167828686223029231042893305195/100000000000000000000000000000000000:ℚ) 8 19733786824863500168505107067594206816 19733786824863500168505122677363586731
    FearlessGridWitness.S log_receipt_node_294
  have hE := exp_actual_node_294
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

private theorem real_grid_node_295_value :
    gridNode 295 = (((34439010891185259947489815663751171298/100000000000000000000000000000000000:ℚ)):ℝ) := by
  rw [indexed_original_grid_point]
  have h : certifiedNodeIntegers.getD 295
       (certifiedNodeIntegers.getD 617 0) =
       34439010891185259947489815663751171298 := by decide
  rw [h]
  norm_num [FearlessGridWitness.S]

theorem real_node_pair_295 :
    (19935837688643963074501046403814483766:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        (Real.log (gridNode 295))^3 ∧
    (Real.log (gridNode 295))^3 ≤
        (19935837688643963074501062119953364411:ℝ)/(FearlessGridWitness.S:ℝ) ∧
    (((86343108595290242645193191193235126/100000000000000000000000000000000000:ℚ):ℝ)) ≤
        FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 295) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode 295) ≤
        (((86343111568861551140612534317190663/100000000000000000000000000000000000:ℚ):ℝ)) := by
  rw [real_grid_node_295_value]
  have hL := validLogNode_sound (34439010891185259947489815663751171298/100000000000000000000000000000000000:ℚ) 8 19935837688643963074501046403814483766 19935837688643963074501062119953364411
    FearlessGridWitness.S log_receipt_node_295
  have hE := exp_actual_node_295
  exact ⟨by simpa using hL.1,by simpa using hL.2,hE.1,hE.2⟩

#print axioms real_node_pair_288
#print axioms real_node_pair_289
#print axioms real_node_pair_290
#print axioms real_node_pair_291
#print axioms real_node_pair_292
#print axioms real_node_pair_293
#print axioms real_node_pair_294
#print axioms real_node_pair_295
end GPT6WitnessBridge
