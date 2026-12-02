import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 36, nodes 288 through 295.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_288 :
    ValidLogNode (29981231472716761927599011714141711299/100000000000000000000000000000000000:ℚ) 8
      18550085020147253360719740627027238071 18550085020147253360719755606164535584 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_289 :
    ValidLogNode (30580856102171097166150991948424545524/100000000000000000000000000000000000:ℚ) 8
      18743986786670270091653816224901494835 18743986786670270091653831308241172519 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_290 :
    ValidLogNode (31192473224214519109474011787393036434/100000000000000000000000000000000000:ℚ) 8
      18939235087845889420982905327850999470 18939235087845889420982920515754243983 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_291 :
    ValidLogNode (31816322688698809491663492023140897162/100000000000000000000000000000000000:ℚ) 8
      19135834582963566721019793449735387346 19135834582963566721019808742563385638 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_292 :
    ValidLogNode (32452649142472785681496761863603715105/100000000000000000000000000000000000:ℚ) 8
      19333789931312757364077266104414294123 19333789931312757364077281502528232872 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_293 :
    ValidLogNode (33101702125322241395126697100875789407/100000000000000000000000000000000000:ℚ) 8
      19533105792182916722468108805747355491 19533105792182916722468124309508421340 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_294 :
    ValidLogNode (33763736167828686223029231042893305195/100000000000000000000000000000000000:ℚ) 8
      19733786824863500168505107067594206816 19733786824863500168505122677363586731 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_295 :
    ValidLogNode (34439010891185259947489815663751171298/100000000000000000000000000000000000:ℚ) 8
      19935837688643963074501046403814483766 19935837688643963074501062119953364411 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_288
#print axioms log_receipt_node_289
#print axioms log_receipt_node_290
#print axioms log_receipt_node_291
#print axioms log_receipt_node_292
#print axioms log_receipt_node_293
#print axioms log_receipt_node_294
#print axioms log_receipt_node_295
end GPT6WitnessBridge
