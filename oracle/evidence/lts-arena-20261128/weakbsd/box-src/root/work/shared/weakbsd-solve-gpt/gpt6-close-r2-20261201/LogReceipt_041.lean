import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 41, nodes 328 through 335.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_328 :
    ValidLogNode (66199748255776538765614213552736083758/100000000000000000000000000000000000:ℚ) 9
      27402486489917027796514173017064645272 27402486489917027796514194874642594142 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_329 :
    ValidLogNode (67523743220892069540926497823790805433/100000000000000000000000000000000000:ℚ) 9
      27653883888319338867221489613705353539 27653883888319338867221511604764384157 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_330 :
    ValidLogNode (68874218085309910931745027780266621541/100000000000000000000000000000000000:ℚ) 9
      27906814192952467428835240269761803256 27906814192952467428835262394708250975 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_331 :
    ValidLogNode (70251702447016109150379928335871953971/100000000000000000000000000000000000:ℚ) 9
      28161282063105868853668210499093630124 28161282063105868853668232758333829934 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_332 :
    ValidLogNode (71656736495956431333387526902589393050/100000000000000000000000000000000000:ℚ) 9
      28417292158068998514033185815560469850 28417292158068998514033208209500756713 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_333 :
    ValidLogNode (73089871225875559960055277440641180911/100000000000000000000000000000000000:ℚ) 9
      28674849137131311782242951733021957742 28674849137131311782242974262068667028 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_334 :
    ValidLogNode (74551668650393071159256382989454004529/100000000000000000000000000000000000:ℚ) 9
      28933957659582264030610293765337729503 28933957659582264030610316429897196193 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_335 :
    ValidLogNode (76042702023400932582441510649243084619/100000000000000000000000000000000000:ℚ) 9
      29194622384711310631447997426367420840 29194622384711310631448020226845979897 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_328
#print axioms log_receipt_node_329
#print axioms log_receipt_node_330
#print axioms log_receipt_node_331
#print axioms log_receipt_node_332
#print axioms log_receipt_node_333
#print axioms log_receipt_node_334
#print axioms log_receipt_node_335
end GPT6WitnessBridge
