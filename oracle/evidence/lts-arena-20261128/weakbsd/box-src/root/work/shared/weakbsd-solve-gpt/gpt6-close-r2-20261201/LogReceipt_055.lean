import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 55, nodes 440 through 447.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_440 :
    ValidLogNode (608240837185060196335987198951951107479/100000000000000000000000000000000000:ℚ) 12
      66149485494405848720202051009805757159 66149485494405848720202103454123262787 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_441 :
    ValidLogNode (620405653928761400262706942930990129628/100000000000000000000000000000000000:ℚ) 12
      66601530533914313068704736353130449838 66601530533914313068704789036102106933 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_442 :
    ValidLogNode (632813767007336628267961081789609932220/100000000000000000000000000000000000:ℚ) 12
      67055630320072596607145833308015279588 67055630320072596607145886230182869657 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_443 :
    ValidLogNode (645470042347483360833320303425402130864/100000000000000000000000000000000000:ℚ) 12
      67511789512170154707838127388319873408 67511789512170154707838180550225186767 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_444 :
    ValidLogNode (658379443194433028049986709493910173481/100000000000000000000000000000000000:ℚ) 12
      67970012769496442743094404107903802270 67970012769496442743094457510088693603 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_445 :
    ValidLogNode (671547032058321688610986443683788376950/100000000000000000000000000000000000:ℚ) 12
      68430304751340916085227448980626276514 68430304751340916085227502623633026909 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_446 :
    ValidLogNode (684977972699488122383206172557464144489/100000000000000000000000000000000000:ℚ) 12
      68892670116993030106550047520344329085 68892670116993030106550101404717829763 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_447 :
    ValidLogNode (698677532153477884830870296008613427378/100000000000000000000000000000000000:ℚ) 12
      69357113525742240179374985240902858711 69357113525742240179375039367202781328 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_440
#print axioms log_receipt_node_441
#print axioms log_receipt_node_442
#print axioms log_receipt_node_443
#print axioms log_receipt_node_444
#print axioms log_receipt_node_445
#print axioms log_receipt_node_446
#print axioms log_receipt_node_447
end GPT6WitnessBridge
