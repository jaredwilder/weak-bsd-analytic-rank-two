import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 68, nodes 544 through 551.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_544 :
    ValidLogNode (4769726077475683350845263251844236666780/100000000000000000000000000000000000:ℚ) 15
      125015867906698841922107114182549098413 125015867906698841922107214390203703769 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_545 :
    ValidLogNode (4865120599025197017862168516881121400115/100000000000000000000000000000000000:ℚ) 15
      125706561752111476131483819286944648398 125706561752111476131483919863348361208 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_546 :
    ValidLogNode (4962423011005700958219411887218743828117/100000000000000000000000000000000000:ℚ) 15
      126399794910277288251328629444167648749 126399794910277288251328730389997694553 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_547 :
    ValidLogNode (5061671471225814977383800124963118704679/100000000000000000000000000000000000:ℚ) 15
      127095572040485733653954330168077733990 127095572040485733653954431484011339710 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_548 :
    ValidLogNode (5162904900650331276931476127462381078772/100000000000000000000000000000000000:ℚ) 15
      127793897802026267711673706972534525532 127793897802026267711673808659248931563 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_549 :
    ValidLogNode (5266162998663337902470105650011628700347/100000000000000000000000000000000000:ℚ) 15
      128494776854188345796799545371397563063 128494776854188345796799647429570106386 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_550 :
    ValidLogNode (5371486258636604660519507763011861274353/100000000000000000000000000000000000:ℚ) 15
      129198213856261423281644630878525841785 129198213856261423281644733308834501545 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_551 :
    ValidLogNode (5478915983809336753729897918272098499840/100000000000000000000000000000000000:ℚ) 15
      129904213467534955538521749007775085241 129904213467534955538521851810901762978 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_544
#print axioms log_receipt_node_545
#print axioms log_receipt_node_546
#print axioms log_receipt_node_547
#print axioms log_receipt_node_548
#print axioms log_receipt_node_549
#print axioms log_receipt_node_550
#print axioms log_receipt_node_551
end GPT6WitnessBridge
