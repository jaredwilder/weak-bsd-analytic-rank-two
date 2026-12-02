import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 70, nodes 560 through 567.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_560 :
    ValidLogNode (6547811776356535886047612870854428494106/100000000000000000000000000000000000:ℚ) 15
      136374296165777347023466883306017320748 136374296165777347023466996174829981352 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_561 :
    ValidLogNode (6678768011883666603768565128271517063988/100000000000000000000000000000000000:ℚ) 16
      137106178129975472477867530496294958570 137106178129975472477867644169353151515 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_562 :
    ValidLogNode (6812343372121339935843936430836947405267/100000000000000000000000000000000000:ℚ) 16
      137840673955558061799740851358439925021 137840673955558061799740965437110849097 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_563 :
    ValidLogNode (6948590239563766734560815159453686353372/100000000000000000000000000000000000:ℚ) 16
      138577788301814570361399631008981217836 138577788301814570361399745493987246921 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_564 :
    ValidLogNode (7087562044355042069252031462642760080439/100000000000000000000000000000000000:ℚ) 16
      139317525828034453535156654961778472982 139317525828034453535156769853841979845 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_565 :
    ValidLogNode (7229313285242142910637072091895615282047/100000000000000000000000000000000000:ℚ) 16
      140059891193507166693324708730691325257 140059891193507166693324824030534683809 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_566 :
    ValidLogNode (7373899550946985768849813533733527587687/100000000000000000000000000000000000:ℚ) 16
      140804889057522165208216577829579410626 140804889057522165208216693537924994748 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_567 :
    ValidLogNode (7521377541965925484226809804408198139440/100000000000000000000000000000000000:ℚ) 16
      141552524079368904452145047772302365024 141552524079368904452145163889872547490 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_560
#print axioms log_receipt_node_561
#print axioms log_receipt_node_562
#print axioms log_receipt_node_563
#print axioms log_receipt_node_564
#print axioms log_receipt_node_565
#print axioms log_receipt_node_566
#print axioms log_receipt_node_567
end GPT6WitnessBridge
