import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 61, nodes 488 through 495.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_488 :
    ValidLogNode (1573561857132848797102853342456050787123/100000000000000000000000000000000000:ℚ) 13
      90245988682228303220797487351203197101 90245988682228303220797557583921028036 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_489 :
    ValidLogNode (1605033094275505773044910409305171802865/100000000000000000000000000000000000:ℚ) 13
      90801917239433748655165988646406716898 90801917239433748655166060185315210372 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_490 :
    ValidLogNode (1637133756161015888505808617491275238922/100000000000000000000000000000000000:ℚ) 13
      91360124189182871150486603465708288423 91360124189182871150486679078054942654 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_491 :
    ValidLogNode (1669876431284236206275924789841100743700/100000000000000000000000000000000000:ℚ) 14
      91920614190765126079072123553902590251 91920614190765126079072199744759649166 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_492 :
    ValidLogNode (1703273959909920930401443285637922758574/100000000000000000000000000000000000:ℚ) 14
      92483391903469968813235331213664403657 92483391903469968813235407715187224530 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_493 :
    ValidLogNode (1737339439108119349009472151350681213745/100000000000000000000000000000000000:ℚ) 14
      93048461986586854725289011691737911826 93048461986586854725289088504558570906 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_494 :
    ValidLogNode (1772086227890281735989661594377694838019/100000000000000000000000000000000000:ℚ) 14
      93615829099405239187545950501982749739 93615829099405239187546027626733324156 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_495 :
    ValidLogNode (1807527952448087370709454826265248734779/100000000000000000000000000000000000:ℚ) 14
      94185497901214577572318933158258553271 94185497901214577572319010595571120126 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_488
#print axioms log_receipt_node_489
#print axioms log_receipt_node_490
#print axioms log_receipt_node_491
#print axioms log_receipt_node_492
#print axioms log_receipt_node_493
#print axioms log_receipt_node_494
#print axioms log_receipt_node_495
end GPT6WitnessBridge
