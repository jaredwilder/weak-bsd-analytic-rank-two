import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 49, nodes 392 through 399.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_392 :
    ValidLogNode (235107958637020455541953368487488498077/100000000000000000000000000000000000:ℚ) 11
      46776383584861630029049141528077891182 46776383584861630029049179685291930904 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_393 :
    ValidLogNode (239810117809760864652792435857238268038/100000000000000000000000000000000000:ℚ) 11
      47135280109578291100343833833082039771 47135280109578291100343872185224058675 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_394 :
    ValidLogNode (244606320165956081945848284574383033398/100000000000000000000000000000000000:ℚ) 11
      47496007735050913490563233084428748228 47496007735050913490563271631995378292 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_395 :
    ValidLogNode (249498446569275203584765250265870694065/100000000000000000000000000000000000:ℚ) 11
      47858571120568952572020124795977652302 47858571120568952572020163539465525507 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_396 :
    ValidLogNode (254488415500660707656460555271188107946/100000000000000000000000000000000000:ℚ) 11
      48222974925421863717027294481588387760 48222974925421863717027333421494135521 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_397 :
    ValidLogNode (259578183810673921809589766376611870104/100000000000000000000000000000000000:ℚ) 11
      48589223808899102297897527655120589794 48589223808899102297897566791940844099 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_398 :
    ValidLogNode (264769747486887400245781561704144107506/100000000000000000000000000000000000:ℚ) 11
      48957322430290123686943609830433894171 48957322430290123686943649164665287003 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_399 :
    ValidLogNode (270065142436625148250697192938226989656/100000000000000000000000000000000000:ℚ) 11
      49327275448884383256478326521387936455 49327275448884383256478366053527099413 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_392
#print axioms log_receipt_node_393
#print axioms log_receipt_node_394
#print axioms log_receipt_node_395
#print axioms log_receipt_node_396
#print axioms log_receipt_node_397
#print axioms log_receipt_node_398
#print axioms log_receipt_node_399
end GPT6WitnessBridge
