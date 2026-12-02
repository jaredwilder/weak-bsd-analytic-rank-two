import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 63, nodes 504 through 511.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_504 :
    ValidLogNode (2160163223547810991102992234523212879557/100000000000000000000000000000000000:ℚ) 14
      99416861904851685980107359922974107922 99416861904851685980107440201788061237 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_505 :
    ValidLogNode (2203366488018767210925052079213677137148/100000000000000000000000000000000000:ℚ) 14
      100009803857490609067243984301839524065 100009803857490609067244064899536238120 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_506 :
    ValidLogNode (2247433817779142555143553120797950679890/100000000000000000000000000000000000:ℚ) 14
      100605098751304495172337293179191897415 100605098751304495172337374096403448460 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_507 :
    ValidLogNode (2292382494134725406246424183213909693487/100000000000000000000000000000000000:ℚ) 14
      101202751245582799667700072068890862943 101202751245582799667700153306249328098 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_508 :
    ValidLogNode (2338230144017419914371352666878187887356/100000000000000000000000000000000000:ℚ) 14
      101802765999614977925645106484796056533 101802765999614977925645188042933512929 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_509 :
    ValidLogNode (2384994746897768312658779720215751645103/100000000000000000000000000000000000:ℚ) 14
      102405147672690485318485181940767114060 102405147672690485318485263820315637913 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_510 :
    ValidLogNode (2432694641835723678911955314620066678005/100000000000000000000000000000000000:ℚ) 14
      103009900924098777218533083950663670472 103009900924098777218533166152255338932 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_511 :
    ValidLogNode (2481348534672438152490194420912468011565/100000000000000000000000000000000000:ℚ) 14
      103617030413129308998101598028345361662 103617030413129308998101680552612251864 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_504
#print axioms log_receipt_node_505
#print axioms log_receipt_node_506
#print axioms log_receipt_node_507
#print axioms log_receipt_node_508
#print axioms log_receipt_node_509
#print axioms log_receipt_node_510
#print axioms log_receipt_node_511
end GPT6WitnessBridge
