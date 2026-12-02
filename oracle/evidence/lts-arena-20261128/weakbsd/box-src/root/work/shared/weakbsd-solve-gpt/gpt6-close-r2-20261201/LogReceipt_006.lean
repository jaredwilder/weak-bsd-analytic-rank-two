import RationalLogCore
/-! Original E2605 617-panel witness: exact rational log cube.
    Chunk 6, nodes 48 through 55.
    Every proposition is proved by norm_num over ℚ, NOT assumed.
-/
namespace GPT6WitnessBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem log_receipt_node_048 :
    ValidLogNode (258707038549942848317386327869402084/100000000000000000000000000000000000:ℚ) 1
      85880023241422469262591409044563100 85880023241422469262591461055456499 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_049 :
    ValidLogNode (263881179320941705283734054426790125/100000000000000000000000000000000000:ℚ) 1
      91360124189182871150486624773541567 91360124189182871150486678974129696 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_050 :
    ValidLogNode (269158802907360539389408735515325927/100000000000000000000000000000000000:ℚ) 1
      97068530320256516364872019579734001 97068530320256516364872076015165206 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_051 :
    ValidLogNode (274541978965507750177196910225632445/100000000000000000000000000000000000:ℚ) 1
      103009900924098777218533107322775975 103009900924098777218533166038198601 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_052 :
    ValidLogNode (280032818544817905180740848430145093/100000000000000000000000000000000000:ℚ) 1
      109188895290165026024255401862303063 109188895290165026024255462902865455 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_053 :
    ValidLogNode (285633474915714263284355665398747994/100000000000000000000000000000000000:ℚ) 1
      115610172707910635094824417057950838 115610172707910635094824480468801339 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_054 :
    ValidLogNode (291346144414028548550042778706722953/100000000000000000000000000000000000:ℚ) 1
      122278392466790976743025666769354869 122278392466790976743025732595641826 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

theorem log_receipt_node_055 :
    ValidLogNode (297173067302309119521043634280857412/100000000000000000000000000000000000:ℚ) 1
      129198213856261423281644664856150731 129198213856261423281644733143022489 FearlessGridWitness.S := by
  norm_num [ValidLogNode, lowerLogQ, upperLogQ,
    logZQ, logPoly24Q, logError24SharpQ,
    FearlessGridWitness.S, Finset.sum_range_succ]

#print axioms log_receipt_node_048
#print axioms log_receipt_node_049
#print axioms log_receipt_node_050
#print axioms log_receipt_node_051
#print axioms log_receipt_node_052
#print axioms log_receipt_node_053
#print axioms log_receipt_node_054
#print axioms log_receipt_node_055
end GPT6WitnessBridge
