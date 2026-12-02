import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 9.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_09_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      92359907450624474372605706524539409 1 posHornerWeights25K =
     (newCell 9).p.toNat := by decide
theorem panel25k_09_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      94587325756263456760781100295592083 9 negHornerWeights25K =
     (newCell 9).n.toNat := by decide
#print axioms panel25k_09_positive
#print axioms panel25k_09_negative
end GPT6Fast25K
