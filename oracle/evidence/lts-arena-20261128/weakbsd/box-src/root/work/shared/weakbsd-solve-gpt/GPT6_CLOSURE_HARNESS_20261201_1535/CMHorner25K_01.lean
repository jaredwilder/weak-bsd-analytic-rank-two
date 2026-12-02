import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 1.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_01_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      99756732796057614450753277909527284 1 posHornerWeights25K =
     (newCell 1).p.toNat := by decide
theorem panel25k_01_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      99880670776826740273362813121982866 9 negHornerWeights25K =
     (newCell 1).n.toNat := by decide
#print axioms panel25k_01_positive
#print axioms panel25k_01_negative
end GPT6Fast25K
