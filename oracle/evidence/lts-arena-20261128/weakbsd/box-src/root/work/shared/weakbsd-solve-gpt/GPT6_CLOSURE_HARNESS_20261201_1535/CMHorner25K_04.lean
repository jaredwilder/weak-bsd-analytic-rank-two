import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 4.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_04_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      98842555032196903895992220890824817 1 posHornerWeights25K =
     (newCell 4).p.toNat := by decide
theorem panel25k_04_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      99264437308266178990596418435982376 9 negHornerWeights25K =
     (newCell 4).n.toNat := by decide
#print axioms panel25k_04_positive
#print axioms panel25k_04_negative
end GPT6Fast25K
