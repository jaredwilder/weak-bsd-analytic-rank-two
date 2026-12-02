import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 19.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_19_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      7476393112184237569832024302228263 1 posHornerWeights25K =
     (newCell 19).p.toNat := by decide
theorem panel25k_19_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      14008756761183529906511575601942335 9 negHornerWeights25K =
     (newCell 19).n.toNat := by decide
#print axioms panel25k_19_positive
#print axioms panel25k_19_negative
end GPT6Fast25K
