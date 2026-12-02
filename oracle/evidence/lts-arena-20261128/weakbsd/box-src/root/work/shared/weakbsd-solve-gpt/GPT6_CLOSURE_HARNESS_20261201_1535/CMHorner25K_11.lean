import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 11.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_11_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      85304273844392202196800398319009186 1 posHornerWeights25K =
     (newCell 11).p.toNat := by decide
theorem panel25k_11_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      89468171809542117550496239308927868 9 negHornerWeights25K =
     (newCell 11).n.toNat := by decide
#print axioms panel25k_11_positive
#print axioms panel25k_11_negative
end GPT6Fast25K
