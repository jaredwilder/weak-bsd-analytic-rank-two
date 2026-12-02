import CMHorner25KData
import Adaptive25kWitness
/-! Strictly exact outward-rounded signed K25K Horner panel 8.
All supplied candidate weights are checked in Lean, not trusted. -/
namespace GPT6Fast25K
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
theorem panel25k_08_positive :
   GPT6FixedPoint.sparseNodeLower CertificateS25K
      94587324521808643039692080038479752 1 posHornerWeights25K =
     (newCell 8).p.toNat := by decide
theorem panel25k_08_negative :
   GPT6FixedPoint.sparseNodeUpper CertificateS25K
      96178768343111429277794433186590575 9 negHornerWeights25K =
     (newCell 8).n.toNat := by decide
#print axioms panel25k_08_positive
#print axioms panel25k_08_negative
end GPT6Fast25K
