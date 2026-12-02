import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 8: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_08_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 94587324521808643039692080038479752 1 posHornerWeights =
      (GPT6Adaptive21.cell 8).p.toNat := by decide
theorem coarse_panel_08_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 96178768343111429277794433186590575 9 negHornerWeights =
      (GPT6Adaptive21.cell 8).n.toNat := by decide
#print axioms coarse_panel_08_positive_integer_exact
#print axioms coarse_panel_08_negative_integer_exact
end GPT6ShortGrid
