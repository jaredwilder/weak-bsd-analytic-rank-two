import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 16: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_16_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 34513747106040192960895344150322809 1 posHornerWeights =
      (GPT6Adaptive21.cell 16).p.toNat := by decide
theorem coarse_panel_16_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 47481116444819605185810239149131892 9 negHornerWeights =
      (GPT6Adaptive21.cell 16).n.toNat := by decide
#print axioms coarse_panel_16_positive_integer_exact
#print axioms coarse_panel_16_negative_integer_exact
end GPT6ShortGrid
