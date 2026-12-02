import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 5: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_05_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 98216277492425795368248885623793234 1 posHornerWeights =
      (GPT6Adaptive21.cell 5).p.toNat := by decide
theorem coarse_panel_05_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 98842555302078113512833001949679057 9 negHornerWeights =
      (GPT6Adaptive21.cell 5).n.toNat := by decide
#print axioms coarse_panel_05_positive_integer_exact
#print axioms coarse_panel_05_negative_integer_exact
end GPT6ShortGrid
