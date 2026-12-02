import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 10: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_10_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 89468169474381151412141425480640538 1 posHornerWeights =
      (GPT6Adaptive21.cell 10).p.toNat := by decide
theorem coarse_panel_10_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 92359909172210934016558664614152911 9 negHornerWeights =
      (GPT6Adaptive21.cell 10).n.toNat := by decide
#print axioms coarse_panel_10_positive_integer_exact
#print axioms coarse_panel_10_negative_integer_exact
end GPT6ShortGrid
