import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 12: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_12_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 79691002530812104864828334711257180 1 posHornerWeights =
      (GPT6Adaptive21.cell 12).p.toNat := by decide
theorem coarse_panel_12_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 85304277024355849778641345157434471 9 negHornerWeights =
      (GPT6Adaptive21.cell 12).n.toNat := by decide
#print axioms coarse_panel_12_positive_integer_exact
#print axioms coarse_panel_12_negative_integer_exact
end GPT6ShortGrid
