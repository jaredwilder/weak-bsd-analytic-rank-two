import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 17: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_17_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 23214651932190412706687245504534216 1 posHornerWeights =
      (GPT6Adaptive21.cell 17).p.toNat := by decide
theorem coarse_panel_17_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 34513755717167555434146515479724836 9 negHornerWeights =
      (GPT6Adaptive21.cell 17).n.toNat := by decide
#print axioms coarse_panel_17_positive_integer_exact
#print axioms coarse_panel_17_negative_integer_exact
end GPT6ShortGrid
