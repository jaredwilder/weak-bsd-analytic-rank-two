import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 20: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_20_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 2843286707922621325608058142755493 1 posHornerWeights =
      (GPT6Adaptive21.cell 20).p.toNat := by decide
theorem coarse_panel_20_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 7476397659633226221340119400202765 9 negHornerWeights =
      (GPT6Adaptive21.cell 20).n.toNat := by decide
#print axioms coarse_panel_20_positive_integer_exact
#print axioms coarse_panel_20_negative_integer_exact
end GPT6ShortGrid
