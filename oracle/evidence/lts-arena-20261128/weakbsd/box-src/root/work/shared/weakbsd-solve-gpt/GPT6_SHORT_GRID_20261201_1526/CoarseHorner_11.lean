import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 11: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_11_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 85304273844392202196800398319009186 1 posHornerWeights =
      (GPT6Adaptive21.cell 11).p.toNat := by decide
theorem coarse_panel_11_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 89468171809542117550496239308927868 9 negHornerWeights =
      (GPT6Adaptive21.cell 11).n.toNat := by decide
#print axioms coarse_panel_11_positive_integer_exact
#print axioms coarse_panel_11_negative_integer_exact
end GPT6ShortGrid
