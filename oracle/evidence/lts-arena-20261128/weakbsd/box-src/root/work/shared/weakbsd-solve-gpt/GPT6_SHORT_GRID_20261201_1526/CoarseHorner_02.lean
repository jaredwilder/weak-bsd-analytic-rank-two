import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 2: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_02_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 99559790065947479260020634006497759 1 posHornerWeights =
      (GPT6Adaptive21.cell 2).p.toNat := by decide
theorem coarse_panel_02_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 99756732853042191865361547563358227 9 negHornerWeights =
      (GPT6Adaptive21.cell 2).n.toNat := by decide
#print axioms coarse_panel_02_positive_integer_exact
#print axioms coarse_panel_02_negative_integer_exact
end GPT6ShortGrid
