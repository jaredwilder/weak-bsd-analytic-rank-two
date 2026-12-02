import CMHornerData
import CoarseWitness21
/-! Original EXACT signed coarse panel 19: Python integers are checked
by Lean kernel evaluation of the FULL 9,033-nonzero-term list. -/
namespace GPT6ShortGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem coarse_panel_19_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower CertificateS 7476393112184237569832024302228263 1 posHornerWeights =
      (GPT6Adaptive21.cell 19).p.toNat := by decide
theorem coarse_panel_19_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper CertificateS 14008756761183529906511575601942335 9 negHornerWeights =
      (GPT6Adaptive21.cell 19).n.toNat := by decide
#print axioms coarse_panel_19_positive_integer_exact
#print axioms coarse_panel_19_negative_integer_exact
end GPT6ShortGrid
