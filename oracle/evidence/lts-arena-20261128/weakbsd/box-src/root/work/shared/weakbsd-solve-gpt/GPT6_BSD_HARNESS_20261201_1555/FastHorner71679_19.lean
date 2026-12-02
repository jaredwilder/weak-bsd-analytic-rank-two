import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 19, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_19_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 7476393112184237569832024302228263 1 fastPosHornerWeights =
      (shortCell 19).p.toNat := by decide
theorem fast_panel_19_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 14008756761183529906511575601942335 9 fastNegHornerWeights =
      (shortCell 19).n.toNat := by decide
#print axioms fast_panel_19_positive_integer_exact
#print axioms fast_panel_19_negative_integer_exact
end GPT6FastHarness
