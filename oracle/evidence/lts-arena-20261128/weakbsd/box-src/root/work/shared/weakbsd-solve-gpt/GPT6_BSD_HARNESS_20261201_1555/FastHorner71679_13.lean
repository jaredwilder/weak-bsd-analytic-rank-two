import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 13, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_13_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 71367320563122233783814488099421063 1 fastPosHornerWeights =
      (shortCell 13).p.toNat := by decide
theorem fast_panel_13_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 79691006773721428800691644694603092 9 fastNegHornerWeights =
      (shortCell 13).n.toNat := by decide
#print axioms fast_panel_13_positive_integer_exact
#print axioms fast_panel_13_negative_integer_exact
end GPT6FastHarness
