import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 16, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_16_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 34513747106040192960895344150322809 1 fastPosHornerWeights =
      (shortCell 16).p.toNat := by decide
theorem fast_panel_16_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 47481116444819605185810239149131892 9 fastNegHornerWeights =
      (shortCell 16).n.toNat := by decide
#print axioms fast_panel_16_positive_integer_exact
#print axioms fast_panel_16_negative_integer_exact
end GPT6FastHarness
