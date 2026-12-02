import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 09, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_09_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 92359907450624474372605706524539409 1 fastPosHornerWeights =
      (shortCell 9).p.toNat := by decide
theorem fast_panel_09_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 94587325756263456760781100295592083 9 fastNegHornerWeights =
      (shortCell 9).n.toNat := by decide
#print axioms fast_panel_09_positive_integer_exact
#print axioms fast_panel_09_negative_integer_exact
end GPT6FastHarness
