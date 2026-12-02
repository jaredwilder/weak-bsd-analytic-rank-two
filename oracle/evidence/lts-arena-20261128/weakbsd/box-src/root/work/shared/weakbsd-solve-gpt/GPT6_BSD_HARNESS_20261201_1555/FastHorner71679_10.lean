import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 10, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_10_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 89468169474381151412141425480640538 1 fastPosHornerWeights =
      (shortCell 10).p.toNat := by decide
theorem fast_panel_10_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 92359909172210934016558664614152911 9 fastNegHornerWeights =
      (shortCell 10).n.toNat := by decide
#print axioms fast_panel_10_positive_integer_exact
#print axioms fast_panel_10_negative_integer_exact
end GPT6FastHarness
