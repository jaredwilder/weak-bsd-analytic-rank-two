import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 14, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_14_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 60577005727294384970217204781314870 1 fastPosHornerWeights =
      (shortCell 14).p.toNat := by decide
theorem fast_panel_14_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 71367326209335690151768076877968497 9 fastNegHornerWeights =
      (shortCell 14).n.toNat := by decide
#print axioms fast_panel_14_positive_integer_exact
#print axioms fast_panel_14_negative_integer_exact
end GPT6FastHarness
