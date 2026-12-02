import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 18, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_18_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 14008750303560857245824882483148221 1 fastPosHornerWeights =
      (shortCell 18).p.toNat := by decide
theorem fast_panel_18_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 23214659883393477628769840037569650 9 fastNegHornerWeights =
      (shortCell 18).n.toNat := by decide
#print axioms fast_panel_18_positive_integer_exact
#print axioms fast_panel_18_negative_integer_exact
end GPT6FastHarness
