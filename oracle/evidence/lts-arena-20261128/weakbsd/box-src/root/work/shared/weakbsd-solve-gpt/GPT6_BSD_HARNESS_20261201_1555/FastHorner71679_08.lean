import FastCMHornerData71679
import FastGrid71679
/-! EXACT integer fast 71679-cutoff panel 08, all 6569
nonzero positive/negative Fourier rows in the fixed-point evaluator.
Python numbers are UNTRUSTED until these decide proofs pass. -/
namespace GPT6FastHarness
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem fast_panel_08_positive_integer_exact :
    GPT6FixedPoint.sparseNodeLower FastCertificateS 94587324521808643039692080038479752 1 fastPosHornerWeights =
      (shortCell 8).p.toNat := by decide
theorem fast_panel_08_negative_integer_exact :
    GPT6FixedPoint.sparseNodeUpper FastCertificateS 96178768343111429277794433186590575 9 fastNegHornerWeights =
      (shortCell 8).n.toNat := by decide
#print axioms fast_panel_08_positive_integer_exact
#print axioms fast_panel_08_negative_integer_exact
end GPT6FastHarness
