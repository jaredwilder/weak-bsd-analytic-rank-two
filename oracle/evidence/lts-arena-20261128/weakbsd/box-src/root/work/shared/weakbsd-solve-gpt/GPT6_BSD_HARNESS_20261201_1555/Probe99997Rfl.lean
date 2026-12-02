import E2605FastOneDimAllCoefficients
/-! Kernel reduction strategy benchmark, no native_decide nor sorry. -/
namespace GPT6FastHarness
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem hc99997_rfl : GPT6FastE2605.hcOneDimSqrt 99997 = 342 := by rfl
#print axioms hc99997_rfl
end GPT6FastHarness
