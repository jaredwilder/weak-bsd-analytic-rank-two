import OddOnlyCM
/-! Genuine CM-only 1D odd-coordinate integer evaluator benchmark
for n=24989 near the actual 25000 Fourier cutoff. -/
namespace GPT6FastHarness
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem odd_cm_trace_24989 :
    cmOddOneDim 24989 (Nat.sqrt 24989) = -10 := by decide +kernel
#print axioms odd_cm_trace_24989
end GPT6FastHarness
