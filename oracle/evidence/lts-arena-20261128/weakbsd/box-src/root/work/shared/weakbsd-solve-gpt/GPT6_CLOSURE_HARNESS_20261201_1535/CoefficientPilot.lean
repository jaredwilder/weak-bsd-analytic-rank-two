import E2605FastOneDimAllCoefficients
/-! Pilot exact checker. Every expected coefficient is an untrusted CSV suggestion,
and independently checked by Lean `decide +kernel` against explicit one-dimensional
CM lattice arithmetic. No `native_decide`, no admitted data, no external axiom. -/
namespace GPT6CoeffAudit
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem coeff_1 : GPT6FastE2605.fastE2605Coeff1D 1 = (1:ℤ) := by decide +kernel
#print axioms coeff_1
theorem coeff_9 : GPT6FastE2605.fastE2605Coeff1D 9 = (-3:ℤ) := by decide +kernel
#print axioms coeff_9
theorem coeff_13 : GPT6FastE2605.fastE2605Coeff1D 13 = (-6:ℤ) := by decide +kernel
#print axioms coeff_13
theorem coeff_17 : GPT6FastE2605.fastE2605Coeff1D 17 = (2:ℤ) := by decide +kernel
#print axioms coeff_17
theorem coeff_29 : GPT6FastE2605.fastE2605Coeff1D 29 = (-10:ℤ) := by decide +kernel
#print axioms coeff_29
theorem coeff_37 : GPT6FastE2605.fastE2605Coeff1D 37 = (2:ℤ) := by decide +kernel
#print axioms coeff_37
theorem coeff_41 : GPT6FastE2605.fastE2605Coeff1D 41 = (-10:ℤ) := by decide +kernel
#print axioms coeff_41
theorem coeff_49 : GPT6FastE2605.fastE2605Coeff1D 49 = (-7:ℤ) := by decide +kernel
#print axioms coeff_49
theorem coeff_53 : GPT6FastE2605.fastE2605Coeff1D 53 = (-14:ℤ) := by decide +kernel
#print axioms coeff_53
theorem coeff_61 : GPT6FastE2605.fastE2605Coeff1D 61 = (10:ℤ) := by decide +kernel
#print axioms coeff_61
theorem coeff_73 : GPT6FastE2605.fastE2605Coeff1D 73 = (-6:ℤ) := by decide +kernel
#print axioms coeff_73
theorem coeff_1009 : GPT6FastE2605.fastE2605Coeff1D 1009 = (30:ℤ) := by decide +kernel
#print axioms coeff_1009
theorem coeff_5001 : GPT6FastE2605.fastE2605Coeff1D 5001 = (0:ℤ) := by decide +kernel
#print axioms coeff_5001
theorem coeff_9997 : GPT6FastE2605.fastE2605Coeff1D 9997 = (-300:ℤ) := by decide +kernel
#print axioms coeff_9997
theorem coeff_10001 : GPT6FastE2605.fastE2605Coeff1D 10001 = (132:ℤ) := by decide +kernel
#print axioms coeff_10001
theorem coeff_30001 : GPT6FastE2605.fastE2605Coeff1D 30001 = (0:ℤ) := by decide +kernel
#print axioms coeff_30001
theorem coeff_49993 : GPT6FastE2605.fastE2605Coeff1D 49993 = (426:ℤ) := by decide +kernel
#print axioms coeff_49993
theorem coeff_70001 : GPT6FastE2605.fastE2605Coeff1D 70001 = (-98:ℤ) := by decide +kernel
#print axioms coeff_70001
theorem coeff_99997 : GPT6FastE2605.fastE2605Coeff1D 99997 = (342:ℤ) := by decide +kernel
#print axioms coeff_99997
end GPT6CoeffAudit
