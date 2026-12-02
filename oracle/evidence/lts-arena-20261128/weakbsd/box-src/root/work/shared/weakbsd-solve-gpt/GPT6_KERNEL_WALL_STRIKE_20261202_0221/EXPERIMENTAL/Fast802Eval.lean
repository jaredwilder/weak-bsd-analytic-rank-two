import FastTailRecursiveLedger
import Exact802KernelGoal
import Mathlib
/-!
Direct diagnostic of true fast 802000 original Fourier coefficient
integer certificate. Runs in Lean, not necessarily yet a kernel proof.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def fastActual802Ledger : LedgerState :=
  let hist := GPT6CMHistogram.cmHistogramOnePass 802000
  ledgerFast (fast802Coeff hist) S L U 802000

theorem fast_actual_same_true_802 :
  fastActual802Ledger = actual802Ledger := by
  unfold fastActual802Ledger actual802Ledger
  rw [ledgerFast_eq]

#eval fastActual802Ledger.total
#print axioms fast_actual_same_true_802
end BSDKernelFixedPoint
