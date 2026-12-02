import OnePassCertifiedLedger
import Mathlib
/-!
PRODUCTION performance engineering for exact Lean-kernel check:
TAIL-RECURSIVE O(K) ledger with an accumulator, proven extensional
EQUALITY to the earlier mathematically certified predecessor-recursive
ledger. No IO, no native_decide or trusted data. This prevents
K-deep call stack from being a necessary part of certification.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 10000000

/-- One step of the mathematically exact integer Fourier ledger. -/
def ledgerStep (a:ℕ→ℤ) (S L U:ℕ) (n:ℕ) (s:LedgerState) : LedgerState :=
    let lo := s.low*L/S
    let hi := s.high*U/S+1
    let c := a (n+1)
    let w : ℕ := if 0≤c then lo else hi
    ⟨lo,hi,s.total + (c*(w:ℤ))/(n+1:ℤ)⟩

/-- All numerical steps in tail position, unlike recursively
reconstructing `ledger n` before every update. -/
def ledgerTailGo (a:ℕ→ℤ) (S L U:ℕ) (n:ℕ)
     (s:LedgerState) : ℕ→LedgerState
  | 0 => s
  | k+1 => ledgerTailGo a S L U (n+1)
      (ledgerStep a S L U n s) k

/-- The optimized implementation computes exactly the same integer
as the original theorem-certified Fourier ledger. -/
theorem ledgerTailGo_eq_ledger (a:ℕ→ℤ) (S L U n k:ℕ) :
  ledgerTailGo a S L U n (ledger a S L U n) k =
      ledger a S L U (n+k) := by
  induction k generalizing n with
  | zero => simp [ledgerTailGo]
  | succ k ih =>
    have he : ledgerStep a S L U n (ledger a S L U n) =
       ledger a S L U (n+1) := by
      simp only [ledgerStep,ledger]
    calc
      ledgerTailGo a S L U n (ledger a S L U n) (k+1) =
         ledgerTailGo a S L U (n+1)
            (ledgerStep a S L U n (ledger a S L U n)) k := rfl
      _ = ledgerTailGo a S L U (n+1) (ledger a S L U (n+1)) k := by rw [he]
      _ = ledger a S L U ((n+1)+k) := ih (n+1)
      _ = ledger a S L U (n+(k+1)) := by congr 1; omega

/-- TAIL recursive onepass implementation; the equality is proved
for ALL K, including 802000 and arbitrary signed elliptic coefficients. -/
def ledgerFast (a:ℕ→ℤ) (S L U K:ℕ) : LedgerState :=
  ledgerTailGo a S L U 0 ⟨S,S,0⟩ K

theorem ledgerFast_eq (a:ℕ→ℤ) (S L U K:ℕ) :
  ledgerFast a S L U K=ledger a S L U K := by
  change ledgerTailGo a S L U 0 (ledger a S L U 0) K = _
  simpa using ledgerTailGo_eq_ledger a S L U 0 K

/-- All analytic soundness of the previous ledger transfers without
reproving ANY transcendental bound. -/
theorem ledgerFast_true_lower_bound
    (a:ℕ→ℤ) (S L U K:ℕ) (hS:0<S) :
  (((ledgerFast a S L U K).total:ℤ):ℝ)/(S:ℝ) ≤
   ∑ k∈Finset.range K,
     (a (k+1):ℝ)*(if 0≤a (k+1) then ((L:ℝ)/(S:ℝ))^(k+1)
       else ((U:ℝ)/(S:ℝ))^(k+1))/((k+1:ℕ):ℝ) := by
  rw [ledgerFast_eq]
  exact ledger_onepass_is_rigorous_lower_bound a S L U K hS

#print axioms ledgerTailGo_eq_ledger
#print axioms ledgerFast_eq
#print axioms ledgerFast_true_lower_bound
end BSDKernelFixedPoint
