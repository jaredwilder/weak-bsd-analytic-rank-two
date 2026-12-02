import FixedPointSigned
import Mathlib
/-!
CERTIFIED ONE-PASS INTEGER LEDGER FOR A FULL SIGNED L-SERIES PREFIX.
Three integers (lower power, upper power, signed accumulated lower bound)
are maintained per term, avoiding O(K²) recomputation of rounded powers.
The state machine's EXACT value is mathematically proved equal to the
sum of all termwise signed lower bounds. No native_decide or IO axioms.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 10000000

structure LedgerState where
  low : ℕ
  high : ℕ
  total : ℤ
  deriving Repr, DecidableEq

/-- One-pass ledger: one coefficient lookup, two small multiplications,
three integer divisions and one integer addition per coefficient. -/
def ledger (a:ℕ→ℤ) (S L U:ℕ) : ℕ → LedgerState
  | 0 => ⟨S,S,0⟩
  | n+1 =>
      let prev := ledger a S L U n
      let lo := prev.low*L/S
      let hi := prev.high*U/S+1
      let c := a (n+1)
      let w : ℕ := if 0≤c then lo else hi
      ⟨lo,hi,prev.total + (c*(w:ℤ))/(n+1:ℤ)⟩

/-- The state invariant is an EXACT integer identity, rather than a
claimed correspondence to a numerical Python script. -/
theorem ledger_exact_invariant (a:ℕ→ℤ) (S L U n:ℕ) :
  (ledger a S L U n).low = lower S L n ∧
  (ledger a S L U n).high = upper S U n ∧
  (ledger a S L U n).total =
    ∑ k∈Finset.range n, signedTerm S L U (a (k+1)) (k+1) := by
  induction n with
  | zero =>
    simp [ledger,lower,upper]
  | succ n ih =>
    rcases ih with ⟨hl,hu,ht⟩
    simp only [ledger, hl, hu, ht, lower, upper,
       Finset.sum_range_succ, signedTerm]
    exact ⟨trivial,trivial,rfl⟩

/-- Whole-one-pass machine output is a TRUE lower bound for signed
Fourier prefix. The only remaining numerical fact to prove is a
concrete inequality in the executable integer `ledger.total`. -/
theorem ledger_onepass_is_rigorous_lower_bound
    (a:ℕ→ℤ) (S L U K:ℕ) (hS:0<S) :
  (((ledger a S L U K).total:ℤ):ℝ)/(S:ℝ) ≤
   ∑ k∈Finset.range K,
     (a (k+1):ℝ)*(if 0≤a (k+1) then ((L:ℝ)/(S:ℝ))^(k+1)
       else ((U:ℝ)/(S:ℝ))^(k+1))/((k+1:ℕ):ℝ) := by
  rw [(ledger_exact_invariant a S L U K).2.2]
  exact signedFinitePrefix_sound S L U K hS a

#print axioms ledger_exact_invariant
#print axioms ledger_onepass_is_rigorous_lower_bound
end BSDKernelFixedPoint
