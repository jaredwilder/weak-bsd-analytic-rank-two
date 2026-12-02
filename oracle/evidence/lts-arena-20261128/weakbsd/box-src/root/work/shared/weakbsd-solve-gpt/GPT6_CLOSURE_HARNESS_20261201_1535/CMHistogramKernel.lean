import E13D
import Mathlib
/-!
Gaussian CM histogram: evaluate ALL the coefficients of the integer
Gaussian norm theta series by ONE bounded lattice enumeration. This is
the computationally efficient proof-checker architecture for the remaining
100000 actual E2605 Fourier-coefficient correspondence.

The theorem below is a mathematical equality with original E13Cert.hcF,
not an assumed numerical file. A histogram computation can therefore
certify all indices together, rather than recalculating the full Gaussian
lattice separately at each index.
-/
namespace GPT6CMHistogram
open Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- The nonnegative Gaussian norm of an integer lattice point. -/
def cmNorm (xy : ℤ × ℤ) : ℕ := (xy.1^2+xy.2^2).toNat

/-- Original E32 Hecke CM weight with parity and residue convention. -/
def cmWeight (xy : ℤ × ℤ) : ℤ :=
  if xy.1%2=1 ∧ xy.2%2=0 ∧ (xy.1+xy.2)%4=1 then xy.1 else 0

/-- Single shared norm box for ALL Fourier coefficients. -/
def cmBox (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(m:ℤ)) m ×ˢ Finset.Icc (-(m:ℤ)) m

/-- Sparse histogram built as a sum of single-index contribution records. -/
def cmHistogram (m : ℕ) : ℕ →₀ ℤ :=
  ∑ xy ∈ cmBox m, Finsupp.single (cmNorm xy) (cmWeight xy)

private theorem cmNorm_eq_nat_iff (xy : ℤ × ℤ) (n : ℕ) :
    cmNorm xy = n ↔ xy.1^2 + xy.2^2 = (n:ℤ) := by
  have hn : (0:ℤ) ≤ xy.1^2 + xy.2^2 := by positivity
  unfold cmNorm
  constructor
  · intro h
    have hc := Int.toNat_of_nonneg hn
    have he := congrArg (fun k : ℕ => (k:ℤ)) h
    omega
  · intro h
    have hc := Int.toNat_of_nonneg hn
    apply Int.ofNat_injective
    omega

/-- The NEW simultaneous-computation identity: at ANY degree n, the
sparse histogram exactly matches the mathematical two-dimensional
Gaussian lattice coefficient. No cutoff error or untrusted receipt. -/
theorem histogram_matches_original_hcF (n m : ℕ) :
    cmHistogram m n = E13Cert.hcF n m := by
  classical
  unfold cmHistogram E13Cert.hcF
  rw [Finset.sum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro xy hxy
  change (Finsupp.single (cmNorm xy) (cmWeight xy)) n =
    if xy.1^2+xy.2^2=(n:ℤ) ∧ xy.1%2=1 ∧ xy.2%2=0 ∧ (xy.1+xy.2)%4=1
    then xy.1 else 0
  simp only [Finsupp.single_apply, cmWeight]
  rw [if_congr (cmNorm_eq_nat_iff xy n) (fun _ => rfl) (fun _ => rfl)]
  split_ifs <;> simp_all

#print axioms histogram_matches_original_hcF
end GPT6CMHistogram
