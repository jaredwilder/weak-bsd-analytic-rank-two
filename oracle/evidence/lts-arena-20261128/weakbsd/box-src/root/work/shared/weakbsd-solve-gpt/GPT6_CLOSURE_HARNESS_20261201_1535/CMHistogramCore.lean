import E13D
import Mathlib
/-!
Gaussian CM polynomial histogram mathematical specification. The same
shared 2D lattice can generate the entire coefficient sequence in one
pass. Prove agreement with the actual E13Cert.hcF, independent of the
computation algorithm and external CSV.
-/
namespace GPT6CMHistogram
open Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def cmNorm (xy : ℤ × ℤ) : ℕ := (xy.1^2+xy.2^2).toNat

def cmWeight (xy : ℤ × ℤ) : ℤ :=
  if xy.1%2=1 ∧ xy.2%2=0 ∧ (xy.1+xy.2)%4=1 then xy.1 else 0

def cmBox (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(m:ℤ)) m ×ˢ Finset.Icc (-(m:ℤ)) m

/-- The semantics of the histogram at a requested Fourier index. -/
def cmLatticeCoeff (n m : ℕ) : ℤ :=
  ∑ xy ∈ cmBox m, if cmNorm xy = n then cmWeight xy else 0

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
    exact Int.ofNat_injective ((Int.toNat_of_nonneg hn).trans h)

/-- Mathematical equality of histogram coefficient at index n to the
original Gaussian lattice sum E13Cert.hcF, for every n and every box. -/
theorem histogram_spec_matches_hcF (n m : ℕ) :
    cmLatticeCoeff n m = E13Cert.hcF n m := by
  classical
  unfold cmLatticeCoeff E13Cert.hcF cmBox
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro xy _
  simp only [cmWeight]
  have heq := cmNorm_eq_nat_iff xy n
  by_cases h : xy.1^2+xy.2^2=(n:ℤ)
  · have hn : cmNorm xy=n := heq.mpr h
    simp only [if_pos hn, if_pos h]
    split_ifs <;> simp_all
  · have hn : cmNorm xy≠n := fun hh => h (heq.mp hh)
    simp [hn,h]

#print axioms histogram_spec_matches_hcF
end GPT6CMHistogram
