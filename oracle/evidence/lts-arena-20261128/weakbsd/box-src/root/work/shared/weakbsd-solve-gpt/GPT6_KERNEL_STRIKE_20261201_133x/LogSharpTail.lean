import LogDyadicCertificate
import Mathlib
/-!
Sharpen the existing Mathlib arctanh logarithm remainder by the missing
factor 1/(2*n+1), exactly matching the E2605 rational witness generator.
-/
namespace GPT6Strike
open Real Finset
set_option maxHeartbeats 10000000

private theorem arctanh_hasSum (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
  HasSum (fun k : ℕ => z^(2*k+1)/(2*k+1))
    (1/2 * Real.log ((1+z)/(1-z))) := by
  have hz : |z| < 1 := by simpa [abs_of_nonneg hz0] using hz1
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one hz).mul_left (1/2:ℝ)
  have h1 : (1+z) ≠ 0 := by linarith
  have h2 : (1-z) ≠ 0 := by linarith
  have hf : (fun k : ℕ => z^(2*k+1)/(2*k+1)) =
      (fun i : ℕ => (1/2:ℝ)*(2*(1/(2*(i:ℝ)+1))*z^(2*i+1))) := by
    funext k
    push_cast
    ring
  have hv : (1/2:ℝ)*Real.log ((1+z)/(1-z)) =
      (1/2:ℝ)*(Real.log (1+z)-Real.log (1-z)) := by
    rw [Real.log_div h1 h2]
  rw [hf,hv]
  exact h



/-- The factor 1/(2n+1) in the geometric remainder is mathematically
necessary for the exact existing rational log witness; the standard
Mathlib looser estimate omits this useful factor. -/
theorem arctanh_upper_remainder_sharp
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
  1/2 * Real.log ((1+z)/(1-z)) ≤
    (∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1)) +
      z^(2*n+1)/((2*n+1)*(1-z^2)) := by
  let a : ℕ → ℝ := fun k => z^(2*k+1)/(2*k+1)
  have hs : HasSum a (1/2*Real.log ((1+z)/(1-z))) := arctanh_hasSum z hz0 hz1
  have hsum : Summable a := hs.summable
  have hsq0 : 0 ≤ z^2 := pow_nonneg hz0 _
  have hsq1 : z^2 < 1 := pow_lt_one₀ hz0 hz1 (by decide)
  let A : ℝ := z^(2*n+1)/(2*n+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hShift : Summable (fun k : ℕ => a (k+n)) :=
    (summable_nat_add_iff n).mpr hsum
  have hGeom : Summable (fun k : ℕ => A*(z^2)^k) :=
    (summable_geometric_of_lt_one hsq0 hsq1).mul_left A
  have hPoint (k : ℕ) : a (k+n) ≤ A*(z^2)^k := by
    have hdenNat : 2*n+1 ≤ 2*(k+n)+1 := by omega
    have hden : (2*n+1:ℝ) ≤ (2*(k+n)+1:ℝ) := by exact_mod_cast hdenNat
    have hpow : z^(2*(k+n)+1) = z^(2*n+1) * (z^2)^k := by
      have he : 2*(k+n)+1 = (2*n+1)+2*k := by omega
      rw [he,pow_add,pow_mul]
    dsimp [a,A]
    rw [hpow]
    push_cast
    calc
      z^(2*n+1)*(z^2)^k/(2*(k+n)+1) ≤
       z^(2*n+1)*(z^2)^k/(2*n+1) :=
         div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = z^(2*n+1)/(2*n+1)*(z^2)^k := by ring
  have hTail : (∑'k : ℕ, a (k+n)) ≤ A/(1-z^2) := by
    have hh := Summable.tsum_le_tsum hPoint hShift hGeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hsq0 hsq1] at hh
    simpa [A, div_eq_mul_inv] using hh
  have hsplit := Summable.sum_add_tsum_nat_add n hsum
  rw [hs.tsum_eq] at hsplit
  dsimp [a] at hsplit
  dsimp [a] at hTail
  dsimp [A] at hTail
  simp only [Nat.cast_add] at hTail hsplit
  calc
    1/2 * Real.log ((1+z)/(1-z)) =
      (∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1)) +
       (∑' k : ℕ, z^(2*(k+n)+1)/(2*(k+n)+1)) := hsplit.symm
    _ ≤ (∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1)) +
        z^(2*n+1)/(2*n+1)/(1-z^2) := add_le_add_right hTail _
    _ = (∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1)) +
        z^(2*n+1)/((2*n+1)*(1-z^2)) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
#print axioms arctanh_hasSum
#print axioms arctanh_upper_remainder_sharp
end GPT6Strike
