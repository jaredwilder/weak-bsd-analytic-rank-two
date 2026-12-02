import Hecke7TsumReindex
import Mathlib
/-!
MAIN q-EULER HARD WALL: generic FULL INFINITE Hecke-U7 elliptic
logarithm identity, *without truncation*. Under the EXACT full
coefficient recurrence 7c_{7n}= -c_{n/7} when 7|n (zero otherwise),
Fourier root orthogonality turns seven rational translates of the
q-log into the negative high-dilation q-log.

This is the previously missing actual analytic operator needed to turn
literal class-number-three CM Heegner points into an Euler trace.
-/
namespace GPT6HardTrace
open Complex AddChar
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Infinite Hecke7 relation for absolutely summable power series.
The normalized seventh roots of unity and the factor 7 are exact. -/
theorem exact_hecke7_full_infinite_qseries (c:ℕ→ℂ) (q:ℂ)
  (hrec:∀ k:ℕ, (7:ℂ)*c (7*k) = if 7∣k then -(c (k/7)) else 0)
  (hsum:∀ b:ZMod 7, Summable (fun n:ℕ=> c n*(q*ZMod.stdAddChar b)^n)) :
  (∑ b:ZMod 7, ∑' n:ℕ, c n*(q*ZMod.stdAddChar b)^n) +
       (∑' n:ℕ, c n*(q^49)^n) = 0 := by
  have hmain :
    (∑ b:ZMod 7, ∑' n:ℕ, c n*(q*ZMod.stdAddChar b)^n) =
      -(∑' n:ℕ, c n*(q^49)^n) := by
    calc
      (∑ b:ZMod 7, ∑' n:ℕ, c n*(q*ZMod.stdAddChar b)^n) =
         ∑' n:ℕ, ∑ b:ZMod 7, c n*(q*ZMod.stdAddChar b)^n := by
           rw [Summable.tsum_finsetSum]
           intro b hb
           exact hsum b
      _ = ∑' n:ℕ, (c n*q^n)*(∑ b:ZMod 7, (ZMod.stdAddChar b)^n) := by
          apply tsum_congr
          intro n
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          rw [mul_pow]
          ring
      _ = ∑' n:ℕ, if 7∣n then (7:ℂ)*c n*q^n else 0 := by
          apply tsum_congr
          intro n
          rw [hecke7_exact_roots_filter]
          split_ifs <;> ring
      _ = ∑' k:ℕ, (7:ℂ)*c (7*k)*q^(7*k) := by
          rw [tsum_divisor_filter_reindex 7 (by norm_num)]
      _ = ∑' k:ℕ, if 7∣k then (-(c (k/7)))*q^(7*k) else 0 := by
          apply tsum_congr
          intro k
          rw [hrec k]
          split_ifs <;> ring
      _ = ∑' m:ℕ, (-c m)*q^(49*m) := by
          rw [tsum_divisor_filter_reindex 7 (by norm_num)]
          apply tsum_congr
          intro m
          simp only [Nat.mul_div_cancel_left _ (by norm_num : 0<7)]
          ring
      _ = -(∑' n:ℕ, c n*(q^49)^n) := by
          rw [←tsum_neg]
          apply tsum_congr
          intro n
          rw [pow_mul]
          ring
  rw [hmain]
  simp

#print axioms exact_hecke7_full_infinite_qseries
end GPT6HardTrace
