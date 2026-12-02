import Mathlib
/-! An explicit geometric majorant of the tail after 64 Fourier coefficients. -/
namespace FearlessTail
open scoped BigOperators

theorem term_majorant (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 4/5) (k : ℕ) :
    ((65+k : ℕ):ℝ)^2 * q^(65+k) ≤ 65^2*q^65*(5/6:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let x : ℝ := ((65+k : ℕ):ℝ)
    have hx : 65 ≤ x := by dsimp [x]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx0 : 0 ≤ x := by linarith
    have hs : (x+1)^2 * (4/5:ℝ) ≤ x^2 * (5/6:ℝ) := by
      have hh : 0 ≤ (x-65)*(x+17) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hstep : (x+1)^2*q ≤ x^2*(5/6:ℝ) :=
      (mul_le_mul_of_nonneg_left hq' (sq_nonneg _)).trans hs
    have hqpow : 0 ≤ q^(65+k) := pow_nonneg hq _
    have hi := mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 5/6)
    rw [show 65+(k+1)=65+k+1 by omega, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
    change (x+1)^2 * (q^(65+k)*q) ≤ 65^2*q^65*((5/6:ℝ)^k*(5/6:ℝ))
    calc
      _ = ((x+1)^2*q)*q^(65+k) := by ring
      _ ≤ (x^2*(5/6:ℝ))*q^(65+k) := mul_le_mul_of_nonneg_right hstep hqpow
      _ = (x^2*q^(65+k))*(5/6:ℝ) := by ring
      _ ≤ _ := by dsimp [x]; simpa only [mul_assoc] using hi

theorem bounded_fourier_tail (a : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 4/5)
    (ha : ∀ n ≥ 65, |a n| ≤ (n:ℝ)^2) :
    |∑' k : ℕ, a (65+k)*q^(65+k)| ≤ 6*65^2*q^65 := by
  let C : ℝ := 65^2*q^65
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num : (5/6:ℝ)<1)
  have hg' := hg.mul_left C
  have hdom (k : ℕ) : ‖a (65+k)*q^(65+k)‖ ≤ C*(5/6:ℝ)^k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
    exact (mul_le_mul_of_nonneg_right (ha _ (by omega)) (pow_nonneg hq _)).trans
      (term_majorant q hq hq' k)
  have hsum : Summable (fun k : ℕ => ‖a (65+k)*q^(65+k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hg'
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑' k : ℕ, ‖a (65+k)*q^(65+k)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, C*(5/6:ℝ)^k := Summable.tsum_le_tsum hdom hsum hg'
    _ = _ := by
      rw [hg.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      dsimp [C]
      norm_num
      <;> ring

#print axioms term_majorant
#print axioms bounded_fourier_tail
end FearlessTail
