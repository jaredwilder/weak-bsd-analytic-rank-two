import HornerScaleBounds
/-!
Correctness of repeated integer outward rounding for powers of q. Sparse
Horner in the E2605 witness uses q^(gap), so this is a necessary
finite, kernel-checkable bridge to its 9033 nonzero Fourier coefficients.
-/
namespace GPT6FixedPoint

def powLower (S q : ℕ) : ℕ → ℕ
  | 0 => S
  | n+1 => mulFloor S q (powLower S q n)

def powUpper (S q : ℕ) : ℕ → ℕ
  | 0 => S
  | n+1 => mulUpper S q (powUpper S q n)

theorem power_floor_sound (S q k : ℕ) (hS : 0 < S) :
    ((powLower S q k:ℕ):ℝ)/S ≤ ((q:ℝ)/S)^k := by
  induction k with
  | zero =>
    simp [powLower]
    have hs : (S:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
    simp [hs]
  | succ k ih =>
    have hq : (0:ℝ) ≤ (q:ℝ)/S := by positivity
    have hr := floor_real S q (powLower S q k) hS
    change ((mulFloor S q (powLower S q k):ℕ):ℝ)/S ≤ ((q:ℝ)/S)^(k+1)
    rw [pow_succ]
    calc
      _ ≤ ((q:ℝ)/S) * (((powLower S q k:ℕ):ℝ)/S) := hr
      _ ≤ ((q:ℝ)/S)*(((q:ℝ)/S)^k) :=
        mul_le_mul_of_nonneg_left ih hq
      _ = ((q:ℝ)/S)^k*((q:ℝ)/S) := mul_comm _ _

theorem power_upper_sound (S q k : ℕ) (hS : 0 < S) :
    ((q:ℝ)/S)^k ≤ ((powUpper S q k:ℕ):ℝ)/S := by
  induction k with
  | zero =>
    simp [powUpper]
    have hs : (S:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
    simp [hs]
  | succ k ih =>
    have hq : (0:ℝ) ≤ (q:ℝ)/S := by positivity
    have hr := upper_real S q (powUpper S q k) hS
    change ((q:ℝ)/S)^(k+1) ≤ ((mulUpper S q (powUpper S q k):ℕ):ℝ)/S
    rw [pow_succ]
    calc
      _ = ((q:ℝ)/S)*(((q:ℝ)/S)^k) := mul_comm _ _
      _ ≤ ((q:ℝ)/S)*(((powUpper S q k:ℕ):ℝ)/S) :=
        mul_le_mul_of_nonneg_left ih hq
      _ ≤ _ := hr

#print axioms power_floor_sound
#print axioms power_upper_sound
end GPT6FixedPoint
