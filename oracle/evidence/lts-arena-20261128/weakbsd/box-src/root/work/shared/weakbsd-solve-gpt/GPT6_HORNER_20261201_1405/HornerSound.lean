import FixedPointKernel
/-!
Every arithmetic step in the 100k-term signed Fourier endpoint witness
is implementable as exact Nat arithmetic. This file proves that integer
floor/upper multiplication preserve rigorous bounds for an arbitrary
finite nonnegative-coefficient polynomial evaluated by Horner recursion.
-/
namespace GPT6FixedPoint

def polynomial : List ℕ → ℝ → ℝ
  | [], _ => 0
  | w :: ws, q => (w : ℝ) + q * polynomial ws q

def hornerLower (S q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => w*S + mulFloor S q (hornerLower S q ws)

def hornerUpper (S q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => w*S + mulUpper S q (hornerUpper S q ws)

/-- Integer arithmetic computes a valid *lower bound* for ANY
nonnegative-coefficient polynomial, even after every Horner rounding. -/
theorem horner_lower_sound (S q : ℕ) (hS : 0 < S) (ws : List ℕ) :
    (((hornerLower S q ws : ℕ) : ℝ) / S) ≤
      polynomial ws ((q : ℝ) / S) := by
  induction ws with
  | nil => simp [hornerLower, polynomial]
  | cons w ws ih =>
    have hq : (0 : ℝ) ≤ (q : ℝ)/S := by positivity
    have hr := floor_real S q (hornerLower S q ws) hS
    have heq : (((hornerLower S q (w::ws) : ℕ) : ℝ)/S) =
        (w:ℝ) + (((mulFloor S q (hornerLower S q ws) : ℕ):ℝ)/S) := by
      simp only [hornerLower, Nat.cast_add, Nat.cast_mul]
      have hs : (S:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
      field_simp <;> ring
    rw [heq]
    calc
      _ ≤ (w:ℝ) + (q:ℝ)/S * (((hornerLower S q ws:ℕ):ℝ)/S) :=
        by simpa only [add_comm] using (add_le_add_left hr (w:ℝ))
      _ ≤ (w:ℝ) + (q:ℝ)/S * polynomial ws ((q:ℝ)/S) :=
        by simpa only [add_comm] using
          (add_le_add_left (mul_le_mul_of_nonneg_left ih hq) (w:ℝ))
      _ = polynomial (w::ws) ((q:ℝ)/S) := rfl

/-- Dual outward rounding, deliberately one integer ULP conservative. -/
theorem horner_upper_sound (S q : ℕ) (hS : 0 < S) (ws : List ℕ) :
    polynomial ws ((q : ℝ)/S) ≤
      (((hornerUpper S q ws : ℕ):ℝ)/S) := by
  induction ws with
  | nil => simp [hornerUpper, polynomial]
  | cons w ws ih =>
    have hq : (0 : ℝ) ≤ (q : ℝ)/S := by positivity
    have hr := upper_real S q (hornerUpper S q ws) hS
    have heq : (((hornerUpper S q (w::ws) : ℕ):ℝ)/S) =
        (w:ℝ) + (((mulUpper S q (hornerUpper S q ws) : ℕ):ℝ)/S) := by
      simp only [hornerUpper, Nat.cast_add, Nat.cast_mul]
      have hs : (S:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
      field_simp <;> ring
    rw [heq]
    calc
      (w:ℝ) + (q:ℝ)/S * polynomial ws ((q:ℝ)/S) ≤
          (w:ℝ) + (q:ℝ)/S * (((hornerUpper S q ws:ℕ):ℝ)/S) :=
        by simpa only [add_comm] using
          (add_le_add_left (mul_le_mul_of_nonneg_left ih hq) (w:ℝ))
      _ ≤ (w:ℝ) + ((mulUpper S q (hornerUpper S q ws):ℕ):ℝ)/S :=
        by simpa only [add_comm] using (add_le_add_left hr (w:ℝ))

#print axioms horner_lower_sound
#print axioms horner_upper_sound
end GPT6FixedPoint
