import Mathlib
/-!
Certified integer fixed-point powers with no native_decide, no external
floating point and no rational huge-power expansion. A single recurrence
supports positive/negative Fourier coefficient signs: floor for lower,
strict integer ceil for upper. All divisors strictly positive.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 10000000

/-- Lower fixed point iteration, one multiply and one division per step. -/
def lower (S L:ℕ) : ℕ → ℕ
  | 0 => S
  | n+1 => lower S L n * L / S

/-- Upper fixed point iteration, using a +1 correction, so even exact
integer divisibility remains a safe overestimate. -/
def upper (S U:ℕ) : ℕ → ℕ
  | 0 => S
  | n+1 => upper S U n * U / S + 1

/-- Rigorous true-real lower bound for all steps of the FAST integer
recurrence. This explicitly certifies every repeated rounding error. -/
theorem lower_sound (S L n:ℕ) (hS:0<S) :
  ((lower S L n:ℕ):ℝ)/(S:ℝ) ≤ ((L:ℝ)/(S:ℝ))^n := by
  induction n with
  | zero =>
    simp [lower,show (S:ℝ) ≠ 0 by exact_mod_cast hS.ne']
  | succ n ih =>
    have hp : (0:ℝ) < S := by exact_mod_cast hS
    have hl : 0 ≤ (L:ℝ)/(S:ℝ) := div_nonneg (by positivity) hp.le
    have hf : (((lower S L n * L / S:ℕ):ℝ)) ≤
      (((lower S L n:ℕ):ℝ)*(L:ℝ))/(S:ℝ) := by
      simpa only [Nat.cast_mul] using (Nat.cast_div_le (m:=lower S L n*L) (n:=S) (α:=ℝ))
    calc
      ((lower S L (n+1):ℕ):ℝ)/(S:ℝ) =
        (((lower S L n * L / S:ℕ):ℝ))/(S:ℝ) := rfl
      _ ≤ ((((lower S L n:ℕ):ℝ)*(L:ℝ))/(S:ℝ))/(S:ℝ) :=
        div_le_div_of_nonneg_right hf hp.le
      _ = (((lower S L n:ℕ):ℝ)/(S:ℝ)) * ((L:ℝ)/(S:ℝ)) := by ring
      _ ≤ (((L:ℝ)/(S:ℝ))^n)*((L:ℝ)/(S:ℝ)) :=
        mul_le_mul_of_nonneg_right ih hl
      _ = ((L:ℝ)/(S:ℝ))^(n+1) := by rw [pow_succ]

/-- True-real upper bound for the entire recursively rounded power.
No fixed bit width assumptions, and applies to arbitrarily large n. -/
theorem upper_sound (S U n:ℕ) (hS:0<S) :
  ((U:ℝ)/(S:ℝ))^n ≤ ((upper S U n:ℕ):ℝ)/(S:ℝ) := by
  induction n with
  | zero =>
    simp [upper,show (S:ℝ) ≠ 0 by exact_mod_cast hS.ne']
  | succ n ih =>
    have hp : (0:ℝ)<S := by exact_mod_cast hS
    have hu : 0 ≤ (U:ℝ)/(S:ℝ) := div_nonneg (by positivity) hp.le
    have hd := Nat.lt_mul_div_succ (upper S U n * U) hS
    have hdn : upper S U n * U ≤ S*(upper S U n*U / S+1) := le_of_lt hd
    have hcast : ((upper S U n:ℕ):ℝ)*(U:ℝ) ≤
      ((upper S U n*U/S+1:ℕ):ℝ)*(S:ℝ) := by
      exact_mod_cast (by simpa only [mul_comm] using hdn)
    calc
      ((U:ℝ)/(S:ℝ))^(n+1) = ((U:ℝ)/(S:ℝ))^n*((U:ℝ)/(S:ℝ)) := by rw [pow_succ]
      _ ≤ (((upper S U n:ℕ):ℝ)/(S:ℝ))*((U:ℝ)/(S:ℝ)) :=
        mul_le_mul_of_nonneg_right ih hu
      _ = (((upper S U n:ℕ):ℝ)*(U:ℝ))/((S:ℝ)*(S:ℝ)) := by ring
      _ ≤ (((upper S U n*U/S+1:ℕ):ℝ)*(S:ℝ))/((S:ℝ)*(S:ℝ)) :=
        div_le_div_of_nonneg_right hcast (by positivity)
      _ = ((upper S U (n+1):ℕ):ℝ)/(S:ℝ) := by
        simp only [upper]
        field_simp

/-- Floor division of SIGNED coefficients (including negative terms)
is a mathematically safe lower rational bound, without assuming
the signs of the original Fourier coefficients. -/
theorem signed_floor_sound (a:ℤ) (w d:ℕ) (hd:0<d) :
   (((a*(w:ℤ))/(d:ℤ):ℤ):ℝ) ≤ (a:ℝ)*(w:ℝ)/(d:ℝ) := by
  have hdn : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdpos : (0:ℝ)<d := by exact_mod_cast hd
  have h := Int.ediv_mul_le (a*(w:ℤ)) hdn
  have hh : (((a*(w:ℤ))/(d:ℤ):ℤ):ℝ) * (d:ℝ) ≤ (a:ℝ)*(w:ℝ) := by
    exact_mod_cast h
  exact (le_div_iff₀ hdpos).mpr hh

#print axioms lower_sound
#print axioms upper_sound
#print axioms signed_floor_sound
end BSDKernelFixedPoint
