import FixedPointPower
import Mathlib
/-!
Full rigorous signed Fourier term and finite prefix bounds from the
linear-time rounded integer power recurrences. The coefficient sign
is arbitrary; no positivity assumption on Fourier coefficients.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 10000000

/-- Integer lower contribution of a single signed Fourier coefficient
at index n, using no real exponent, division or transcendental call. -/
def signedTerm (S L U:ℕ) (a:ℤ) (n:ℕ) : ℤ :=
  a * ((if 0≤a then lower S L n else upper S U n:ℕ):ℤ) / (n:ℤ)

/-- EVERY signed term is conservatively rounded, including negative
a_n, at every index. No numerical assumptions about a_n. -/
theorem signedTerm_sound (S L U n:ℕ) (hS:0<S) (hn:0<n) (a:ℤ) :
  ((signedTerm S L U a n:ℤ):ℝ)/(S:ℝ) ≤
    (a:ℝ)*(if 0≤a then ((L:ℝ)/(S:ℝ))^n
      else ((U:ℝ)/(S:ℝ))^n)/(n:ℝ) := by
  have hp : (0:ℝ)<S := by exact_mod_cast hS
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  by_cases ha:0≤a
  · have haR : (0:ℝ)≤a := by exact_mod_cast ha
    have hl := lower_sound S L n hS
    have hmul := mul_le_mul_of_nonneg_left hl haR
    have hfloor := signed_floor_sound a (lower S L n) n hn
    unfold signedTerm
    rw [if_pos ha]
    calc
      (((a*(lower S L n:ℤ)/(n:ℤ):ℤ):ℝ))/(S:ℝ) ≤
         ((a:ℝ)*(lower S L n:ℝ)/(n:ℝ))/(S:ℝ) :=
        div_le_div_of_nonneg_right hfloor hp.le
      _ = ((a:ℝ)*((lower S L n:ℝ)/(S:ℝ)))/(n:ℝ) := by ring
      _ ≤ ((a:ℝ)*(((L:ℝ)/(S:ℝ))^n))/(n:ℝ) :=
        div_le_div_of_nonneg_right hmul hnR.le
      _ = (a:ℝ)*(if 0≤a then ((L:ℝ)/(S:ℝ))^n
             else ((U:ℝ)/(S:ℝ))^n)/(n:ℝ) := by rw [if_pos ha]
  · have haR : (a:ℝ)≤0 := by exact_mod_cast (le_of_not_ge ha)
    have hu := upper_sound S U n hS
    have hmul := mul_le_mul_of_nonpos_left hu haR
    have hfloor := signed_floor_sound a (upper S U n) n hn
    unfold signedTerm
    rw [if_neg ha]
    calc
      (((a*(upper S U n:ℤ)/(n:ℤ):ℤ):ℝ))/(S:ℝ) ≤
         ((a:ℝ)*(upper S U n:ℝ)/(n:ℝ))/(S:ℝ) :=
        div_le_div_of_nonneg_right hfloor hp.le
      _ = ((a:ℝ)*((upper S U n:ℝ)/(S:ℝ)))/(n:ℝ) := by ring
      _ ≤ ((a:ℝ)*(((U:ℝ)/(S:ℝ))^n))/(n:ℝ) :=
        div_le_div_of_nonneg_right hmul hnR.le
      _ = (a:ℝ)*(if 0≤a then ((L:ℝ)/(S:ℝ))^n
             else ((U:ℝ)/(S:ℝ))^n)/(n:ℝ) := by rw [if_neg ha]

/-- A finite signed integer witness from the authentic coefficient
sequence is a true lower bound for the full rational finite prefix.
This is the kernel bridge for chunked certificate checking. -/
theorem signedFinitePrefix_sound (S L U K:ℕ) (hS:0<S) (a:ℕ→ℤ) :
  (((∑ k∈Finset.range K, signedTerm S L U (a (k+1)) (k+1):ℤ):ℝ))/(S:ℝ) ≤
  ∑ k∈Finset.range K,
    (a (k+1):ℝ)*(if 0≤a (k+1) then ((L:ℝ)/(S:ℝ))^(k+1)
       else ((U:ℝ)/(S:ℝ))^(k+1))/((k+1:ℕ):ℝ) := by
  have hsum := Finset.sum_le_sum (s:=Finset.range K)
      (f:=fun k:ℕ => ((signedTerm S L U (a (k+1)) (k+1):ℤ):ℝ)/(S:ℝ))
      (g:=fun k:ℕ => (a (k+1):ℝ)*(if 0≤a (k+1) then ((L:ℝ)/(S:ℝ))^(k+1)
       else ((U:ℝ)/(S:ℝ))^(k+1))/((k+1:ℕ):ℝ))
      (by intro k hk; exact signedTerm_sound S L U (k+1) hS (by omega) (a (k+1)))
  simpa only [Finset.sum_div,Int.cast_sum] using hsum

#print axioms signedTerm_sound
#print axioms signedFinitePrefix_sound
end BSDKernelFixedPoint
