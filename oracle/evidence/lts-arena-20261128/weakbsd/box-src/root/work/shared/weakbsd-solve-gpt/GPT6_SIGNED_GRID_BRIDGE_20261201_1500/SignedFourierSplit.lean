import GapEncoding
import GridBounds
import ActualEulerTail
/-!
Correct mathematical identification of signed lower endpoint sums with
positive and negative Fourier polynomials, at the TRUE exponential
q(c,t)=exp(-ct). This is the exact bridge needed to connect the two
outward-rounded sparse Horner computations to the 617 E2605 grid panels.
-/
namespace GPT6SignedBridge
open GPT6CloseGrid GPT6FixedPoint GPT6CloseActualEuler
open Finset

noncomputable def posPart (a : ℕ → ℤ) (n : ℕ) : ℝ :=
  if 0 ≤ a n then (a n : ℝ) else 0
noncomputable def negPart (a : ℕ → ℤ) (n : ℕ) : ℝ :=
  if 0 ≤ a n then 0 else -(a n : ℝ)

theorem posPart_nonneg (a : ℕ → ℤ) (n : ℕ) :
    0 ≤ posPart a n := by
  unfold posPart
  split_ifs with h
  · exact_mod_cast h
  · exact le_refl _

theorem negPart_nonneg (a : ℕ → ℤ) (n : ℕ) :
    0 ≤ negPart a n := by
  unfold negPart
  split_ifs with h
  · exact le_refl _
  · have hh : a n ≤ 0 := le_of_lt (lt_of_not_ge h)
    have hhr : (a n : ℝ) ≤ 0 := by exact_mod_cast hh
    linarith

theorem exp_fourier_power (c t : ℝ) (n : ℕ) :
    Real.exp (-(c * (n:ℝ)) * t) =
       (FearlessSeriesBracket.q c t)^n := by
  unfold FearlessSeriesBracket.q
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem signed_lowerTerm_as_positive_minus_negative
    (a : ℕ → ℤ) (c t0 t1 : ℝ) (n : ℕ) :
    lowerTerm a c t0 t1 n =
      posPart a n * (FearlessSeriesBracket.q c t1)^n -
        negPart a n * (FearlessSeriesBracket.q c t0)^n := by
  by_cases h : 0 ≤ a n
  · simp only [lowerTerm, if_pos h, posPart, negPart, approx]
    rw [exp_fourier_power]
    simp
  · simp only [lowerTerm, if_neg h, posPart, negPart, approx]
    rw [exp_fourier_power]
    ring

theorem signed_lowerSum_as_two_nonnegative_polynomials
    (a : ℕ → ℤ) (T : Finset ℕ) (c t0 t1 : ℝ) :
    (∑ n ∈ T, lowerTerm a c t0 t1 n) =
      (∑ n ∈ T, posPart a n * (FearlessSeriesBracket.q c t1)^n) -
        (∑ n ∈ T, negPart a n * (FearlessSeriesBracket.q c t0)^n) := by
  simp_rw [signed_lowerTerm_as_positive_minus_negative]
  rw [Finset.sum_sub_distrib]

#print axioms posPart_nonneg
#print axioms negPart_nonneg
#print axioms exp_fourier_power
#print axioms signed_lowerTerm_as_positive_minus_negative
#print axioms signed_lowerSum_as_two_nonnegative_polynomials
end GPT6SignedBridge
