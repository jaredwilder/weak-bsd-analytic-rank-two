import Mathlib
/-!
Lean-clean mathematical core of the rational interval proof used for E2605:
for any finite set of signed Fourier coefficients, the heat exponential sum
has rigorous monotone endpoint lower and upper bounds on a real interval.
The large numerical rational arithmetic and infinite tail are separate goals.
-/
namespace GPT6CloseGrid

noncomputable def approx (a : ℕ → ℤ) (c t : ℝ) (n : ℕ) : ℝ :=
  (a n : ℝ) * Real.exp (-(c * (n : ℝ)) * t)

noncomputable def lowerTerm (a : ℕ → ℤ) (c t0 t1 : ℝ) (n : ℕ) : ℝ :=
  if 0 ≤ a n then approx a c t1 n else approx a c t0 n

noncomputable def upperTerm (a : ℕ → ℤ) (c t0 t1 : ℝ) (n : ℕ) : ℝ :=
  if 0 ≤ a n then approx a c t0 n else approx a c t1 n

theorem lower_upper_per_term
    (a : ℕ → ℤ) (c t0 t t1 : ℝ)
    (hc : 0 ≤ c) (h0 : t0 ≤ t) (h1 : t ≤ t1) (n : ℕ) :
    lowerTerm a c t0 t1 n ≤ approx a c t n ∧
      approx a c t n ≤ upperTerm a c t0 t1 n := by
  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcoef : -(c * (n : ℝ)) ≤ 0 := neg_nonpos.mpr (mul_nonneg hc hnn)
  have he1 : Real.exp (-(c * (n : ℝ)) * t1) ≤
      Real.exp (-(c * (n : ℝ)) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1 hcoef)
  have he0 : Real.exp (-(c * (n : ℝ)) * t) ≤
      Real.exp (-(c * (n : ℝ)) * t0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h0 hcoef)
  by_cases ha : 0 ≤ a n
  · have hac : (0 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha
    constructor
    · simpa only [lowerTerm, if_pos ha, approx] using
        mul_le_mul_of_nonneg_left he1 hac
    · simpa only [upperTerm, if_pos ha, approx] using
        mul_le_mul_of_nonneg_left he0 hac
  · have hac : (a n : ℝ) ≤ 0 := by
      exact_mod_cast le_of_lt (lt_of_not_ge ha)
    constructor
    · simpa only [lowerTerm, if_neg ha, approx] using
        mul_le_mul_of_nonpos_left he0 hac
    · simpa only [upperTerm, if_neg ha, approx] using
        mul_le_mul_of_nonpos_left he1 hac

theorem finite_signed_heat_enclosure
    (a : ℕ → ℤ) (S : Finset ℕ) (c t0 t t1 : ℝ)
    (hc : 0 ≤ c) (h0 : t0 ≤ t) (h1 : t ≤ t1) :
    (∑ n ∈ S, lowerTerm a c t0 t1 n) ≤
      (∑ n ∈ S, approx a c t n) ∧
    (∑ n ∈ S, approx a c t n) ≤
      (∑ n ∈ S, upperTerm a c t0 t1 n) := by
  constructor
  · exact Finset.sum_le_sum (fun n hn => (lower_upper_per_term a c t0 t t1 hc h0 h1 n).1)
  · exact Finset.sum_le_sum (fun n hn => (lower_upper_per_term a c t0 t t1 hc h0 h1 n).2)

#print axioms lower_upper_per_term
#print axioms finite_signed_heat_enclosure
end GPT6CloseGrid

namespace GPT6CloseGrid

noncomputable def lowerWeighted (lo w0 w1 : ℝ) : ℝ :=
  if 0 ≤ lo then lo * w0 else lo * w1

noncomputable def upperWeighted (hi w0 w1 : ℝ) : ℝ :=
  if 0 ≤ hi then hi * w1 else hi * w0

theorem signed_weighted_interval
    (lo v hi w0 w w1 : ℝ)
    (hl : lo ≤ v) (hu : v ≤ hi)
    (hw0 : 0 ≤ w0) (hw1 : w0 ≤ w) (hw2 : w ≤ w1) :
    lowerWeighted lo w0 w1 ≤ v * w ∧
      v * w ≤ upperWeighted hi w0 w1 := by
  have hw : 0 ≤ w := le_trans hw0 hw1
  have h0 := mul_le_mul_of_nonneg_right hl hw
  have h1 := mul_le_mul_of_nonneg_right hu hw
  constructor
  · unfold lowerWeighted
    split_ifs with h
    · exact (mul_le_mul_of_nonneg_left hw1 h).trans h0
    · have hneg : lo ≤ 0 := le_of_lt (lt_of_not_ge h)
      exact (mul_le_mul_of_nonpos_left hw2 hneg).trans h0
  · unfold upperWeighted
    split_ifs with h
    · exact h1.trans (mul_le_mul_of_nonneg_left hw2 h)
    · have hneg : hi ≤ 0 := le_of_lt (lt_of_not_ge h)
      exact h1.trans (mul_le_mul_of_nonpos_left hw1 hneg)

theorem log_cube_mono_on_interval
    (t0 t t1 : ℝ) (ht0 : 1 ≤ t0)
    (h0 : t0 ≤ t) (h1 : t ≤ t1) :
    0 ≤ Real.log t0 ^ 3 ∧
      Real.log t0 ^ 3 ≤ Real.log t ^ 3 ∧
      Real.log t ^ 3 ≤ Real.log t1 ^ 3 := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos (le_trans ht0 h0)
  have ht0pos : 0 < t0 := lt_of_lt_of_le one_pos ht0
  have hlog0 : 0 ≤ Real.log t0 := Real.log_nonneg ht0
  have hlog1 : Real.log t0 ≤ Real.log t := Real.log_le_log ht0pos h0
  have hlog2 : Real.log t ≤ Real.log t1 := Real.log_le_log htpos h1
  have hlogt : 0 ≤ Real.log t := le_trans hlog0 hlog1
  constructor
  · positivity
  constructor
  · gcongr
  · gcongr

theorem finite_heat_weighted_enclosure
    (a : ℕ → ℤ) (S : Finset ℕ) (c t0 t t1 : ℝ)
    (hc : 0 ≤ c) (ht0 : 1 ≤ t0)
    (h0 : t0 ≤ t) (h1 : t ≤ t1) :
    lowerWeighted (∑ n ∈ S, lowerTerm a c t0 t1 n)
        (Real.log t0 ^ 3) (Real.log t1 ^ 3) ≤
        (∑ n ∈ S, approx a c t n) * Real.log t ^ 3 ∧
    (∑ n ∈ S, approx a c t n) * Real.log t ^ 3 ≤
      upperWeighted (∑ n ∈ S, upperTerm a c t0 t1 n)
        (Real.log t0 ^ 3) (Real.log t1 ^ 3) := by
  obtain ⟨hl,hu⟩ := finite_signed_heat_enclosure a S c t0 t t1 hc h0 h1
  obtain ⟨hw0,hw1,hw2⟩ := log_cube_mono_on_interval t0 t t1 ht0 h0 h1
  exact signed_weighted_interval _ _ _ _ _ _ hl hu hw0 hw1 hw2

#print axioms signed_weighted_interval
#print axioms log_cube_mono_on_interval
#print axioms finite_heat_weighted_enclosure
end GPT6CloseGrid
