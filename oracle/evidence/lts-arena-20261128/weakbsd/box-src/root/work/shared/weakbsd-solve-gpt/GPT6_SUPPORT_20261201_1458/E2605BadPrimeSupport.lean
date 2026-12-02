import E2605FourSupport
import Mathlib
/-!
Further exact Fourier coefficient support for actual rank-three E2605:
if 5|n or 521|n, then a_n(E2605)=0. This is proved by the real squarefree
CM quadratic twist identity and mathematically exact Jacobi multiplicativity,
not by a numerical coefficient table. Combined with support n≡1 mod4,
it removes >80% of original 100000 Fourier indices before any costly
integer coefficient audit.
-/
namespace GPT6CM
open FearlessSquarefreeAnalytic GPT6CloseActualEuler GPT6CloseGrid
open Finset
set_option maxHeartbeats 10000000

private theorem chiJ_2605_zero_of_five (n : ℕ) (h5 : 5 ∣ n) :
    (FearlessSquarefreeCoeff.χJ 2605) n = 0 := by
  obtain ⟨m, rfl⟩ := h5
  change jacobiSym (((5:ℕ)*m:ℕ):ℤ) 2605 = 0
  push_cast
  rw [jacobiSym.mul_left]
  have hz : jacobiSym (5:ℤ) 2605 = 0 := by norm_num
  simp [hz]

private theorem chiJ_2605_zero_of_fivehundredtwentyone
    (n : ℕ) (h521 : 521 ∣ n) :
    (FearlessSquarefreeCoeff.χJ 2605) n = 0 := by
  obtain ⟨m, rfl⟩ := h521
  change jacobiSym (((521:ℕ)*m:ℕ):ℤ) 2605 = 0
  push_cast
  rw [jacobiSym.mul_left]
  have hz : jacobiSym (521:ℤ) 2605 = 0 := by norm_num
  simp [hz]

/-- True E2605 Hecke coefficients vanish at EVERY positive index
with bad CM twist prime 5 as a divisor. -/
theorem E2605_LFunction_zero_five_dvd (n : ℕ) (hn : n ≠ 0)
    (h5 : 5 ∣ n) : (W 2605).LFunction n = 0 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605 (by decide)
    FearlessClose2605Final.squarefree_2605 (by decide) n hn
  change (W 2605).LFunction n =
    (FearlessSquarefreeCoeff.χJ 2605) n * E32Q.LFunction n at h
  rw [chiJ_2605_zero_of_five n h5] at h
  simpa using h

/-- Ditto at 521, the second factor of the twist parameter 2605. -/
theorem E2605_LFunction_zero_521_dvd (n : ℕ) (hn : n ≠ 0)
    (h521 : 521 ∣ n) : (W 2605).LFunction n = 0 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605 (by decide)
    FearlessClose2605Final.squarefree_2605 (by decide) n hn
  change (W 2605).LFunction n =
    (FearlessSquarefreeCoeff.χJ 2605) n * E32Q.LFunction n at h
  rw [chiJ_2605_zero_of_fivehundredtwentyone n h521] at h
  simpa using h

/-- Single true coefficient-support criterion used by the sparse checker. -/
def allowableExponent (n : ℕ) : Prop :=
    n % 4 = 1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n

noncomputable instance : DecidablePred allowableExponent := Classical.decPred _

/-- Exact cutoff-filter support of every genuine positive-index coefficient. -/
theorem E2605_LFunction_zero_off_allowableExponent
    (n : ℕ) (hn : n ≠ 0) (hbad : ¬allowableExponent n) :
    (W 2605).LFunction n = 0 := by
  by_cases h4 : n % 4 = 1
  · by_cases h5 : 5 ∣ n
    · exact E2605_LFunction_zero_five_dvd n hn h5
    · have h521 : 521 ∣ n := by
        by_contra hh
        exact hbad ⟨h4,h5,hh⟩
      exact E2605_LFunction_zero_521_dvd n hn h521
  · exact E2605_LFunction_support_one_mod_four n hn h4

private theorem actual_E2605_zero_lowerTerm_off_support
    (n : ℕ) (hn : n ≠ 0) (hbad : ¬allowableExponent n) (c t0 t1 : ℝ) :
    lowerTerm a c t0 t1 n = 0 := by
  have he := E2605_LFunction_zero_off_allowableExponent n hn hbad
  simp [lowerTerm, approx, a, he]

/-- FINITE 100000-INDEX LOWER PANEL REDUCTION, no interval loss:
original actual elliptic sum equals sparse supported sum exactly. -/
theorem E2605_selected_lowerTerm_reduce_to_allowable
    (K : ℕ) (c t0 t1 : ℝ) :
    (∑ n ∈ selected K, lowerTerm a c t0 t1 n) =
      ∑ n ∈ (selected K).filter (fun n => allowableExponent n),
        lowerTerm a c t0 t1 n := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hall : allowableExponent n
  · simp [hall]
  · have hn0 : n ≠ 0 := by
      intro he
      subst n
      simp [selected] at hn
    simp [hall,actual_E2605_zero_lowerTerm_off_support n hn0 hall]

/-- FINITE 100000-INDEX UPPER PANEL REDUCTION with no approximation. -/
theorem E2605_selected_upperTerm_reduce_to_allowable
    (K : ℕ) (c t0 t1 : ℝ) :
    (∑ n ∈ selected K, upperTerm a c t0 t1 n) =
      ∑ n ∈ (selected K).filter (fun n => allowableExponent n),
        upperTerm a c t0 t1 n := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hall : allowableExponent n
  · simp [hall]
  · have hn0 : n ≠ 0 := by
      intro he
      subst n
      simp [selected] at hn
    simp [hall,upperTerm,approx,a,E2605_LFunction_zero_off_allowableExponent n hn0 hall]

#print axioms E2605_LFunction_zero_five_dvd
#print axioms E2605_LFunction_zero_521_dvd
#print axioms E2605_LFunction_zero_off_allowableExponent
#print axioms E2605_selected_lowerTerm_reduce_to_allowable
#print axioms E2605_selected_upperTerm_reduce_to_allowable
end GPT6CM
