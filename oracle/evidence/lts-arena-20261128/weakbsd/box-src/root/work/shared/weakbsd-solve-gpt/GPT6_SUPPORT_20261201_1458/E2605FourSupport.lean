import FearlessSquarefreeCoeff
import FearlessClose2605Final
import GridBounds
import ActualEulerTail
import Mathlib
/-!
True all-index Fourier coefficient support for E2605:
  a_n(E2605) = 0 unless n == 1 mod 4 (for n >=1).
This reduces every original 100000-term signed Fourier certificate to
25000 permitted exponents without approximation, sign, or prime assumptions.
Proved from the actual CM Gaussian lattice formula for E32 and the
actual squarefree quadratic twist coefficient theorem.
-/
namespace GPT6CM
open FearlessSquarefreeAnalytic GPT6CloseActualEuler GPT6CloseGrid
open Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem odd_even_sq_mod4 (a b : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    (a^2+b^2)%4=1 := by
  have hax : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hbx : b % 4 = 0 ∨ b % 4 = 2 := by omega
  have hmod : (a^2+b^2)%4 = ((a%4)^2+(b%4)^2)%4 := by
    simp [Int.add_emod, pow_two, Int.mul_emod]
  rw [hmod]
  rcases hax with hax|hax <;> rcases hbx with hbx|hbx <;> simp [hax,hbx]

/-- Genuine CM Hecke coefficient vanishes unless n is one mod four. -/
theorem E32_hc_zero_off_one_mod_four (n : ℕ) (hn : n % 4 ≠ 1) :
    hc n = 0 := by
  unfold hc
  apply Finset.sum_eq_zero
  intro ab hab
  obtain ⟨_,hsq,ha,hb,_⟩ := Finset.mem_filter.mp hab
  have hh : ((n:ℤ) % 4) = 1 := by
    rw [← hsq]
    exact odd_even_sq_mod4 ab.1 ab.2 ha hb
  have hnat : n % 4 = 1 := by exact_mod_cast hh
  exact False.elim (hn hnat)

/-- The CM support theorem holds for EVERY squarefree twist parameter
d ≡ 1 mod four with 3 ∤ d, not just E2605. This is an infinite actual
elliptic family statement, proved via the universal twisted LFunction
coefficient identity. -/
theorem squarefree_congruent_family_support_mod_four
    (d m : ℕ) (hd4 : d % 4 = 1) (hdSq : Squarefree d)
    (hd3 : ¬3 ∣ d) (hm : m ≠ 0) (hres : m % 4 ≠ 1) :
    (FearlessSquarefreeCoeff.EnQ d).LFunction m = 0 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree
    d hd4 hdSq hd3 m hm
  rw [E32_LFunction_eq_hc, E32_hc_zero_off_one_mod_four m hres] at h
  simpa using h

/-- All positive-index L-function coefficients of the ACTUAL E2605
are zero outside residue class 1 modulo 4. No finite cutoff. -/
theorem E2605_LFunction_support_one_mod_four (n : ℕ) (hn : n ≠ 0)
    (hres : n % 4 ≠ 1) :
    (W 2605).LFunction n = 0 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605 (by decide)
    FearlessClose2605Final.squarefree_2605 (by decide) n hn
  change (W 2605).LFunction n =
    (FearlessSquarefreeCoeff.χJ 2605) n * E32Q.LFunction n at h
  rw [E32_LFunction_eq_hc, E32_hc_zero_off_one_mod_four n hres] at h
  simpa using h

/-- Exact support of the real Fourier terms at every positive index. -/
theorem actual_E2605_zero_approx_off_one_mod_four
    (n : ℕ) (hn : n ≠ 0) (hres : n % 4 ≠ 1) (c t : ℝ) :
    approx (a) c t n = 0 := by
  simp [approx, a, E2605_LFunction_support_one_mod_four n hn hres]

/-- Exact support of LOWER endpoint signed Fourier terms. -/
theorem actual_E2605_zero_lowerTerm_off_one_mod_four
    (n : ℕ) (hn : n ≠ 0) (hres : n % 4 ≠ 1) (c t0 t1 : ℝ) :
    lowerTerm a c t0 t1 n = 0 := by
  simp [lowerTerm, actual_E2605_zero_approx_off_one_mod_four n hn hres]

/-- Exact support of UPPER endpoint signed Fourier terms. -/
theorem actual_E2605_zero_upperTerm_off_one_mod_four
    (n : ℕ) (hn : n ≠ 0) (hres : n % 4 ≠ 1) (c t0 t1 : ℝ) :
    upperTerm a c t0 t1 n = 0 := by
  simp [upperTerm, actual_E2605_zero_approx_off_one_mod_four n hn hres]

/-- In a genuine 100000-term Fourier cutoff, only the 25000 residue-class-1
indices contribute. This identity is for the ORIGINAL actual LFunction,
not its Python table, for every real time and scale. -/
theorem E2605_selected_lowerTerm_reduce_to_mod_four
    (K : ℕ) (c t0 t1 : ℝ) :
    (∑ n ∈ selected K, lowerTerm a c t0 t1 n) =
      ∑ n ∈ (selected K).filter (fun n => n % 4 = 1),
        lowerTerm a c t0 t1 n := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hres : n % 4 = 1
  · simp [hres]
  · have hn0 : n ≠ 0 := by
      intro he
      subst n
      simp [selected] at hn
    simp [hres,actual_E2605_zero_lowerTerm_off_one_mod_four n hn0 hres]

theorem E2605_selected_upperTerm_reduce_to_mod_four
    (K : ℕ) (c t0 t1 : ℝ) :
    (∑ n ∈ selected K, upperTerm a c t0 t1 n) =
      ∑ n ∈ (selected K).filter (fun n => n % 4 = 1),
        upperTerm a c t0 t1 n := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hres : n % 4 = 1
  · simp [hres]
  · have hn0 : n ≠ 0 := by
      intro he
      subst n
      simp [selected] at hn
    simp [hres,actual_E2605_zero_upperTerm_off_one_mod_four n hn0 hres]

#print axioms E32_hc_zero_off_one_mod_four
#print axioms squarefree_congruent_family_support_mod_four
#print axioms E2605_LFunction_support_one_mod_four
#print axioms E2605_selected_lowerTerm_reduce_to_mod_four
#print axioms E2605_selected_upperTerm_reduce_to_mod_four
end GPT6CM
