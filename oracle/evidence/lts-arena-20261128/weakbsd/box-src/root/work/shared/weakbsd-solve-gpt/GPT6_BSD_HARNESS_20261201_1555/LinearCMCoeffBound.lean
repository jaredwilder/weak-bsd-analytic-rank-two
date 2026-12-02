import E2605FastOneDimAllCoefficients
import Mathlib
/-!
SOLVE campaign: kernel proof of a LINEAR rather than quadratic
bound for all ACTUAL rank-three E2605 Fourier coefficients.
The one-coordinate Gaussian CM evaluator has only 2 integer
square-root candidates for each x; each candidate contribution
has abs at most sqrt(n), and there are only 2sqrt(n)+1 x values.
The real theorem then feeds a much shorter Fourier tail.
No GZK, no analytic-rank premise, no numerical data.
-/
namespace GPT6FastHarness
open Finset GPT6FastE2605
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private def boundedTerm (n m : ℕ) (x : ℤ) : ℤ :=
  let y := GPT6FastE2605.rootAt n x
  (if y ∈ Finset.Icc (-(m:ℤ)) m then
     GPT6FastE2605.cmPointContribution n x y else 0) +
  (if y ≠ 0 ∧ -y ∈ Finset.Icc (-(m:ℤ)) m then
     GPT6FastE2605.cmPointContribution n x (-y) else 0)

private theorem abs_point_le_m
    (n m : ℕ) (x y : ℤ)
    (hx : x ∈ Finset.Icc (-(m:ℤ)) m) :
    |GPT6FastE2605.cmPointContribution n x y| ≤ (m:ℤ) := by
  have hxlo : -(m:ℤ) ≤ x := (Finset.mem_Icc.mp hx).1
  have hxhi : x ≤ (m:ℤ) := (Finset.mem_Icc.mp hx).2
  have hAbs : |x| ≤ (m:ℤ) := abs_le.mpr ⟨hxlo,hxhi⟩
  unfold GPT6FastE2605.cmPointContribution
  split_ifs with h
  · exact hAbs
  · simp

private theorem abs_boundedTerm_le_two_m
    (n m : ℕ) (x : ℤ)
    (hx : x ∈ Finset.Icc (-(m:ℤ)) m) :
    |boundedTerm n m x| ≤ 2*(m:ℤ) := by
  have hleft : |(if GPT6FastE2605.rootAt n x ∈
            Finset.Icc (-(m:ℤ)) m then
            GPT6FastE2605.cmPointContribution n x
            (GPT6FastE2605.rootAt n x) else 0)| ≤ (m:ℤ) := by
    split_ifs with h
    · exact abs_point_le_m n m x (GPT6FastE2605.rootAt n x) hx
    · simp
  have hright : |(if GPT6FastE2605.rootAt n x ≠ 0 ∧
              -(GPT6FastE2605.rootAt n x) ∈
              Finset.Icc (-(m:ℤ)) m then
          GPT6FastE2605.cmPointContribution n x
             (-(GPT6FastE2605.rootAt n x)) else 0)| ≤ (m:ℤ) := by
    split_ifs with h
    · exact abs_point_le_m n m x (-(GPT6FastE2605.rootAt n x)) hx
    · simp
  unfold boundedTerm
  exact (abs_add_le ..).trans (by linarith)

theorem one_dimensional_CM_absolute_bound
    (n m : ℕ) :
    |GPT6FastE2605.hcOneDim n m| ≤
        (2*(m:ℤ)+1)*(2*(m:ℤ)) := by
  have hrepresentation : GPT6FastE2605.hcOneDim n m =
      ∑ x ∈ Finset.Icc (-(m:ℤ)) m, boundedTerm n m x := rfl
  rw [hrepresentation]
  calc
    |∑ x ∈ Finset.Icc (-(m:ℤ)) m, boundedTerm n m x|
      ≤ ∑ x ∈ Finset.Icc (-(m:ℤ)) m, |boundedTerm n m x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Finset.Icc (-(m:ℤ)) m, (2*(m:ℤ)) :=
          Finset.sum_le_sum (fun x hx => abs_boundedTerm_le_two_m n m x hx)
    _ = (2*(m:ℤ)+1)*(2*(m:ℤ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
      have hnonneg : (0:ℤ) ≤ (m:ℤ)+1-(-(m:ℤ)) := by omega
      rw [show (((m:ℤ)+1-(-(m:ℤ))).toNat:ℤ) =
          2*(m:ℤ)+1 from by rw [Int.toNat_of_nonneg hnonneg]; ring]

theorem actual_E2605_LFunction_linear_bound
    (n : ℕ) (hn : n ≠ 0) :
    |(FearlessSquarefreeAnalytic.W 2605).LFunction n| ≤
      6*(n:ℤ) := by
  have hh := GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate n hn
  rw [hh]
  unfold GPT6FastE2605.fastE2605Coeff1D
  have hc : |(FearlessSquarefreeCoeff.χJ 2605) n| ≤ (1:ℤ) := by
    change |jacobiSym (n:ℤ) 2605| ≤ (1:ℤ)
    rcases jacobiSym.trichotomy (n:ℤ) 2605 with h|h|h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hm := one_dimensional_CM_absolute_bound n (Nat.sqrt n)
  have hsquare : ((Nat.sqrt n:ℤ))^2 ≤ (n:ℤ) := by
    exact_mod_cast Nat.sqrt_le' n
  have hlin : (Nat.sqrt n:ℤ) ≤ (n:ℤ) := by
    exact_mod_cast Nat.sqrt_le_self n
  have hroot : 0 ≤ (Nat.sqrt n:ℤ) := by positivity
  have hsize : (2*(Nat.sqrt n:ℤ)+1)*(2*(Nat.sqrt n:ℤ)) ≤
       6*(n:ℤ) := by nlinarith
  have hbound : |GPT6FastE2605.hcOneDimSqrt n| ≤ 6*(n:ℤ) := by
    unfold GPT6FastE2605.hcOneDimSqrt
    exact hm.trans hsize
  rw [abs_mul]
  have hnonneg : 0 ≤ |GPT6FastE2605.hcOneDimSqrt n| := abs_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hnonneg]

#print axioms one_dimensional_CM_absolute_bound
#print axioms actual_E2605_LFunction_linear_bound
end GPT6FastHarness
