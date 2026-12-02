import OnePassCertifiedLedger
import Mathlib
/-!
No huge rational powers in the final 875000 term certificate:
a purely integer comparison proves the rational geometric tail is
smaller than the sound one-pass Fourier prefix lower bound.
The true original q parameter has already been certified between
rational endpoints in peer Lean modules. This is exact mathematics.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 10000000

/-- Integer strict dominance T*(S-U)>2*S*upperPow(K+1) forces a
full, mathematically rigorous strict rational geometric-tail gap.
All integers can be checked using one-pass bounded arithmetic. -/
theorem integer_linear_tail_domination
    (S U K:ℕ) (hS:0<S) (hU:U<S) (T:ℤ)
    (hcheck : 2*(upper S U (K+1):ℤ)*(S:ℤ) < T*((S-U:ℕ):ℤ)) :
  2*((U:ℝ)/(S:ℝ))^(K+1)/(1-(U:ℝ)/(S:ℝ)) < (T:ℝ)/(S:ℝ) := by
  have hSpos : (0:ℝ)<S := by exact_mod_cast hS
  have hgappos : (0:ℝ)<((S-U:ℕ):ℝ) := by
    have hh : (0:ℕ)< S-U := Nat.sub_pos_of_lt hU
    exact_mod_cast hh
  have hqden : (0:ℝ)<1-(U:ℝ)/S := by
    apply sub_pos.mpr
    exact (div_lt_one hSpos).mpr (by exact_mod_cast hU)
  have hupper := upper_sound S U (K+1) hS
  have hbound :
      2*((U:ℝ)/(S:ℝ))^(K+1)/(1-(U:ℝ)/(S:ℝ)) ≤
      2*((upper S U (K+1):ℕ):ℝ)/(S:ℝ)/(1-(U:ℝ)/(S:ℝ)) := by
    apply div_le_div_of_nonneg_right _ hqden.le
    have hmul := mul_le_mul_of_nonneg_left hupper (by norm_num : (0:ℝ)≤2)
    simpa only [mul_div_assoc] using hmul
  have hcast : (2:ℝ)*(upper S U (K+1):ℝ)*(S:ℝ) <
      (T:ℝ)*((S-U:ℕ):ℝ) := by exact_mod_cast hcheck
  have hstrict :
      2*((upper S U (K+1):ℕ):ℝ)/((S-U:ℕ):ℝ) < (T:ℝ)/(S:ℝ) := by
    apply (div_lt_div_iff₀ hgappos hSpos).mpr
    convert hcast using 1 <;> ring
  have hident :
      2*((upper S U (K+1):ℕ):ℝ)/(S:ℝ)/(1-(U:ℝ)/(S:ℝ)) =
      2*((upper S U (K+1):ℕ):ℝ)/((S-U:ℕ):ℝ) := by
    have hs : ((S-U:ℕ):ℝ) = (S:ℝ)-(U:ℝ) := by
      rw [Nat.cast_sub (le_of_lt hU)]
    rw [hs]
    field_simp
  exact lt_of_le_of_lt hbound (by rw [hident]; exact hstrict)

#print axioms integer_linear_tail_domination
end BSDKernelFixedPoint
