import Mathlib
/-! Exact rational sign certificates for the first 64 coefficients of 990b1.
Coefficient provenance: independent point counts, conductor/model from LMFDB.
Analytic tail hypothesis is stated, not silently assumed. -/
namespace Fearless990
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def coeffs : List ℤ :=
  [1,-1,0,1,1,0,-4,-1,0,-1,-1,0,-4,4,0,1,6,0,2,1,0,1,6,0,1,4,0,-4,6,0,8,-1,
   0,-6,-4,0,2,-2,0,-1,6,0,-10,-1,0,-6,6,0,9,-1,0,-4,-6,0,-1,4,0,-6,0,0,8,-8,0,1]

def qPartial (q : ℚ) : ℚ := coeffs.foldr (fun a z => (z + a) * q) 0

def tailBound (q : ℚ) : ℚ :=
  q^65 * (65^2/(1-q) + 2*65*q/(1-q)^2 + q*(1+q)/(1-q)^3)

theorem left_certificate : tailBound (3/4) < qPartial (3/4) := by norm_num [tailBound, qPartial, coeffs, List.foldr]
theorem right_certificate : qPartial (4/5) < -tailBound (4/5) := by norm_num [tailBound, qPartial, coeffs, List.foldr]

theorem signs_of_bounded_tails (f : ℚ → ℚ)
    (hleft : |f (3/4) - qPartial (3/4)| ≤ tailBound (3/4))
    (hright : |f (4/5) - qPartial (4/5)| ≤ tailBound (4/5)) :
    0 < f (3/4) ∧ f (4/5) < 0 := by
  have hl := (abs_le.mp hleft).1
  have hr := (abs_le.mp hright).2
  exact ⟨by linarith [left_certificate], by linarith [right_certificate]⟩

#print axioms left_certificate
#print axioms right_certificate
#print axioms signs_of_bounded_tails
end Fearless990
