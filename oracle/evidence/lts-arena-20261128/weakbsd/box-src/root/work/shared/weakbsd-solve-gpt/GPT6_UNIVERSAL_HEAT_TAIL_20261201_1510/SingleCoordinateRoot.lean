import E13D
import Mathlib
/-!
SOLVE campaign: a computational square-root certificate for the
Gaussian integer norm-form x²+y²=n, reducing TWO-DIMENSIONAL
sqrt(n)×sqrt(n) enumeration to ONE-DIMENSIONAL sqrt(n).
This is an exact mathematical identity, independent of BSD.
-/
namespace GPT6FastE2605
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def rootAt (n : ℕ) (x : ℤ) : ℤ :=
  ((Nat.sqrt (((n:ℤ) - x^2).toNat) : ℕ) : ℤ)

/-- Every integer square root of n-x² is exactly one of the
two computed candidate signs. No classical search or axioms. -/
theorem roots_have_only_two_signs (n : ℕ) (x y : ℤ)
    (hy : x^2+y^2=(n:ℤ)) :
    y=rootAt n x ∨ y=-(rootAt n x) := by
  let z : ℤ := (n:ℤ)-x^2
  have hz : y^2 = z := by dsimp [z]; linarith
  have hzpos : 0 ≤ z := by rw [←hz]; positivity
  have hzNat : z.toNat = y.natAbs^2 := by
    have hcast : ((z.toNat:ℕ):ℤ) = ((y.natAbs^2:ℕ):ℤ) := by
      calc
        ((z.toNat:ℕ):ℤ) = z := Int.toNat_of_nonneg hzpos
        _ = y^2 := hz.symm
        _ = (y.natAbs:ℤ)^2 := (Int.natAbs_sq y).symm
        _ = ((y.natAbs^2:ℕ):ℤ) := by push_cast; rfl
    exact_mod_cast hcast
  have hroot : Nat.sqrt z.toNat = y.natAbs := by
    rw [hzNat,Nat.sqrt_eq']
  obtain hpos | hneg := Int.natAbs_eq y
  · left
    simpa [rootAt, z, hroot] using hpos
  · right
    simpa [rootAt,z,hroot] using hneg

/-- If the fast root is an exact square, its two signs genuinely
solve the original Gaussian norm equation. -/
theorem root_candidate_sound
    (n : ℕ) (x : ℤ)
    (h : x^2+(rootAt n x)^2=(n:ℤ)) :
    x^2+(-(rootAt n x))^2=(n:ℤ) := by
  nlinarith

#print axioms roots_have_only_two_signs
#print axioms root_candidate_sound
end GPT6FastE2605
