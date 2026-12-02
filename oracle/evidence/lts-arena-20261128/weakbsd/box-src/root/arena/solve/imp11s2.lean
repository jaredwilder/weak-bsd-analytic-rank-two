import Mathlib

/-! /solve run 2 step 11 (/impossible) shot: the 32a inputs for the assembled a_p chain.
y² = x³ - x has Δ = 64 = 2⁶, so it has a unit discriminant at every odd prime (good reduction
away from 2); and its point count mod 5 is 7 affine points (jspace5), i.e. #Point = 8. -/

def E32 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

theorem E32_Δ : E32.Δ = 64 := by
  simp [E32, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem E32_Δ_not_dvd (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) : ¬ (p : ℤ) ∣ 64 := by
  intro h
  have h2 : (p : ℤ) ∣ 2 ^ 6 := by simpa using h
  have := Int.Prime.dvd_pow' hp h2
  have : p ∣ 2 := by exact_mod_cast this
  exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
