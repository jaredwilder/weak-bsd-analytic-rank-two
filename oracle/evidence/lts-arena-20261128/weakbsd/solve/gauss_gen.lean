import Mathlib

open ZMod

/-- THE SYMBOLIC DUAL CHARACTER SUM, any odd prime p and any additive character ψ of ZMod p: for the quadratic
    character χ, Σ_a χ(a)·ψ(a·b) = χ(b)·g(χ,ψ) for EVERY b (including b = 0). This is the identity the E_5 pair proved
    by 400 residue certificates mod 20; symbolically it holds for every modulus p at once - the engine of the
    theta-block functional equation for the whole congruent family y² = x³ - n²x. -/
theorem quad_twisted_sum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ) (b : ZMod p) :
    ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * ψ (a * b) =
      (quadraticChar (ZMod p) b : ℂ) * gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ := by
  set χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero, Int.cast_zero, zero_mul]
    have hne : quadraticChar (ZMod p) ≠ 1 := quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp)
    have h := MulChar.sum_eq_zero_of_ne_one (χ := quadraticChar (ZMod p)) hne
    exact_mod_cast h
  · have hu : IsUnit b := Ne.isUnit hb
    have hg := gaussSum_mulShift χ ψ hu.unit
    -- gaussSum χ (mulShift ψ b) = χ⁻¹ b * gaussSum χ ψ; for a quadratic character χ⁻¹ = χ
    have hlhs : gaussSum χ (AddChar.mulShift ψ b) = ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * ψ (a * b) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hχ, AddChar.mulShift_apply, mul_comm]
    rw [← hlhs]
    have hg' : (quadraticChar (ZMod p) b : ℂ) * gaussSum χ (AddChar.mulShift ψ b) = gaussSum χ ψ := by
      simpa [hχ] using hg
    have hsq : (quadraticChar (ZMod p) b : ℂ) * (quadraticChar (ZMod p) b : ℂ) = 1 := by
      have := quadraticChar_sq_one hb
      rw [sq] at this; exact_mod_cast this
    calc gaussSum χ (AddChar.mulShift ψ b)
        = ((quadraticChar (ZMod p) b : ℂ) * (quadraticChar (ZMod p) b : ℂ)) * gaussSum χ (AddChar.mulShift ψ b) := by
          rw [hsq, one_mul]
      _ = (quadraticChar (ZMod p) b : ℂ) * gaussSum χ ψ := by rw [mul_assoc, hg']

#print axioms quad_twisted_sum
