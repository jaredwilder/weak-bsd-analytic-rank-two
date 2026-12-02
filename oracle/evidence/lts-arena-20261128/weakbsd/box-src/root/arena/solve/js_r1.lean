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

/- /solve#3 step 15 /jspace: the frame break. The 2-D Gauss sum of chi(x²+y²) is NOT a new object: with t² = -1
(p ≡ 1 mod 4) the substitution x = (u+v)/2, y = t(v-u)/2 turns x²+y² into u·v, and the sum factors into two
quad_twisted_sum's. Numerically: 2404/2404 (a,b) at p = 5, 13, 29, 37 (jspace_gauss_check.py). -/
theorem norm_form_gauss (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ψ : AddChar (ZMod p) ℂ) (a b : ZMod p) :
    ∑ x : ZMod p, ∑ y : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + y ^ 2) : ℂ) * ψ (a * x + b * y) =
      (quadraticChar (ZMod p) (a ^ 2 + b ^ 2) : ℂ) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨t, ht⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, 2 * c = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun uv => (c * (uv.1 + uv.2), c * t * (uv.2 - uv.1))
      invFun := fun xy => (xy.1 + t * xy.2, xy.1 - t * xy.2)
      left_inv := fun uv => Prod.ext
        (by dsimp only; linear_combination uv.1 * hc - c * (uv.2 - uv.1) * ht)
        (by dsimp only; linear_combination uv.2 * hc + c * (uv.2 - uv.1) * ht)
      right_inv := fun xy => Prod.ext
        (by dsimp only; linear_combination xy.1 * hc)
        (by dsimp only; linear_combination xy.2 * hc + 2 * c * xy.2 * ht) }
  have key : ∀ u v : ZMod p,
      (quadraticChar (ZMod p) ((c * (u + v)) ^ 2 + (c * t * (v - u)) ^ 2) : ℂ) *
        ψ (a * (c * (u + v)) + b * (c * t * (v - u))) =
      ((quadraticChar (ZMod p) u : ℂ) * ψ (u * (c * (a - b * t)))) *
        ((quadraticChar (ZMod p) v : ℂ) * ψ (v * (c * (a + b * t)))) := by
    intro u v
    have hq : (c * (u + v)) ^ 2 + (c * t * (v - u)) ^ 2 = u * v := by
      linear_combination (2 * c + 1) * u * v * hc - c ^ 2 * (v - u) ^ 2 * ht
    have hl : a * (c * (u + v)) + b * (c * t * (v - u)) = u * (c * (a - b * t)) + v * (c * (a + b * t)) := by ring
    rw [hq, hl, map_mul, AddChar.map_add_eq_mul]
    push_cast
    ring
  rw [← Fintype.sum_prod_type', ← e.sum_comp, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, key]
  rw [← Finset.sum_mul_sum, quad_twisted_sum p hp2 ψ, quad_twisted_sum p hp2 ψ]
  have hab : c * (a - b * t) * (c * (a + b * t)) = c ^ 2 * (a ^ 2 + b ^ 2) := by
    linear_combination c ^ 2 * b ^ 2 * ht
  have hχ : (quadraticChar (ZMod p) (c * (a - b * t)) : ℂ) * (quadraticChar (ZMod p) (c * (a + b * t)) : ℂ) =
      (quadraticChar (ZMod p) (a ^ 2 + b ^ 2) : ℂ) := by
    rw [← Int.cast_mul, ← map_mul, hab, map_mul, quadraticChar_sq_one' hc0, one_mul]
  linear_combination gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 * hχ

#print axioms norm_form_gauss
