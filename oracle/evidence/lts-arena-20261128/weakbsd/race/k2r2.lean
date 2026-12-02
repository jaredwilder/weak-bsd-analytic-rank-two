import Mathlib
/-! KBK process r2 (closes, not wrappers): the point-count bridge for the 32a class. Over ANY finite field,
y² = x³ + A x and y² = x³ + A u⁴ x have the same number of affine points (x,y) ↦ (u²x, u³y). With A = -1 and
u = 1 + i ((1+i)⁴ = -4) this is #(y²=x³+4x)(F_p) = #(y²=x³-x)(F_p) for p ≡ 1 mod 4 - the L-coefficient match
that closes 32a1 by transfer from the CLEAN E32 close. -/

theorem card_quartic_twist {K : Type*} [Field K] [Fintype K] [DecidableEq K] (A u : K) (hu : u ≠ 0) :
    (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + A * q.1)).card =
      (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + A * u ^ 4 * q.1)).card := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero _ hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
  refine Finset.card_bij (fun q _ => (u ^ 2 * q.1, u ^ 3 * q.2)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    linear_combination u ^ 6 * hq
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hu2 h.1) (mul_left_cancel₀ hu3 h.2)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨(b.1 / u ^ 2, b.2 / u ^ 3), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [div_pow]
      field_simp
      linear_combination hb
    · ext
      · simp only; field_simp
      · simp only; field_simp

/-- (1+i)⁴ = -4 in any commutative ring with i² = -1. -/
theorem one_add_i_pow_four {R : Type*} [CommRing R] (i : R) (hi : i ^ 2 = -1) : (1 + i) ^ 4 = -4 := by
  linear_combination (i ^ 2 + 4 * i + 5) * hi

#print axioms card_quartic_twist
#print axioms one_add_i_pow_four
