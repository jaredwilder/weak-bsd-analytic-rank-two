
/-- KBK s19 r1: 32a's KERNEL FE on the imaginary axis, straight from fricke_32a. With F(t) = g(i t),
g = η(4·)²η(8·)²: F(1/(32 t)) = 32 t² F(t) for t > 0 — the scaled kernel FE (level 32, sign +1, rank 0)
of the exact shape pair_of_scaled_kernel consumes. -/
theorem kernel_FE_32a (t : ℝ) (ht : 0 < t) :
    η (4 * (I * ((1 / (32 * t) : ℝ) : ℂ))) ^ 2 * η (8 * (I * ((1 / (32 * t) : ℝ) : ℂ))) ^ 2 =
      32 * (t : ℂ) ^ 2 * (η (4 * (I * t)) ^ 2 * η (8 * (I * t)) ^ 2) := by
  have hz : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hI : I * (((1 / (32 * t) : ℝ)) : ℂ) = -1 / (32 * (I * t)) := by
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [hI, fricke_32a (I * t) hz]
  ring_nf
  simp [Complex.I_sq]

#print axioms kernel_FE_32a
