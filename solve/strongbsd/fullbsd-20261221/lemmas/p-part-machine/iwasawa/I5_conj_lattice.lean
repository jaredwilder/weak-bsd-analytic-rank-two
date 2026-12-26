import Mathlib

open ComplexConjugate

/-- Brief section 1(d), Delta > 0 (rectangular lattice Z w1 + Z w2, w1 real, w2 imaginary):
(1 + c) of the lattice is Z * (2 w1) = Z * Omega_E. -/
theorem one_add_conj_rect (w1 w2 : ℂ) (h1 : conj w1 = w1) (h2 : conj w2 = -w2) :
    (fun z => z + conj z) '' {z | ∃ a b : ℤ, z = a * w1 + b * w2} =
      Set.range (fun n : ℤ => (n : ℂ) * (2 * w1)) := by
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨z, ⟨a, b, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    simp only [map_add, map_mul, map_intCast, h1, h2]
    ring
  · rintro ⟨n, rfl⟩
    refine ⟨n * w1, ⟨n, 0, by simp⟩, ?_⟩
    simp only [map_mul, map_intCast, h1]
    ring

/-- Delta < 0 (non-rectangular lattice, conj w2 = w1 - w2): (1 + c) of the lattice is Z * w1 = Z * Omega_E. -/
theorem one_add_conj_nonrect (w1 w2 : ℂ) (h1 : conj w1 = w1) (h2 : conj w2 = w1 - w2) :
    (fun z => z + conj z) '' {z | ∃ a b : ℤ, z = a * w1 + b * w2} =
      Set.range (fun n : ℤ => (n : ℂ) * w1) := by
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨z, ⟨a, b, rfl⟩, rfl⟩
    refine ⟨2 * a + b, ?_⟩
    simp only [map_add, map_mul, map_intCast, h1, h2]
    push_cast
    ring
  · rintro ⟨n, rfl⟩
    refine ⟨n * w2, ⟨0, n, by simp⟩, ?_⟩
    simp only [map_mul, map_intCast, h2]
    ring

#print axioms one_add_conj_rect
#print axioms one_add_conj_nonrect
