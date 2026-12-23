import Mathlib

/-! lem:real of param-inclusion-source.tex (Frontier Formalizer, inverse run 12-22): the real parts of a lattice
Z w1 + Z w2 with w1 real, Im w2 != 0 and conj w2 in the lattice lie in (w1/2) Z. The plain-Mathlib piece of the
lattice comparison that the frozen hole's hypothesis hcmp consumes. -/

namespace FullBSDQ.Formalizer.LatticeReal

theorem re_half_lattice (ω₁ : ℝ) (ω₂ : ℂ) (hIm : ω₂.im ≠ 0) (a b : ℤ)
    (hconj : (starRingEnd ℂ) ω₂ = (a : ℂ) * ω₁ + (b : ℂ) * ω₂) (m n : ℤ) :
    ∃ k : ℤ, ((m : ℂ) * ω₁ + (n : ℂ) * ω₂).re = (k : ℝ) * (ω₁ / 2) := by
  have hre := congrArg Complex.re hconj
  have him := congrArg Complex.im hconj
  simp [Complex.mul_re, Complex.mul_im] at hre him
  have hb : (b : ℝ) = -1 := by
    have h0 : ((b : ℝ) + 1) * ω₂.im = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h hIm
  rw [hb] at hre
  refine ⟨2 * m + n * a, ?_⟩
  simp [Complex.mul_re]
  linear_combination ((n : ℝ) / 2) * hre

/-- Every element of the lattice, not just a basis combination: the form the comparison uses. -/
theorem re_mem_half (ω₁ : ℝ) (ω₂ : ℂ) (hIm : ω₂.im ≠ 0)
    (hconj : ∃ a b : ℤ, (starRingEnd ℂ) ω₂ = (a : ℂ) * ω₁ + (b : ℂ) * ω₂) (z : ℂ)
    (hz : ∃ m n : ℤ, z = (m : ℂ) * ω₁ + (n : ℂ) * ω₂) :
    ∃ k : ℤ, z.re = (k : ℝ) * (ω₁ / 2) := by
  obtain ⟨a, b, h⟩ := hconj
  obtain ⟨m, n, rfl⟩ := hz
  exact re_half_lattice ω₁ ω₂ hIm a b h m n

end FullBSDQ.Formalizer.LatticeReal

#print axioms FullBSDQ.Formalizer.LatticeReal.re_half_lattice
#print axioms FullBSDQ.Formalizer.LatticeReal.re_mem_half
