-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

/-- the real parts that are integral multiples of Omega / c form an additive subgroup of C. -/
def latticeRe (Ω : ℝ) (c : ℕ) : AddSubgroup ℂ where
  carrier := {z | ∃ m : ℤ, (c : ℝ) * z.re = m * Ω}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by simp only [Complex.add_re]; push_cast; linear_combination hm + hn⟩
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨-m, by simp only [Complex.neg_re]; push_cast; linear_combination -hm⟩

/-- Rung 5, bounded denominators: if each of finitely many generators has real part a rational
multiple of Omega, one c > 0 makes c * Re z an integral multiple of Omega for every z they generate. -/
theorem bounded_denominator (Ω : ℝ) (s : Finset ℂ) (hs : ∀ z ∈ s, ∃ r : ℚ, z.re = r * Ω) :
    ∃ c : ℕ, 0 < c ∧ ∀ z ∈ AddSubgroup.closure (↑s : Set ℂ), ∃ m : ℤ, (c : ℝ) * z.re = m * Ω := by
  classical
  choose! r hr using hs
  refine ⟨∏ z ∈ s, (r z).den, Finset.prod_pos (fun z _ => (r z).pos), fun z hz => ?_⟩
  have hle : AddSubgroup.closure (↑s : Set ℂ) ≤ latticeRe Ω (∏ z ∈ s, (r z).den) := by
    rw [AddSubgroup.closure_le]
    intro w hw
    have hw' : w ∈ s := hw
    obtain ⟨k, hk⟩ : (r w).den ∣ ∏ z ∈ s, (r z).den := Finset.dvd_prod_of_mem _ hw'
    refine ⟨(r w).num * k, ?_⟩
    rw [hr w hw', hk]
    have hd : ((r w).den : ℝ) ≠ 0 := by exact_mod_cast (r w).den_nz
    have hrq : ((r w : ℚ) : ℝ) = ((r w).num : ℝ) / (r w).den := by
      rw [Rat.cast_def]
    push_cast
    rw [hrq]
    field_simp
  exact hle hz

#print axioms bounded_denominator
