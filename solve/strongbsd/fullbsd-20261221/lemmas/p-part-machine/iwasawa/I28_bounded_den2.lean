-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

/-- real parts in Z*Omega0/c + Z*Omega1/c form an additive subgroup of C. -/
def latticeRe2 (Ω₀ Ω₁ : ℝ) (c : ℕ) : AddSubgroup ℂ where
  carrier := {z | ∃ m n : ℤ, (c : ℝ) * z.re = m * Ω₀ + n * Ω₁}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, n, hm⟩ ⟨m', n', hn⟩
    exact ⟨m + m', n + n', by simp only [Complex.add_re]; push_cast; linear_combination hm + hn⟩
  neg_mem' := by
    rintro a ⟨m, n, hm⟩
    exact ⟨-m, -n, by simp only [Complex.neg_re]; push_cast; linear_combination -hm⟩

theorem rat_mul_den {r : ℚ} {k : ℕ} {c : ℕ} (hk : c = r.den * k) (x : ℝ) :
    (c : ℝ) * ((r : ℝ) * x) = ((r.num * k : ℤ) : ℝ) * x := by
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  rw [hk, Rat.cast_def]
  push_cast
  field_simp

/-- bounded denominators with two periods: finitely many generators with Re z in Q*Omega0 + Q*Omega1
give one c > 0 with c*Re z in Z*Omega0 + Z*Omega1 on their whole Z-span. -/
theorem bounded_denominator2 (Ω₀ Ω₁ : ℝ) (s : Finset ℂ)
    (hs : ∀ z ∈ s, ∃ r t : ℚ, z.re = r * Ω₀ + t * Ω₁) :
    ∃ c : ℕ, 0 < c ∧ ∀ z ∈ AddSubgroup.closure (↑s : Set ℂ),
      ∃ m n : ℤ, (c : ℝ) * z.re = m * Ω₀ + n * Ω₁ := by
  classical
  choose! r t hrt using hs
  set c := ∏ z ∈ s, ((r z).den * (t z).den) with hc
  refine ⟨c, Finset.prod_pos (fun z _ => Nat.mul_pos (r z).pos (t z).pos), fun z hz => ?_⟩
  have hle : AddSubgroup.closure (↑s : Set ℂ) ≤ latticeRe2 Ω₀ Ω₁ c := by
    rw [AddSubgroup.closure_le]
    intro w hw
    have hw' : w ∈ s := hw
    obtain ⟨k, hk⟩ : (r w).den * (t w).den ∣ c := Finset.dvd_prod_of_mem _ hw'
    have hk1 : c = (r w).den * ((t w).den * k) := by rw [hk]; ring
    have hk2 : c = (t w).den * ((r w).den * k) := by rw [hk]; ring
    refine ⟨(r w).num * ((t w).den * k), (t w).num * ((r w).den * k), ?_⟩
    rw [hrt w hw', mul_add, rat_mul_den hk1, rat_mul_den hk2]
    push_cast
    ring
  exact hle hz

#print axioms bounded_denominator2
