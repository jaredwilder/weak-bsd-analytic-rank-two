-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

open Finset

/-- regroup range (m * p) as b + k * m with b < m, k < p. -/
theorem sum_range_mul_regroup {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∀ p : ℕ, ∑ a ∈ range (m * p), g a = ∑ b ∈ range m, ∑ k ∈ range p, g (b + k * m)
  | 0 => by simp
  | p + 1 => by
    rw [show m * (p + 1) = m * p + m by ring, Finset.sum_range_add, sum_range_mul_regroup g m p]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [add_comm (m * p) b, mul_comm m p]

/-- the level-n Mazur-Tate element of a distribution mu: sum over a < p^n of mu(n, a) [a mod p^n]. -/
noncomputable def thetaN (μ : ℕ → ℤ → ℂ) (p n : ℕ) : ZMod (p ^ n) →₀ ℂ :=
  ∑ a ∈ range (p ^ n), Finsupp.single (a : ZMod (p ^ n)) (μ n a)

/-- the tower: under projection Z/p^(n+1) -> Z/p^n, theta_(n+1) maps to theta_n, from the distribution
law sum_k mu(n+1, a + k p^n) = mu(n, a). So (theta_n) is a point of the inverse limit of C[Z/p^n]. -/
theorem thetaN_compat (μ : ℕ → ℤ → ℂ) (p n : ℕ)
    (hdist : ∀ a : ℤ, ∑ k ∈ range p, μ (n + 1) (a + k * (p : ℤ) ^ n) = μ n a) :
    Finsupp.mapDomain (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))) (thetaN μ p (n + 1)) =
      thetaN μ p n := by
  unfold thetaN
  rw [Finsupp.mapDomain_finset_sum]
  simp only [Finsupp.mapDomain_single, map_natCast]
  rw [show p ^ (n + 1) = p ^ n * p by ring, sum_range_mul_regroup _ (p ^ n) p]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hcast : ∀ k : ℕ, (((b + k * p ^ n : ℕ) : ZMod (p ^ n))) = (b : ZMod (p ^ n)) := by
    intro k
    push_cast
    rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero]
  simp only [hcast]
  rw [← Finsupp.single_finsetSum]
  congr 1
  rw [← hdist (b : ℤ)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring_nf

#print axioms sum_range_mul_regroup
#print axioms thetaN_compat
