import Mathlib

/-!
# GAP-R2 exact-zero row, link 1: Birch's twist bridge (/solve 2026-12-02, Claude Opus 5.5)

For a primitive Dirichlet character χ mod N, the χ⁻¹-twist of ANY coefficient sequence equals a
Gauss-sum-normalised finite combination of additive translates. On q-expansions:
  τ(χ) · Σ χ⁻¹(n) c(n) qⁿ = Σ_{a mod N} χ(a) · f(z + a/N),
so L(f ⊗ χ⁻¹, 1) = Σ_a χ(a) · {a/N, ∞}(f) up to τ: the E34 central value becomes the 136 level-32
modular symbols whose χ-weighted sum PARI evaluates to exactly 0.
-/

open DirichletCharacter

namespace BirchTwist

variable {N : ℕ} [NeZero N]

/-- Pointwise twist identity (primitive χ, standard additive character). -/
theorem twist_coeff (χ : DirichletCharacter ℂ N) (hχ : IsPrimitive χ) (n : ZMod N) :
    χ⁻¹ n * gaussSum χ ZMod.stdAddChar = ∑ a : ZMod N, χ a * ZMod.stdAddChar (n * a) := by
  rw [← gaussSum_mulShift_of_isPrimitive _ hχ]
  rfl

/-- Finite Dirichlet/q-polynomial form. -/
theorem twist_finset (χ : DirichletCharacter ℂ N) (hχ : IsPrimitive χ) (c w : ℕ → ℂ)
    (S : Finset ℕ) :
    gaussSum χ ZMod.stdAddChar * ∑ n ∈ S, χ⁻¹ (n : ZMod N) * c n * w n =
      ∑ a : ZMod N, χ a * ∑ n ∈ S, c n * ZMod.stdAddChar ((n : ZMod N) * a) * w n := by
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := twist_coeff χ hχ (n : ZMod N)
  calc gaussSum χ ZMod.stdAddChar * (χ⁻¹ (n : ZMod N) * c n * w n)
      = (χ⁻¹ (n : ZMod N) * gaussSum χ ZMod.stdAddChar) * (c n * w n) := by ring
    _ = (∑ a : ZMod N, χ a * ZMod.stdAddChar ((n : ZMod N) * a)) * (c n * w n) := by rw [h]
    _ = ∑ a : ZMod N, χ a * (c n * ZMod.stdAddChar ((n : ZMod N) * a) * w n) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_; ring

/-- Infinite-series form (q-expansions, Dirichlet series): the twist is a combination of translates. -/
theorem twist_tsum (χ : DirichletCharacter ℂ N) (hχ : IsPrimitive χ) (c w : ℕ → ℂ)
    (hs : ∀ a : ZMod N, Summable fun n : ℕ => c n * ZMod.stdAddChar ((n : ZMod N) * a) * w n) :
    gaussSum χ ZMod.stdAddChar * ∑' n : ℕ, χ⁻¹ (n : ZMod N) * c n * w n =
      ∑ a : ZMod N, χ a * ∑' n : ℕ, c n * ZMod.stdAddChar ((n : ZMod N) * a) * w n := by
  have hpt : ∀ n : ℕ, gaussSum χ ZMod.stdAddChar * (χ⁻¹ (n : ZMod N) * c n * w n) =
      ∑ a : ZMod N, χ a * (c n * ZMod.stdAddChar ((n : ZMod N) * a) * w n) := by
    intro n
    have := twist_finset χ hχ c w {n}
    simpa using this
  rw [← tsum_mul_left]
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum (fun a _ => (hs a).mul_left (χ a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_mul_left]

end BirchTwist

#print axioms BirchTwist.twist_coeff
#print axioms BirchTwist.twist_finset
#print axioms BirchTwist.twist_tsum
