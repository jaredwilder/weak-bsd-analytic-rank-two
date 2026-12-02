import FormalConjectures.Millennium.BSD
import Mathlib
/-! A finite sign-separator for Mellin moments: a nonzero signed density cannot
annihilate all moments used in a polynomial having its sign. -/
namespace FearlessMoment
open MeasureTheory Filter
open scoped BigOperators

theorem separator_forces_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w t : X → ℝ) (p k : ℕ) (c : ℕ → ℝ)
    (hi : ∀ j ∈ Finset.range (k+1), Integrable (fun x => w x * t x^(p+2*j)) μ)
    (hn : 0 ≤ᵐ[μ] (fun x => ∑ j ∈ Finset.range (k+1), c j * (w x * t x^(p+2*j))))
    (hs : 0 < μ (Function.support (fun x => ∑ j ∈ Finset.range (k+1), c j * (w x * t x^(p+2*j))))) :
    ∃ j ≤ k, (∫ x, w x * t x^(p+2*j) ∂μ) ≠ 0 := by
  have hc : ∀ j ∈ Finset.range (k+1), Integrable (fun x => c j * (w x * t x^(p+2*j))) μ :=
    fun j hj => (hi j hj).const_mul (c j)
  have hsum : Integrable (fun x => ∑ j ∈ Finset.range (k+1), c j * (w x * t x^(p+2*j))) μ :=
    integrable_finsetSum _ hc
  have hpos := (integral_pos_iff_support_of_nonneg_ae hn hsum).mpr hs
  rw [integral_finsetSum _ hc] at hpos
  by_contra! h
  have hz : (∑ j ∈ Finset.range (k+1), ∫ x, c j * (w x * t x^(p+2*j)) ∂μ) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [integral_const_mul, h j (by have := Finset.mem_range.mp hj; omega), mul_zero]
  linarith

theorem separator_bounds_order (F : ℂ → ℂ) (a p k : ℕ)
    (hf : AnalyticAt ℂ F 1) (ha : analyticOrderAt F 1 = a)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (w t : X → ℝ) (c : ℕ → ℝ)
    (hi : ∀ j ∈ Finset.range (k+1), Integrable (fun x => w x * t x^(p+2*j)) μ)
    (hn : 0 ≤ᵐ[μ] (fun x => ∑ j ∈ Finset.range (k+1), c j * (w x * t x^(p+2*j))))
    (hs : 0 < μ (Function.support (fun x => ∑ j ∈ Finset.range (k+1), c j * (w x * t x^(p+2*j)))))
    (hm : ∀ j ≤ k, iteratedDeriv (p+2*j) F 1 = 0 →
      (∫ x, w x * t x^(p+2*j) ∂μ) = 0) : a ≤ p+2*k := by
  obtain ⟨j,hj,hne⟩ := separator_forces_moment μ w t p k c hi hn hs
  by_contra! h
  have hlt : p+2*j < a := by omega
  exact hne (hm j hj (((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp ha).1 _ hlt))

#print axioms separator_forces_moment
#print axioms separator_bounds_order
end FearlessMoment
