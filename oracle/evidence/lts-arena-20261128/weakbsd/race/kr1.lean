import Mathlib
/-! KBK r1 (GAP 1 reduction): for ANY modular form f on ANY arithmetic Γ, if its q-expansion coefficients are a
sequence a, then the Dirichlet series Σ a n / n^s sums to a NONZERO multiple of Mathlib's ModularForm.L f s on
Re s > k + 1. So "E's L-series = L f" becomes a pure coefficient match a_n(E) = coeff_n(f). -/

open UpperHalfPlane hiding I
open Complex

theorem dirichlet_of_qcoeff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} (hk : 0 < k)
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (f : F) (a : ℕ → ℂ)
    (hcoeff : ∀ n : ℕ, (qExpansion Γ.strictWidthInfty f).coeff n = a n)
    {s : ℂ} (hs : k + 1 < s.re) :
    ∃ c : ℂ, c ≠ 0 ∧ HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) (c * ModularForm.L hk f s) := by
  have H := ModularForm.hasSum_L hk f hs
  simp only [hcoeff] at H
  refine ⟨_, ?_, H⟩
  exact (cpow_ne_zero_iff (y := -s)).mpr (.inl <| ofReal_ne_zero.mpr Γ.strictWidthInfty_pos.ne')

#print axioms dirichlet_of_qcoeff
