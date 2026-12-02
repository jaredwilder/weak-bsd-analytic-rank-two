import Mathlib

open Set

/-- GAP′ middle range, any kernel K: positivity on a whole interval from finitely many grid evaluations plus a
    Lipschitz bound (K at each grid point beats L·h; every t is within h of a grid point). -/
theorem pos_of_grid_lipschitz (K : ℝ → ℝ) (a b L h : ℝ) (G : Finset ℝ) (hG : ∀ x ∈ G, x ∈ Icc a b)
    (hLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |K s - K t| ≤ L * |s - t|) (hL : 0 ≤ L)
    (hcover : ∀ t ∈ Icc a b, ∃ x ∈ G, |t - x| ≤ h)
    (hval : ∀ x ∈ G, L * h < K x) :
    ∀ t ∈ Icc a b, 0 < K t := by
  intro t ht
  obtain ⟨x, hx, hd⟩ := hcover t ht
  have h1 := hLip t ht x (hG x hx)
  have h2 : L * |t - x| ≤ L * h := mul_le_mul_of_nonneg_left hd hL
  have h3 := hval x hx
  have h4 : K x - K t ≤ |K t - K x| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith

#print axioms pos_of_grid_lipschitz
