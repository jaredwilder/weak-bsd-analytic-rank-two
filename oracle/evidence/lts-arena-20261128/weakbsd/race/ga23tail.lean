

/-! GAP A piece 23: THE E5 KERNEL FUNCTIONAL EQUATION. Fk (the f-side, evenKernel·oddKernel) satisfies
Fk(1/x) = x²·Gk(x) blockwise (cmFEPair FE), and with the F-side q-series (peer: F5_qseries_x at 800x)
Fk(1/x) = −(800x²)·Fk(800x). -/

noncomputable def Fk (x : ℝ) : ℂ :=
  (T.map (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
    oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))).sum

theorem Fk_inv {x : ℝ} (hx : 0 < x) : Fk (1 / x) = ((x ^ (2 : ℝ) : ℝ) : ℂ) * Gk x := by
  unfold Fk Gk
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  have h := (cmFEPair ((((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ)) : UnitAddCircle)
    ((((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ)) : UnitAddCircle)).h_feq x hx
  simp only [cmFEPair, one_mul, smul_eq_mul] at h
  rw [h]; ring

/-- THE KERNEL FE, from the two q-series. -/
theorem Fk_FE (hF : ∀ x : ℝ, 0 < x → Fk (800 * x) = (1 / 20) * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)))
    (hG : ∀ x : ℝ, 0 < x → Gk x = -40 * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)))
    {x : ℝ} (hx : 0 < x) : Fk (1 / x) = -(800 * ((x : ℂ) ^ 2)) * Fk (800 * x) := by
  rw [Fk_inv hx, hG x hx, hF x hx]
  have : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by
    rw [Real.rpow_two]; push_cast; ring
  rw [this]; ring

#print axioms Fk_FE
