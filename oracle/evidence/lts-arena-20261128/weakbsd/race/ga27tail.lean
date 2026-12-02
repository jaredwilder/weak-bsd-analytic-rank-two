

/-! GAP A piece 27: Fk(800x) = (1/20)·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}, and THE KERNEL FE, unconditional. -/

theorem Fk_qseries {x : ℝ} (hx : 0 < x) :
    Fk (800 * x) = (1 / 20) * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) := by
  set v : ℤ × ℤ → ℂ := fun XY => ((((XY.1 : ℝ) / 20 * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x))) : ℝ) : ℂ)
    with hv
  have H := hasSum_list_map T
    (fun t (XY : ℤ × ℤ) => (t.1 : ℂ) * (if XY.1 % 20 = ((t.2.2 : ℕ) : ℤ) ∧ XY.2 % 20 = ((t.2.1 : ℕ) : ℤ) then v XY else 0))
    (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) (800 * x) *
      oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) (800 * x) : ℝ) : ℂ))
    (fun t ht => (blk_class_hasSum t.2.1 t.2.2 (T_bounds t ht).1 (T_bounds t ht).2 hx).mul_left (t.1 : ℂ))
  have H2 : HasSum (fun XY : ℤ × ℤ => if Normd XY.1 XY.2 then (XY.1 : ℂ) * ((chi5i (XY.1 ^ 2 + XY.2 ^ 2) : ℤ) : ℂ) *
      (((1 / 20 : ℝ) * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x)) : ℝ) : ℂ) else 0) (Fk (800 * x)) := by
    refine H.congr_fun ?_
    intro XY
    rw [Fterm_eq]
    split_ifs
    · simp only [hv]; push_cast; ring
    · rfl
  set w : ℕ → ℂ := fun n => ((chi5i n : ℤ) : ℂ) * (((1 / 20 : ℝ) * rexp (-(2 * π * n * x)) : ℝ) : ℂ) with hw
  have hpt : ∀ XY : ℤ × ℤ, (if Normd XY.1 XY.2 then (XY.1 : ℂ) * ((chi5i (XY.1 ^ 2 + XY.2 ^ 2) : ℤ) : ℂ) *
      (((1 / 20 : ℝ) * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x)) : ℝ) : ℂ) else 0) =
      (if Normd XY.1 XY.2 then (XY.1 : ℂ) * w (latN XY) else 0) := by
    intro XY
    split_ifs
    · simp only [hw]
      rw [latN_cast]
      have : ((latN XY : ℕ) : ℝ) = (XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2 := by exact_mod_cast latN_cast XY
      rw [this]; ring
    · rfl
  have H3 := H2.congr_fun (fun XY => (hpt XY).symm)
  rw [← H3.tsum_eq, normd_group w H3.summable]
  simp only [hw]
  rw [← tsum_mul_left]
  congr 1; funext n; push_cast; ring

/-- THE E5 KERNEL FUNCTIONAL EQUATION (ε = −1, level 800), sorry-free. -/
theorem E5_kernel_FE {x : ℝ} (hx : 0 < x) : Fk (1 / x) = -(800 * ((x : ℂ) ^ 2)) * Fk (800 * x) :=
  Fk_FE (fun y hy => Fk_qseries hy) (fun y hy => Gk_qseries_final hy) hx

#print axioms Fk_qseries
#print axioms E5_kernel_FE
