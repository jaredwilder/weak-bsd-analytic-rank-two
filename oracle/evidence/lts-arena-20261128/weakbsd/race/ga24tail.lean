

/-! GAP A piece 24: the f-side block at 800x as a lattice sum over its mod-20 residue class. -/

theorem blk_hasSum (p q : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => ((((20 * mn.2 + q : ℤ) : ℝ) / 20 *
        rexp (-(2 * π * ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) * x)) : ℝ) : ℂ))
      (((evenKernel ((((p : ℤ) : ℝ) / 20 : ℝ)) (800 * x) * oddKernel ((((q : ℤ) : ℝ) / 20 : ℝ)) (800 * x) : ℝ) : ℂ)) := by
  have h := theta_product_hasSum ((((p : ℤ) : ℝ) / 20)) ((((q : ℤ) : ℝ) / 20)) (t := 800 * x) (by positivity)
  have h' := Complex.ofRealCLM.hasSum h
  refine h'.congr_fun ?_
  intro mn
  simp only [Complex.ofRealCLM_apply]
  congr 1
  have e1 : ((mn.2 : ℝ) + ((q : ℤ) : ℝ) / 20) = (((20 * mn.2 + q : ℤ) : ℝ)) / 20 := by push_cast; ring
  have e2 : ((mn.1 : ℝ) + ((p : ℤ) : ℝ) / 20) = (((20 * mn.1 + p : ℤ) : ℝ)) / 20 := by push_cast; ring
  rw [e1, e2]
  rw [show rexp (-(2 * π * ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) * x)) =
      rexp (-π * ((((20 * mn.1 + p : ℤ) : ℝ)) / 20) ^ 2 * (800 * x)) *
        rexp (-π * ((((20 * mn.2 + q : ℤ) : ℝ)) / 20) ^ 2 * (800 * x)) by
    rw [← Real.exp_add]; congr 1; ring]
  ring

/-- the residue-class indicator form -/
theorem blk_class_hasSum (p q : ℕ) (hp : p < 20) (hq : q < 20) {x : ℝ} (hx : 0 < x) :
    HasSum (fun XY : ℤ × ℤ => if XY.1 % 20 = q ∧ XY.2 % 20 = p then
        ((((XY.1 : ℝ) / 20 * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x))) : ℝ) : ℂ) else 0)
      (((evenKernel ((((p : ℤ) : ℝ) / 20 : ℝ)) (800 * x) * oddKernel ((((q : ℤ) : ℝ) / 20 : ℝ)) (800 * x) : ℝ) : ℂ)) := by
  let φ : ℤ × ℤ → ℤ × ℤ := fun mn => (20 * mn.2 + q, 20 * mn.1 + p)
  have hφ : Function.Injective φ := by
    intro a b h; simp only [φ, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  rw [← hφ.hasSum_iff]
  · refine (blk_hasSum p q hx).congr_fun ?_
    intro mn
    simp only [φ, Function.comp]
    rw [if_pos (by constructor <;> omega)]
    try (push_cast; try ring_nf)
  · intro XY hXY
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hXY
    exact ⟨((XY.2 - p) / 20, (XY.1 - q) / 20), by simp only [φ]; exact Prod.ext (by omega) (by omega)⟩

#print axioms blk_class_hasSum
