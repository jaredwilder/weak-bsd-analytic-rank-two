
/-- GENERAL modular close (any curve): ONE cusp form of weight 2 on ANY arithmetic Γ whose L-function equals
E's L-series and vanishes at s = 1 to order rank E(ℚ) gives WeakBSD E. -/
theorem weakBSD_of_modular_order (E : WeierstrassCurve.Affine ℚ)
    (hmod : ∃ (Γ : Subgroup (GL (Fin 2) ℝ)) (h : Γ.IsArithmetic) (f : CuspForm Γ 2),
      letI := h
      (∀ s : ℂ, 3 / 2 < s.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s) ∧
      meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = Module.finrank ℤ E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨Γ, h, f, hmatch, hord⟩ := hmod
  letI := h
  exact weakBSD_of_cuspForm (two_pos : (0 : ℤ) < 2) f E _ hmatch hord rfl

#print axioms weakBSD_of_modular_order

/-- THE UNIVERSAL STATEMENT, reduced in the kernel to exactly TWO named walls (OPEN). -/
theorem weakBSD_universal_two_walls (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨Γ, h, f, hmatch⟩ : ∃ (Γ : Subgroup (GL (Fin 2) ℝ)) (h : Γ.IsArithmetic) (f : CuspForm Γ 2),
      letI := h
      ∀ s : ℂ, 3 / 2 < s.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s := by
    sorry -- WALL 1: MODULARITY (Wiles 1995, Breuil–Conrad–Diamond–Taylor 2001); not in Mathlib
  letI := h
  have hord : meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 =
      Module.finrank ℤ E.Point := by
    sorry -- WALL 2: ORDER = RANK (Gross–Zagier + Kolyvagin for analytic rank ≤ 1; open beyond)
  exact weakBSD_of_cuspForm (two_pos : (0 : ℤ) < 2) f E _ hmatch hord rfl

#print axioms weakBSD_universal_two_walls
