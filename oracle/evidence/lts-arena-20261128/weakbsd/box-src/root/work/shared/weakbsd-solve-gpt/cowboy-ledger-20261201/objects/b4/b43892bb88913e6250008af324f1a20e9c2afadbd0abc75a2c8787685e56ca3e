import FormalConjectures.Millennium.BSD
/-! /solve#5 step 6 (/thinkbigger): probe the second concrete curve y^2 = x^3 - 16x
(isomorphic to E32 over Q via u = 1/2). -/

theorem E16_iso_coeffs : ((⟨0,0,0,-16,0⟩ : WeierstrassCurve ℚ)) =
    (⟨Units.mk0 (1/2 : ℚ) (by norm_num), 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) • (⟨0,0,0,-1,0⟩ : WeierstrassCurve ℚ) := by
  ext <;> simp [WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
    WeierstrassCurve.variableChange_a₆] <;> norm_num

#print axioms E16_iso_coeffs
