
/- /solve#4 step 11b: THE HECKE COEFFICIENT IS MULTIPLICATIVE. -/
theorem hc_mul {m n : ℕ} (hmn : Nat.Coprime m n) : hc (m * n) = hc m * hc n :=
  hc_mul_of_split hmn (gaussS_split m n hmn)

def hcM : ArithmeticFunction ℤ := ⟨fun n => hc n, hc_even (by decide)⟩

theorem hcM_isMultiplicative : hcM.IsMultiplicative := by
  refine ⟨by show hc 1 = 1; exact hc_one, fun {m n} hmn => ?_⟩
  show hc (m * n) = hc m * hc n
  exact hc_mul hmn

#print axioms hcM_isMultiplicative
