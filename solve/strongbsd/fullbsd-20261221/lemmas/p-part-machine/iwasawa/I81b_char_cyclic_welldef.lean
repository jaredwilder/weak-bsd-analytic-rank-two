import Mathlib

/-! The characteristic ideal is well defined on cyclic pieces: isomorphic cyclic modules R/(g1), R/(g2)
over a domain have associated generators (the annihilator recovers the ideal). -/

section
variable {R : Type*} [CommRing R]

theorem annihilator_quotient_span (g : R) :
    Module.annihilator R (R ⧸ Ideal.span {g}) = Ideal.span {g} := by
  ext a
  rw [Module.mem_annihilator]
  constructor
  · intro h
    have := h (Ideal.Quotient.mk _ 1)
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero] at this
    exact this
  · intro ha x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ ha

/-- **isomorphic cyclic modules have the same annihilator ideal**. -/
theorem span_eq_of_quotient_equiv {g₁ g₂ : R}
    (e : (R ⧸ Ideal.span {g₁}) ≃ₗ[R] (R ⧸ Ideal.span {g₂})) :
    Ideal.span {g₁} = Ideal.span {g₂} := by
  rw [← annihilator_quotient_span g₁, ← annihilator_quotient_span g₂]
  exact e.annihilator_eq

/-- **the characteristic generator of a cyclic module is unique up to a unit** (over a domain). -/
theorem associated_of_quotient_equiv [IsDomain R] {g₁ g₂ : R}
    (e : (R ⧸ Ideal.span {g₁}) ≃ₗ[R] (R ⧸ Ideal.span {g₂})) : Associated g₁ g₂ :=
  Ideal.span_singleton_eq_span_singleton.mp (span_eq_of_quotient_equiv e)

end

/-- for Lambda. -/
theorem lambda_char_cyclic_welldef {p : ℕ} [Fact p.Prime] {g₁ g₂ : PowerSeries ℤ_[p]}
    (e : (PowerSeries ℤ_[p] ⧸ Ideal.span {g₁}) ≃ₗ[PowerSeries ℤ_[p]]
      (PowerSeries ℤ_[p] ⧸ Ideal.span {g₂})) : Associated g₁ g₂ :=
  associated_of_quotient_equiv e

#print axioms associated_of_quotient_equiv
#print axioms lambda_char_cyclic_welldef
