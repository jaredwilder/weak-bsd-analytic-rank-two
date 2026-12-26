import Mathlib

/-! Over a DVR, R/(pi^e) has length e - so the characteristic exponent of a torsion Lambda-module at a
height-one prime (pi), the length of M_(pi) over the DVR Lambda_(pi) (I78c, I82), is the sum of the
exponents of its cyclic pieces. -/

section
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem dvr_quot_simple {ϖ : R} (hϖ : Irreducible ϖ) : IsSimpleModule R (R ⧸ Ideal.span {ϖ}) := by
  rw [isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
  rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
  exact IsLocalRing.maximalIdeal.isMaximal R

/-- **length R/(pi^e) = e over a DVR.** -/
theorem dvr_length_quot_pow {ϖ : R} (hϖ : Irreducible ϖ) (e : ℕ) :
    Module.length R (R ⧸ Ideal.span {ϖ ^ e}) = e := by
  induction e with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one]
    haveI : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    simp [Module.length_eq_zero]
  | succ e ih =>
    have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
    let f : (R ⧸ Ideal.span {ϖ ^ e}) →ₗ[R] (R ⧸ Ideal.span {ϖ ^ (e + 1)}) :=
      (Ideal.span {ϖ ^ e}).mapQ (Ideal.span {ϖ ^ (e + 1)}) (LinearMap.mulLeft R ϖ) (by
        intro x hx
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        exact Ideal.mem_span_singleton'.mpr ⟨c, by simp [LinearMap.mulLeft_apply, pow_succ]; ring⟩)
    have hle : Ideal.span {ϖ ^ (e + 1)} ≤ Ideal.span {ϖ} :=
      Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self ϖ (Nat.succ_ne_zero e))
    let g : (R ⧸ Ideal.span {ϖ ^ (e + 1)}) →ₗ[R] (R ⧸ Ideal.span {ϖ}) := Submodule.factor hle
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      have h1 : ϖ * y ∈ Ideal.span {ϖ ^ (e + 1)} := (Submodule.Quotient.mk_eq_zero _).mp hx
      rw [Ideal.mem_span_singleton, pow_succ, mul_comm] at h1
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact (mul_dvd_mul_iff_left hϖ0).mp h1
    have hg : Function.Surjective g := Submodule.factor_surjective hle
    have H : Function.Exact f g := by
      intro y
      constructor
      · intro hz
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
        have hz' : z ∈ Ideal.span {ϖ} := (Submodule.Quotient.mk_eq_zero _).mp hz
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
        exact ⟨Submodule.Quotient.mk w, by
          change Submodule.Quotient.mk (ϖ * w) = _
          rw [mul_comm]; rfl⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
        change Submodule.Quotient.mk (ϖ * w) = (0 : R ⧸ Ideal.span {ϖ})
        rw [Submodule.Quotient.mk_eq_zero]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)
    haveI := dvr_quot_simple hϖ
    rw [Module.length_eq_add_of_exact f g hf hg H, ih, Module.length_eq_one]
    push_cast; rfl

end

#print axioms dvr_length_quot_pow
