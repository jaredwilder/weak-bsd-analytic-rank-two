/-- **Rational comparison of minus-periods (library).** The same as `symbol_plus_rat` with the sign -1: for a curve
`E` over ℚ, an adapted period frame `U`, the newform `g` and any `γ ∈ SL₂(ℤ)`, there is an index `j` with
`v_j - conj v_j ≠ 0` and a RATIONAL `R` with `symbol γ g - conj (symbol γ g) = R · (v_j - conj v_j)`. -/
theorem symbol_minus_rat (E : OAI.NumberTheory.Transcendence.Modularity.EC ℚ) (U : Adapted E)
    (g : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (hg : Associated E g)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ j : Fin 2, U.v j - conj (U.v j) ≠ 0 ∧ ∃ R : ℚ,
      OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ g -
        conj (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ g) = (R : ℂ) * (U.v j - conj (U.v j)) := by
  have eu := OAI.NumberTheory.Transcendence.Modularity.EC.EulerGoodTheory.assembled
  obtain ⟨ksd, ⟨_, input⟩, hz⟩ :=
    OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.KSInputs.assembled Deep.comparisonPP inferInstance
  let f : Newform 0 := two.symm g
  have e : f.a = coeff E := hg.2
  have hr : ∀ k, ∃ r : ℚ, f.a k = r := fun k => by
    rw [e, Twists.coeff]
    exact ⟨E.LFunction k, by push_cast; rfl⟩
  obtain ⟨M, hM, hf⟩ := ksd.level f
  obtain ⟨T⟩ := ksd.model hM
  obtain ⟨S⟩ := ksd.space T 0
  obtain ⟨ι, ⟨r⟩⟩ := ksd.frames S
  obtain ⟨A, hA⟩ := hz S r
  have hw := packetMatches f hf hr A hA.full hA.etale
  have hvE : Matches (U.r.sys Deep.comparisonPP ⊥) U.v f.a := by
    rw [e]
    exact U.matches_coeff eu _
  have hgeo := (sysRule Deep.comparisonPP ⊥).geometric_rat U.r
  obtain ⟨j, hj⟩ := hvE.hol.exists_sign (-1)
  have hj' : U.v j - conj (U.v j) ≠ 0 := by
    intro h0
    apply hj
    linear_combination h0
  refine ⟨j, hj', ?_⟩
  have hsp := Symbols.symbol_span S r (two f) (A.hol f) hf hr (hA.matches_class f hf) γ
  have hfg : two f = g := two.apply_symm_apply g
  rw [hfg] at hsp
  have key : ∀ x ∈ Submodule.span ℚ (Set.range (A.hol f)),
      ∃ R : ℚ, x - conj x = (R : ℂ) * (U.v j - conj (U.v j)) := by
    intro x hxs
    induction hxs using Submodule.span_induction with
    | mem x hxm =>
      obtain ⟨i, rfl⟩ := hxm
      obtain ⟨q, hq⟩ := hw.ratio hvE input hA.geo_mem hgeo (-1) (Or.inr rfl) i j
      have hq' : (q : ℂ) = (A.hol f i - conj (A.hol f i)) / (U.v j - conj (U.v j)) := by
        rw [hq]
        congr 1 <;> (push_cast; ring)
      exact ⟨q, by rw [hq', div_mul_cancel₀ _ hj']⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add]; push_cast; linear_combination ha + hb⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c * a, by rw [Rat.smul_def, map_mul, map_ratCast]; push_cast; linear_combination (c : ℂ) * ha⟩
  exact key _ hsp
