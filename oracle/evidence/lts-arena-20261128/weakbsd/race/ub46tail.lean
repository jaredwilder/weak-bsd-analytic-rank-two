

/-- **B1 (general)**: every finitely generated abelian group M and set T2 of 2-torsion elements satisfy
2^rank(M) · |T2| ≤ |M / 2M|. -/
theorem two_pow_finrank_mul_card_le (M : Type) [AddCommGroup M] [Module.Finite ℤ M]
    (T2 : Finset M) (hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0) :
    2 ^ Module.finrank ℤ M * T2.card ≤ Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
  obtain ⟨n, ι, hι, p, hp, e, ⟨φ⟩⟩ := Module.equiv_free_prod_directSum ℤ M
  set N := DirectSum ι fun i => ℤ ⧸ ℤ ∙ p i ^ e i
  haveI : ∀ i, Finite (ℤ ⧸ ℤ ∙ p i ^ e i) := fun i => by
    have hne : p i ^ e i ≠ 0 := pow_ne_zero _ (hp i).ne_zero
    haveI : NeZero (p i ^ e i).natAbs := ⟨Int.natAbs_ne_zero.mpr hne⟩
    exact Finite.of_equiv _ (Int.quotientSpanEquivZMod (p i ^ e i)).toEquiv.symm
  haveI : Finite N := Finite.of_equiv _ (DirectSum.linearEquivFunOnFintype ℤ ι _).toEquiv.symm
  have hN : Module.rank ℤ N = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    refine ⟨(Nat.card N : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
    rw [natCast_zsmul]; exact card_nsmul_eq_zero'
  have hrank : Module.finrank ℤ M = n := by
    set K := LinearMap.ker (LinearMap.fst ℤ (Fin n →₀ ℤ) N)
    have hK : Module.rank ℤ K = 0 := by
      refine (rank_eq_zero_iff (R := ℤ) (M := K)).mpr ?_
      rintro ⟨⟨a, b⟩, hab⟩
      have ha : a = 0 := hab
      subst ha
      refine ⟨(Nat.card N : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
      apply Subtype.ext
      simp only [SetLike.val_smul, Submodule.coe_zero, Prod.smul_mk, smul_zero, Prod.mk_eq_zero, true_and]
      rw [natCast_zsmul]; exact card_nsmul_eq_zero'
    have hq := rank_quotient_add_rank_of_isDomain K
    rw [hK, add_zero,
      ((LinearMap.fst ℤ (Fin n →₀ ℤ) N).quotKerEquivOfSurjective LinearMap.fst_surjective).rank_eq,
      rank_finsupp_self] at hq
    rw [Module.finrank, φ.rank_eq, ← hq]
    simp
  rw [hrank]
  exact two_pow_mul_card_le_of_equiv M N n φ.toAddEquiv T2 hT2

#print axioms two_pow_finrank_mul_card_le
