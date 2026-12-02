import FormalConjectures.Millennium.BSD
/-! /solve#6 step 4 (/thinkbigger): B1 — for every finitely generated abelian group M and every set T2 of
2-torsion elements, 2^rank(M) · |T2| ≤ |M / 2M|. Structure theorem + surjection + finite-group count. -/

theorem card_quot_two_eq_card_ker (N : Type*) [AddCommGroup N] [Finite N] :
    Nat.card (N ⧸ (zsmulAddGroupHom (α := N) 2).range) =
      Nat.card (zsmulAddGroupHom (α := N) 2).ker := by
  set f := zsmulAddGroupHom (α := N) 2
  have h1 : Nat.card N = Nat.card f.ker * Nat.card f.range := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker).trans (mul_comm _ _)
  have h2 : Nat.card N = Nat.card (N ⧸ f.range) * Nat.card f.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [h1] at h2
  exact (Nat.eq_of_mul_eq_mul_right hpos h2).symm

/-- the general bound, stated for an explicit decomposition M ≃ (Fin n →₀ ℤ) × N with N finite. -/
theorem two_pow_mul_card_le_of_equiv (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Finite N] (n : ℕ)
    (φ : M ≃+ (Fin n →₀ ℤ) × N) (T2 : Finset M) (hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0) :
    2 ^ n * T2.card ≤ Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
  classical
  set fN := zsmulAddGroupHom (α := N) 2
  -- target: (Fin n → ZMod 2) × (N ⧸ 2N)
  let red : (Fin n →₀ ℤ) →+ (Fin n → ZMod 2) :=
    { toFun := fun f i => (f i : ZMod 2), map_zero' := by ext; simp, map_add' := by intros; ext; simp }
  let g : M →+ (Fin n → ZMod 2) × (N ⧸ fN.range) :=
    AddMonoidHom.prod (red.comp ((AddMonoidHom.fst _ _).comp φ.toAddMonoidHom))
      ((QuotientAddGroup.mk' fN.range).comp ((AddMonoidHom.snd _ _).comp φ.toAddMonoidHom))
  have hkill : (zsmulAddGroupHom (α := M) 2).range ≤ g.ker := by
    rintro _ ⟨m, rfl⟩
    rw [AddMonoidHom.mem_ker, zsmulAddGroupHom_apply, map_zsmul]
    generalize g m = z
    obtain ⟨v, q⟩ := z
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      refine Prod.ext ?_ ?_
      · funext i
        simp [two_zsmul, CharTwo.add_self_eq_zero]
        try exact Or.inl (by decide)
      · show (2 : ℤ) • (QuotientAddGroup.mk y : N ⧸ fN.range) = 0
        rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨y, rfl⟩
  let gbar := QuotientAddGroup.lift _ g hkill
  have hsurj : Function.Surjective gbar := by
    rintro ⟨v, q⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective fN.range q
    let f0 : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun i => ((v i).val : ℤ))
    refine ⟨QuotientAddGroup.mk (φ.symm (f0, y)), ?_⟩
    simp only [gbar, QuotientAddGroup.lift_mk, g, AddMonoidHom.prod_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    ext i
    · simp [red, f0]
    · rfl
  have hcard1 : Nat.card ((Fin n → ZMod 2) × (N ⧸ fN.range)) ≤
      Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
    haveI : Finite (N ⧸ fN.range) := inferInstance
    haveI : Finite ((Fin n → ZMod 2) × (N ⧸ fN.range)) := inferInstance
    by_cases hfin : Finite (M ⧸ (zsmulAddGroupHom (α := M) 2).range)
    · exact Nat.card_le_card_of_surjective _ hsurj
    · exfalso
      apply hfin
      -- the quotient injects into the finite target
      refine Finite.of_injective gbar ?_
      rw [injective_iff_map_eq_zero]
      intro q hq
      induction q using QuotientAddGroup.induction_on with
      | H m =>
        rw [QuotientAddGroup.eq_zero_iff]
        have hg : g m = 0 := hq
        have hf : ∀ i, ((φ m).1 i : ZMod 2) = 0 := fun i => by
          have := congrArg (fun z => z.1 i) hg; simpa [g, red] using this
        have hy : (QuotientAddGroup.mk (φ m).2 : N ⧸ fN.range) = 0 := by
          have := congrArg Prod.snd hg; simpa [g] using this
        rw [QuotientAddGroup.eq_zero_iff] at hy
        obtain ⟨y', hy'⟩ := hy
        have hdiv : ∀ i, 2 ∣ (φ m).1 i := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (hf i)
        let f' : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun i => (φ m).1 i / 2)
        refine ⟨φ.symm (f', y'), ?_⟩
        apply φ.injective
        simp only [zsmulAddGroupHom_apply, map_zsmul, AddEquiv.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · ext i
          simp [f']
          exact Int.mul_ediv_cancel' (hdiv i)
        · simpa [fN] using hy'
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
    card_quot_two_eq_card_ker] at hcard1
  -- T2 injects into N[2]
  have hinj : T2.card ≤ Nat.card fN.ker := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun t => ⟨(φ t.1).2, ?_⟩) ?_
    · rw [AddMonoidHom.mem_ker]; simp only [fN, zsmulAddGroupHom_apply]
      have := congrArg Prod.snd (congrArg φ (hT2 t.1 t.2))
      simpa [map_zsmul] using this
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      simp only [Subtype.mk.injEq] at h
      apply Subtype.ext
      apply φ.injective
      have hf : ∀ s ∈ T2, (2 : ℤ) • (φ s).1 = 0 := fun s hs => by
        have := congrArg Prod.fst (congrArg φ (hT2 s hs)); simpa [map_zsmul] using this
      have h1 : (φ t).1 = 0 := by
        have := hf t ht; ext i; have := congrArg (· i) this; simp at this; omega
      have h2 : (φ t').1 = 0 := by
        have := hf t' ht'; ext i; have := congrArg (· i) this; simp at this; omega
      exact Prod.ext (h1.trans h2.symm) h
  calc 2 ^ n * T2.card ≤ 2 ^ n * Nat.card fN.ker := Nat.mul_le_mul_left _ hinj
    _ ≤ _ := hcard1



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

/-! GENERAL rank-one close (any rational elliptic curve E): an entire completed L-function Λ of analytic order 1
at s = 1, an entire normalization G with G(1) ≠ 0 matching E's L-series on Re s > 3/2, and rank E(ℚ) = 1
give WeakBSD E. This is the last link E5_weakBSD instantiates. -/

open HasseWeil

theorem weakBSD_of_order_one_rank_one (E : WeierstrassCurve.Affine ℚ) (Λ : ℂ → ℂ) (G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = 1)
    (hrank : Module.finrank ℤ E.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨fun s => Λ s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hG0 : meromorphicOrderAt G 1 = 0 := by
    first
    | exact (meromorphicOrderAt_eq_zero_iff (hG.analyticAt 1).meromorphicAt).mpr hG1
    | (rw [(hG.analyticAt 1).meromorphicOrderAt_eq]; simp [(hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1])
  have hmul : meromorphicOrderAt (fun s => Λ s * G s) 1 = meromorphicOrderAt Λ 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hG0, hrank]
  rfl


/-- THE FAMILY CLOSE (any rational elliptic curve with full 2-torsion): a 2-descent image of size ≤ 15, a
non-torsion point (rank ≥ 1), and an entire completed L-function of order 1 matching E's L-series give
WeakBSD E. E5 is the first instance; every rank-1 congruent curve y² = x³ − n²x is a candidate. -/
theorem weakBSD_of_descent15_and_order_one (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 15)
    (hpos : 1 ≤ Module.finrank ℤ E.Point)
    (Λ G : ℂ → ℂ) (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hrank : Module.finrank ℤ E.Point = 1 := by
    apply le_antisymm _ hpos
    have h1 := two_pow_finrank_mul_card_le E.Point T2 ht
    rw [hT] at h1
    have h2 := h1.trans hq
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  exact weakBSD_of_order_one_rank_one E Λ G hΛ hG hG1 hmatch hord hrank


theorem one_le_rank_of_nontorsion (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (P : E.Point) (hP : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0) :
    1 ≤ Module.finrank ℤ E.Point := by
  by_contra h
  push_neg at h
  have h0 : Module.finrank ℤ E.Point = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h0
  obtain ⟨a, ha0, ha⟩ := h0 P
  exact hP a ha0 ha

/-- THE FAMILY CLOSE (any rational curve): full 2-torsion, a 2-descent bound of 15 classes, ONE point of
infinite order, and an entire completed L-function of order 1 at s = 1 matched to E's L-series give WeakBSD E.
Every rank-one congruent-number curve with |Sel2| <= 16 reduces to: a point, and its kernel FE. -/
theorem weakBSD_of_descent15_point_order_one (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 15)
    (P : E.Point) (hP : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0)
    (Λ G : ℂ → ℂ) (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  weakBSD_of_descent15_and_order_one E T2 hT ht hq (one_le_rank_of_nontorsion E P hP)
    Λ G hΛ hG hG1 hmatch hord


/-- GENERAL witness link: if every torsion point of E is 2-torsion, any point with 2P ≠ 0 has infinite order.
For y² = x³ − n²x (torsion = E[2], all n) this turns the rank witness into ONE non-2-torsion point. -/
theorem nontorsion_of_torsion_le_two (E : WeierstrassCurve.Affine ℚ)
    (htor : ∀ Q : E.Point, (∃ n : ℤ, n ≠ 0 ∧ n • Q = 0) → (2 : ℤ) • Q = 0)
    (P : E.Point) (hP2 : (2 : ℤ) • P ≠ 0) : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0 := by
  intro n hn h
  exact hP2 (htor P ⟨n, hn, h⟩)

/-- THE FAMILY CLOSE, witness form: full 2-torsion, torsion = E[2], |E/2E| ≤ 15, one point with 2P ≠ 0,
an entire order-1 Λ matched to E's L-series ⇒ WeakBSD E. -/
theorem weakBSD_of_torsion2_descent15_order_one (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 15)
    (htor : ∀ Q : E.Point, (∃ n : ℤ, n ≠ 0 ∧ n • Q = 0) → (2 : ℤ) • Q = 0)
    (P : E.Point) (hP2 : (2 : ℤ) • P ≠ 0)
    (Λ G : ℂ → ℂ) (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hP := nontorsion_of_torsion_le_two E htor P hP2
  exact weakBSD_of_descent15_point_order_one E T2 hT ht hq P hP Λ G hΛ hG hG1 hmatch hord

#print axioms weakBSD_of_torsion2_descent15_order_one
