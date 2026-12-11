import Pre

namespace WeierstrassCurve.Affine

open HasseWeil Filter Topology

set_option maxHeartbeats 400000 in
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  have hM : HasMeromorphicContinuation E L := hA.hasMeromorphicContinuation
  have hent : AnalyticOnNhd ℂ L Set.univ := fun z _ => hA.1 z
  -- (1) the order of L at 1 is finite
  have hlim := LSeries.tendsto_atTop
    (f := ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ)) ?abscissa
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, 3 / 2 < s0 ∧ (E : WeierstrassCurve ℚ).LSeries s0 ≠ 0 := by
    have h1 : (((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ) 1) ≠ 0 := by
      have hmul : ((E : WeierstrassCurve ℚ).LFunction).IsMultiplicative := by
        apply ArithmeticFunction.isMultiplicative_eulerProduct
        intro p
        apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
        · -- residue field of the completion ≅ 𝓞_ℚ ⧸ p (finite): φ : 𝓞 → 𝓞_p → residue field is
          -- surjective (𝓞 dense in 𝓞_p, maximal ideal open) and its kernel is the maximal ideal p
          let φ : NumberField.RingOfIntegers ℚ →+* IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ) :=
            (IsLocalRing.residue _).comp (algebraMap _ _)
          have hsurj : Function.Surjective φ := ?residue_surjective
          have hle : p.asIdeal ≤ RingHom.ker φ := ?p_maps_to_zero
          have hker : RingHom.ker φ = p.asIdeal :=
            ((p.isMaximal).eq_of_le (RingHom.ker_ne_top φ) hle).symm
          haveI : Finite (NumberField.RingOfIntegers ℚ ⧸ p.asIdeal) :=
            Ideal.finiteQuotientOfFreeOfNeBot p.asIdeal p.ne_bot
          let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
          haveI : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
            Finite.of_equiv _ e.toEquiv
          haveI : Fintype (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
        · rw [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
          simp only [Units.val_one, inv_one]
      simp only [Function.comp_apply, hmul.map_one, Int.cast_one]
      exact one_ne_zero
    have hev := (hlim.eventually (isOpen_ne.mem_nhds h1)).and
      (eventually_gt_atTop (3 / 2 : ℝ))
    obtain ⟨s0, h1, h2⟩ := hev.exists
    refine ⟨s0, h2, ?_⟩
    unfold WeierstrassCurve.LSeries
    exact h1
  have hnz : L s0 ≠ 0 := by
    rw [hA.2 s0 (by rw [Complex.ofReal_re]; exact hs0.1)]; exact hs0.2
  have hnot : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hall := hent.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 1) htop
    exact hnz (hall (Set.mem_univ _))
  set r : ℕ := analyticOrderNatAt L 1 with hr
  have hord : analyticOrderAt L 1 = r := by
    rw [hr]; exact (Nat.cast_analyticOrderNatAt hnot).symm
  -- (2) rank = r
  haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
  have hlow : r ≤ Module.finrank ℤ E.Point := by
    rcases Nat.eq_zero_or_pos r with h0 | hr1
    · rw [h0]; exact Nat.zero_le _
    · have hind : ∃ P : Fin r → E.Point, LinearIndependent ℤ P := by
        rcases Nat.lt_or_ge r 2 with hr2 | hr2
        · -- r = 1: Gross-Zagier gives a Heegner point P with canonical height ĥ(P) = c·L'(E,1) ≠ 0;
          -- a point of nonzero height has infinite order, and one point of infinite order is
          -- ℤ-linearly independent
          have hr1' : r = 1 := by omega
          obtain ⟨P, hPinf⟩ : ∃ P : E.Point, addOrderOf P = 0 := ?heegner_infinite_order
          refine ⟨fun _ => P, ?_⟩
          -- one point of infinite order: c • P = 0 forces c = 0 (E(ℚ) has torsion, so argue by order)
          rw [linearIndependent_iff]
          intro l hl
          ext i
          have hsum : (l i) • P = 0 := by
            have := hl; rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
            have hsub : l.support ⊆ {i} := fun j _ => Finset.mem_singleton.mpr (Subsingleton.elim
              (α := Fin r) (by rw [hr1']; infer_instance) j i)
            rwa [Finset.sum_subset hsub (fun j hj hj' => by simp [Finsupp.notMem_support_iff.mp hj']),
              Finset.sum_singleton] at this
          by_contra hne
          have hfin : IsOfFinAddOrder P := by
            rcases Int.natAbs_pos.mpr hne with hpos
            refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨(l i).natAbs, hpos, ?_⟩
            rcases Int.natAbs_eq (l i) with h | h <;> [rw [h] at hsum; rw [h] at hsum] <;> simpa using hsum
          exact (addOrderOf_eq_zero_iff.mp hPinf) hfin
        · -- r ≥ 2: r points of the Mordell-Weil lattice whose height pairing has nonzero
          -- determinant (regulator ≠ 0) are independent
          have hreg : Point.regulator E ≠ 0 := ?regulator_ne_zero
          exact ?basis_from_regulator
      obtain ⟨P, hP⟩ := hind
      simpa using hP.fintype_card_le_finrank
  have hup : Module.finrank ℤ E.Point ≤ r := by
    -- 2-descent: 2^rank · #E[2] ≤ #(E/2E) (Mordell-Weil structure, B1 lemma on the 2-torsion
    -- finset), and #(E/2E) ≤ 2^r · #E[2] (Selmer bound against the analytic order)
    haveI : Finite {t : E.Point | (2 : ℤ) • t = 0} := ?two_torsion_finite
    let T2 : Finset E.Point := (Set.toFinite {t : E.Point | (2 : ℤ) • t = 0}).toFinset
    have hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0 := by intro t ht; simpa [T2] using ht
    have hlowB := B1.two_pow_finrank_mul_card_le E.Point T2 hT2
    have hsel : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤
        2 ^ r * T2.card := ?selmer_vs_order
    have hpos : 0 < T2.card := Finset.card_pos.mpr ⟨0, by simp [T2, Set.Finite.mem_toFinset]⟩
    have := hlowB.trans hsel
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (Nat.le_of_mul_le_mul_right this hpos)
  have hrank : Module.finrank ℤ E.Point = r := le_antisymm hup hlow
  have horder : meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
    rw [(hA.1 1).meromorphicOrderAt_eq, hord, hrank]; norm_cast
  refine ⟨L, hM, horder, ?sha, ?coeff⟩
  case sha =>
    -- (a) finite exponent: Sha ⊆ H¹(G_ℚ, E), every class of a profinite H¹ is torsion; a finitely
    --     generated torsion abelian group has a finite exponent
    have htors : AddMonoid.IsTorsion E.tateShafarevich := ?h1_torsion
    have hfg : AddGroup.FG E.tateShafarevich := ?sha_finitely_generated
    have hexp : AddMonoid.ExponentExists E.tateShafarevich := by
      obtain ⟨S, hS⟩ := hfg.out
      refine ⟨∏ s ∈ S, addOrderOf (s : E.tateShafarevich), ?_, ?_⟩
      · exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ => (htors s).addOrderOf_pos.ne')
      · intro x
        have hx : x ∈ AddSubgroup.closure (S : Set E.tateShafarevich) := by rw [hS]; trivial
        refine AddSubgroup.closure_induction (fun s hs => ?_) (by simp) (fun a b _ _ ha hb => by
          rw [smul_add, ha, hb, add_zero]) (fun a _ ha => by rw [smul_neg, ha, neg_zero]) hx
        exact (Finset.dvd_prod_of_mem _ hs).elim fun k hk => by
          rw [hk, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
    obtain ⟨n, hn, hkill⟩ := hexp
    -- (b) Sha[n] is the image of the finite n-Selmer group (0 → E/nE → Sel_n → Sha[n] → 0)
    -- the finite target: Stoll's number-field Selmer group ℚ(S, n), S = bad primes ∪ primes over n,
    -- finite by finite_selmerGroup (ℤ is a PID and ℤˣ is finite); the descent coboundary maps the
    -- product of such groups over the 2-torsion field onto Sha[n]
    let Sbad : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) := ?bad_primes
    have hSfin : Sbad.Finite := ?bad_primes_finite
    haveI : NeZero n := ⟨hn.ne'⟩
    haveI hSelFin := IsDedekindDomain.finite_selmerGroup (NumberField.RingOfIntegers ℚ) (K := ℚ)
      (S := Sbad) (n := n) hSfin
    have hsel : ∃ f : IsDedekindDomain.selmerGroup (K := ℚ) (S := Sbad) (n := n) →
        {x : E.tateShafarevich // n • x = 0}, Function.Surjective f := ?coboundary_onto
    obtain ⟨f, hf⟩ := hsel
    have htors_fin : Set.Finite {x : E.tateShafarevich | n • x = 0} := by
      haveI : Finite {x : E.tateShafarevich // n • x = 0} := Finite.of_surjective f hf
      exact Set.finite_coe_iff.mp ‹Finite {x : E.tateShafarevich // n • x = 0}›
    have huniv : (Set.univ : Set E.tateShafarevich) = {x | n • x = 0} := by
      ext x; simp [hkill x]
    rw [← Set.finite_univ_iff, huniv]
    exact htors_fin
  case coeff =>
    have hlead : meromorphicTrailingCoeffAt L 1 =
        (iteratedDeriv r L 1) / (r.factorial : ℂ) := ?taylor_leading
    rw [hlead]
    exact ?bsd_formula
  case abscissa =>
    exact lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le (s := 3) ?summable3) ?lt_top

end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.fullBSD_Q
