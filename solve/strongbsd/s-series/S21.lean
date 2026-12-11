import Pre

theorem weakBSD_rank_of_descent' (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℕ)
    (hL : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = r) (hpos : r ≤ Module.finrank ℤ E.Point)
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hdesc : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 4 * 2 ^ r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hrank : Module.finrank ℤ E.Point = r := by
    apply le_antisymm _ hpos
    haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
    have h1 := B1.two_pow_finrank_mul_card_le E.Point T2 ht
    rw [hT] at h1
    have h2 : 2 ^ Module.finrank ℤ E.Point ≤ 2 ^ r := by
      have := h1.trans hdesc
      omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  obtain ⟨L, hc, hLa, hord⟩ := hL
  refine ⟨L, hc, ?_⟩
  rw [hLa.meromorphicOrderAt_eq, hord, hrank]
  rfl

namespace WeierstrassCurve.Affine

open HasseWeil Filter Topology

attribute [local instance] mordell_weil_Q

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  have hM : HasMeromorphicContinuation E L := hA.hasMeromorphicContinuation
  have hent : AnalyticOnNhd ℂ L Set.univ := fun z _ => hA.1 z
  have hlim := LSeries.tendsto_atTop
    (f := ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ)) ?abscissa
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, 3 / 2 < s0 ∧ (E : WeierstrassCurve ℚ).LSeries s0 ≠ 0 := by
    have h1 : (((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ) 1) ≠ 0 := by
      -- a_1 of an Euler product of multiplicative local factors is 1; each local factor is
      -- ofPowerSeries q f with q = #residue field (a prime power) and f = invOfUnit P 1 (constant term 1)
      have hmul : ((E : WeierstrassCurve ℚ).LFunction).IsMultiplicative := by
        apply ArithmeticFunction.isMultiplicative_eulerProduct
        intro p
        apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
        · exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
        · simp [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
      simp [Function.comp, hmul.map_one]
    have hev := (hlim.eventually (isOpen_ne.mem_nhds h1)).and
      (eventually_gt_atTop (3 / 2 : ℝ))
    obtain ⟨s0, h1, h2⟩ := hev.exists
    exact ⟨s0, h2, h1⟩
  have hnz : L s0 ≠ 0 := by
    rw [hA.2 s0 (by simpa using hs0.1)]; exact hs0.2
  have hnot : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hall := hent.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 1) htop
    exact hnz (hall (Set.mem_univ _))
  set r : ℕ := analyticOrderNatAt L 1 with hr
  have hord : analyticOrderAt L 1 = r := by
    rw [hr]; exact (Nat.cast_analyticOrderNatAt hnot).symm
  -- the descent inputs: r ≤ rank, four rational 2-torsion points, and #E(ℚ)/2E(ℚ) ≤ 4·2^r
  have hpos : r ≤ Module.finrank ℤ E.Point := by
    rcases Nat.eq_zero_or_pos r with h0 | hr1
    · rw [h0]; exact Nat.zero_le _
    · -- r ≥ 1: r independent rational points of infinite order (Heegner points / Gross-Zagier when r = 1)
      have hind : ∃ P : Fin r → E.Point, LinearIndependent ℤ P := ?points
      obtain ⟨P, hP⟩ := hind
      simpa using hP.fintype_card_le_finrank
  -- 2-torsion of E(ℚ): the subgroup killed by 2
  let T2 : Finset E.Point := (Set.toFinite {t : E.Point | (2 : ℤ) • t = 0}).toFinset
  have hT2tors : ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
    intro t ht; simpa [T2] using ht
  have hT2card : T2.card = 4 := ?two_torsion_full
  have hweak : NumberField.WeakBSD E :=
    weakBSD_rank_of_descent' E r ⟨L, hM, hA.1 1, hord⟩ hpos T2 hT2card hT2tors (by
      -- #E/2E = 2^rank * #(T/2T) by Mordell-Weil structure, #(T/2T) ≤ #T[2] ≤ 4, and rank ≤ r
      have hstruct : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range)
          ≤ 4 * 2 ^ Module.finrank ℤ E.Point := by
        have h1 := B1.two_pow_finrank_mul_card_le E.Point T2 hT2tors
        rw [hT2card] at h1
        have heq : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range)
            = 2 ^ Module.finrank ℤ E.Point * Nat.card (AddCommGroup.torsion E.Point ⧸
              (zsmulAddGroupHom (α := AddCommGroup.torsion E.Point) 2).range) := ?mw_structure
        have htors4 : Nat.card (AddCommGroup.torsion E.Point ⧸
              (zsmulAddGroupHom (α := AddCommGroup.torsion E.Point) 2).range) ≤ 4 := ?torsion_two
        rw [heq]; nlinarith [Nat.one_le_two_pow (n := Module.finrank ℤ E.Point)]
      have hrank_le : Module.finrank ℤ E.Point ≤ r := ?rank_upper
      calc _ ≤ 4 * 2 ^ Module.finrank ℤ E.Point := hstruct
        _ ≤ 4 * 2 ^ r := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) hrank_le))
  obtain ⟨L', hM', hord'⟩ := hweak
  have hLL : meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 :=
    meromorphicOrderAt_congr (HasMeromorphicContinuation.unique hM hM' 1)
  refine ⟨L, hM, hLL.trans hord', ?sha, ?coeff⟩
  case sha =>
    have hexp : AddMonoid.ExponentExists E.tateShafarevich := ?exponent
    obtain ⟨n, hn, hkill⟩ := hexp
    have htors_fin : Set.Finite {x : E.tateShafarevich | n • x = 0} := ?selmer_bound
    have huniv : (Set.univ : Set E.tateShafarevich) = {x | n • x = 0} := by
      ext x; simp [hkill x]
    rw [← Set.finite_univ_iff, huniv]
    exact htors_fin
  case coeff =>
    unfold NumberField.bsdQuotient
    rw [meromorphicTrailingCoeffAt]
    simp

end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.fullBSD_Q
