import Pre

namespace WeierstrassCurve.Affine

open HasseWeil Filter Topology

set_option maxHeartbeats 400000 in
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  have hM : HasMeromorphicContinuation E L := hA.hasMeromorphicContinuation
  have hent : AnalyticOnNhd ℂ L Set.univ := fun z _ => hA.1 z
  -- (1) the order of L at 1 is finite: L = L-series on Re s > 3/2, the L-series tends to a_1 = 1
  -- finite abscissa: |a_n| ≤ C n (from |a_p| ≤ p + 1, the point count over F_p, and multiplicativity),
  -- so the L-series is absolutely summable at s = 3 and the abscissa is ≤ 3 < ⊤
  -- |a_n| ≤ C n (point counts) gives absolute summability at s = 3, so the abscissa is ≤ 3 < ⊤
  have hlim := LSeries.tendsto_atTop
    (f := ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ)) ?abscissa
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, 3 / 2 < s0 ∧ (E : WeierstrassCurve ℚ).LSeries s0 ≠ 0 := by
    set_option maxHeartbeats 300000 in
    have h1 : (((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ) 1) ≠ 0 := by
      have hmul : ((E : WeierstrassCurve ℚ).LFunction).IsMultiplicative := by
        apply ArithmeticFunction.isMultiplicative_eulerProduct
        intro p
        apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
        · haveI : Fintype (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
            Fintype.ofFinite _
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
  set_option maxHeartbeats 300000 in
  have hnot : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hall := hent.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 1) htop
    exact hnz (hall (Set.mem_univ _))
  set r : ℕ := analyticOrderNatAt L 1 with hr
  have hord : analyticOrderAt L 1 = r := by
    rw [hr]; exact (Nat.cast_analyticOrderNatAt hnot).symm
  -- (2) rank = r: lower bound from r independent rational points, upper bound from descent
  set_option maxHeartbeats 300000 in
  have hlow : r ≤ Module.finrank ℤ E.Point := by
    rcases Nat.eq_zero_or_pos r with h0 | hr1
    · rw [h0]; exact Nat.zero_le _
    · have hind : ∃ P : Fin r → E.Point, LinearIndependent ℤ P := ?points
      obtain ⟨P, hP⟩ := hind
      simpa using hP.fintype_card_le_finrank
  set_option maxHeartbeats 300000 in
  have hup : Module.finrank ℤ E.Point ≤ r := by
    -- E(ℚ)/2E(ℚ) injects into the 2-Selmer group (Kummer map, kernel 2E(ℚ)); with Mordell-Weil
    -- E(ℚ) ≅ ℤ^rank ⊕ T this gives 2^rank ≤ #Sel₂ / #E(ℚ)[2]; and #Sel₂ / #E(ℚ)[2] ≤ 2^r
    haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
    have hsel : ∃ S : ℕ, 2 ^ Module.finrank ℤ E.Point ≤ S ∧ S ≤ 2 ^ r := by
      refine ⟨Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) /
          Nat.card {t : E.Point // (2 : ℤ) • t = 0}, ?kummer_lower, ?selmer_vs_order⟩
    obtain ⟨S, h1, h2⟩ := hsel
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h1.trans h2)
  have hrank : Module.finrank ℤ E.Point = r := le_antisymm hup hlow
  have horder : meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
    rw [(hA.1 1).meromorphicOrderAt_eq, hord, hrank]; norm_cast
  refine ⟨L, hM, horder, ?sha, ?coeff⟩
  case sha =>
    -- Sha finite: finite exponent n, and Sha[n] finite (embeds in the finite n-Selmer group)
    have hexp : AddMonoid.ExponentExists E.tateShafarevich := ?exponent
    obtain ⟨n, hn, hkill⟩ := hexp
    have htors_fin : Set.Finite {x : E.tateShafarevich | n • x = 0} := ?selmer_bound
    have huniv : (Set.univ : Set E.tateShafarevich) = {x | n • x = 0} := by
      ext x; simp [hkill x]
    rw [← Set.finite_univ_iff, huniv]
    exact htors_fin
  case coeff =>
    -- the leading Taylor coefficient of L at 1, L^(r)(1)/r!, equals Ω·Reg·#Sha·∏c_v / #T²
    have hlead : meromorphicTrailingCoeffAt L 1 =
        (iteratedDeriv r L 1) / (r.factorial : ℂ) := ?taylor_leading
    rw [hlead]
    exact ?bsd_formula

  case abscissa =>
    -- |a_n| <= C n (point counts) gives absolute summability at s = 3, so the abscissa is <= 3 < top
    exact lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le (s := 3) ?summable3) ?lt_top
end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.fullBSD_Q
