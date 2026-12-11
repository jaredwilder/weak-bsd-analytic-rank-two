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
  -- order of L at 1 is finite: the L-series tends to a_1 = 1 as s -> +infinity
  have hlim := LSeries.tendsto_atTop
    (f := ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ)) ?abscissa
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, 3 / 2 < s0 ∧ (E : WeierstrassCurve ℚ).LSeries s0 ≠ 0 := by
    have h1 : (((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ) 1) ≠ 0 := by
      -- a_1 of an Euler product of multiplicative local factors is 1
      have hmul : ((E : WeierstrassCurve ℚ).LFunction).IsMultiplicative :=
        ArithmeticFunction.isMultiplicative_eulerProduct _ (fun p => ?locmult)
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
  have hweak : NumberField.WeakBSD E :=
    weakBSD_rank_of_descent' E r ⟨L, hM, hA.1 1, hord⟩ ?pos ?T2 ?card ?tors ?desc
  obtain ⟨L', hM', hord'⟩ := hweak
  have hLL : meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 :=
    meromorphicOrderAt_congr (HasMeromorphicContinuation.unique hM hM' 1)
  refine ⟨L, hM, hLL.trans hord', ?sha, ?coeff⟩
  case sha =>
    -- Sha is finite: it has a finite exponent n, and its n-torsion is finite (it embeds in the
    -- finite n-Selmer group); a group of exponent n equal to its n-torsion is then finite.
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
