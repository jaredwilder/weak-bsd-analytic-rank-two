import GPTConsolidatedFinalCore

/-! Normalization lemma extracted from R3.H1.R3, credited to @rorcores and @carterleffen; finite central order independently rechecked. -/
namespace GPTConsolidatedNormalization
open Complex Filter
open scoped Topology
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The local Euler factor of a Weierstrass curve is a multiplicative arithmetic function,
whether or not the residue field is finite. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The first coefficient of the L-function of a Weierstrass curve is `1`. -/
theorem LFunction_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  have h : W.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    exact ArithmeticFunction.isMultiplicative_eulerProduct _
      fun p ↦ isMultiplicative_localEulerFactor _ _
  exact h.map_one


theorem finite_central_order (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L) :
    ∃ n : ℕ, analyticOrderAt L 1 = n := by
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have hsum : LSeriesSummable a 2 :=
    GPTAbsoluteConvergence E 2 (by norm_num)
  have hs : LSeries.abscissaOfAbsConv a < ⊤ :=
    hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have ha : a 1 ≠ 0 := by simp [a,LFunction_one]
  have hn : analyticOrderAt L 1 ≠ ⊤ := by
    intro ht
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hL.1).mp ht
    have hev : (fun t : ℝ => LSeries a (t : ℂ)) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with t ht
      change E.LSeries (t : ℂ) = 0
      rw [← hL.2 (t : ℂ) (by simpa using ht), hz]
      rfl
    have hlim := LSeries.tendsto_atTop hs
    have hzlim : Tendsto (fun t : ℝ => LSeries a (t : ℂ)) atTop (nhds 0) :=
      tendsto_const_nhds.congr' hev.symm
    exact ha (tendsto_nhds_unique hlim hzlim)
  cases h : analyticOrderAt L 1 with
  | top => exact False.elim (hn h)
  | coe n => exact ⟨n,rfl⟩

theorem finite_meromorphic_order (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L) :
    ∃ n : ℕ, meromorphicOrderAt L 1 = n := by
  obtain ⟨n,hn⟩ := finite_central_order E L hL
  refine ⟨n,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,hn]
  rfl

#print axioms LFunction_one
#print axioms finite_central_order
#print axioms finite_meromorphic_order
end GPTConsolidatedNormalization
