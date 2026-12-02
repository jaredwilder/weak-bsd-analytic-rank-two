import Residue
/-! Remove the analytic-continuation assumption from the finite-order argument. -/
namespace Campaign2
open Complex Filter
open scoped Topology

theorem finite_meromorphic_order_all
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ n : ℤ, meromorphicOrderAt L 1 = n := by
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have hsum : LSeriesSummable a 2 := GPTAbsoluteConvergence E 2 (by norm_num)
  have hs : LSeries.abscissaOfAbsConv a < ⊤ :=
    hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have ha : a 1 = 1 := by simp [a,GPTConsolidatedNormalization.LFunction_one]
  have hlim := LSeries.tendsto_atTop hs
  rw [ha] at hlim
  have hn : meromorphicOrderAt L 1 ≠ ⊤ := by
    intro ht
    have hz : ∀ z : ℂ, meromorphicOrderAt L z = ⊤ := by
      intro z
      by_contra h
      exact ((hL.1.exists_meromorphicOrderAt_ne_top_iff_forall).mp ⟨z,h⟩ 1) ht
    have hev : (fun t : ℝ ↦ LSeries a (t:ℂ)) =ᶠ[atTop] (fun _ ↦ 0) := by
      filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht
      have ht' : 3/2 < (t:ℂ).re := by simp; linarith
      have hab : LSeries.abscissaOfAbsConv a < ((t:ℂ).re:EReal) := by
        apply hsum.abscissaOfAbsConv_le.trans_lt
        exact EReal.coe_lt_coe_iff.mpr (by simpa using ht)
      have han := LSeries_analyticOnNhd a _ hab
      have hzero : LSeries a =ᶠ[𝓝[≠] (t:ℂ)] 0 := by
        have hleft := (meromorphicOrderAt_eq_top_iff.mp (hz (t:ℂ)))
        have hright : ∀ᶠ z : ℂ in 𝓝[≠] (t:ℂ), 3/2 < z.re :=
          Filter.eventually_of_mem (nhdsWithin_le_nhds ((Complex.isOpen_re_gt (3/2)).mem_nhds ht')) (fun _ hz ↦ hz)
        filter_upwards [hleft,hright] with z h1 h2
        change E.LSeries z = 0
        rw [← hL.2 z h2]
        exact h1
      have hlim0 : Tendsto (LSeries a) (𝓝[≠] (t:ℂ)) (𝓝 0) :=
        tendsto_const_nhds.congr' hzero.symm
      exact tendsto_nhds_unique
        (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim0
    have hlim0 : Tendsto (fun t : ℝ ↦ LSeries a (t:ℂ)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' hev.symm
    exact one_ne_zero (tendsto_nhds_unique hlim hlim0)
  lift meromorphicOrderAt L 1 to ℤ using hn with n he
  exact ⟨n,rfl⟩

theorem weakBSD_iff_log_residue
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
        Tendsto (fun z : ℂ ↦ (z-1)*logDeriv L z)
          (𝓝[≠] 1) (𝓝 (Module.finrank ℤ E.Point : ℂ)) := by
  constructor
  · rintro ⟨L,hL,hr⟩
    refine ⟨L,hL,?_⟩
    have h : meromorphicOrderAt L 1 = ((Module.finrank ℤ E.Point : ℤ) : WithTop ℤ) := by
      exact_mod_cast hr
    simpa using log_residue_limit L (Module.finrank ℤ E.Point : ℤ) (hL.1 1) h
  · rintro ⟨L,hL,hr⟩
    obtain ⟨n,hn⟩ := finite_meromorphic_order_all E L hL
    exact close_from_log_residue E L hL n hn hr

#print axioms finite_meromorphic_order_all
#print axioms weakBSD_iff_log_residue
end Campaign2
