import ClearingPatch
/-! Global meromorphic continuation can be glued from agreement only on
the smaller half-plane Re(s)>2. No analytic continuation of the model is required. -/
namespace Campaign2
open Complex Filter
open scoped Topology

theorem elliptic_analytic_right (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (z : ℂ) (hz : 3/2 < z.re) : AnalyticAt ℂ E.LSeries z := by
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have h : LSeries.abscissaOfAbsConv a ≤ ((3/2:ℝ):EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact GPTAbsoluteConvergence E y (by simpa using hy)
  exact LSeries_analyticOnNhd a z (h.trans_lt (EReal.coe_lt_coe_iff.mpr hz))

theorem right_germ_agree (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (hM : Meromorphic M)
    (hmatch : ∀ z : ℂ, 2 < z.re → M z = E.LSeries z)
    (z : ℂ) (hz : 3/2 < z.re) :
    M =ᶠ[𝓝[≠] z] E.LSeries := by
  let H : Set ℂ := {z | 3/2 < z.re}
  have hf : MeromorphicOn (M - E.LSeries) H := by
    intro x hx
    exact (hM x).sub (elliptic_analytic_right E x hx).meromorphicAt
  have hc : IsPreconnected H := (convex_halfSpace_re_gt (3/2)).isPreconnected
  have h3 : meromorphicOrderAt (M - E.LSeries) 3 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [Filter.eventually_of_mem
      (nhdsWithin_le_nhds ((Complex.isOpen_re_gt 2).mem_nhds (by norm_num : 2 < (3:ℂ).re)))
      (fun z hz ↦ hz)] with x hx
    exact sub_eq_zero.mpr (hmatch x hx)
  have htop : meromorphicOrderAt (M - E.LSeries) z = ⊤ := by
    by_contra hn
    exact (hf.meromorphicOrderAt_ne_top_of_isPreconnected hc hz (by norm_num [H]) hn) h3
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop] with x hx
  exact sub_eq_zero.mp hx

theorem patch_from_right
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (hM : Meromorphic M)
    (hmatch : ∀ z : ℂ, 2 < z.re → M z = E.LSeries z) :
    ∃ Lpatched : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E Lpatched ∧
      meromorphicOrderAt Lpatched 1 = meromorphicOrderAt M 1 := by
  let Lpatched : ℂ → ℂ := fun z ↦ if 3/2 < z.re then E.LSeries z else M z
  have hlocal (x : ℂ) : M =ᶠ[𝓝[≠] x] Lpatched := by
    filter_upwards [(hM x).eventually_analyticAt] with z hza
    by_cases hz : 3/2 < z.re
    · have hlim := right_germ_agree E M hM hmatch z hz
      have ha := hza.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({z}:Set ℂ)ᶜ))
      have hb := (elliptic_analytic_right E z hz).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({z}:Set ℂ)ᶜ))
      have he := tendsto_nhds_unique ha (hb.congr' hlim.symm)
      simpa [Lpatched,hz] using he
    · simp [Lpatched,hz]
  exact ⟨Lpatched,⟨fun x ↦ (hM x).congr (hlocal x),fun z hz ↦ if_pos hz⟩,
    (meromorphicOrderAt_congr (hlocal 1)).symm⟩

#print axioms elliptic_analytic_right
#print axioms right_germ_agree
#print axioms patch_from_right
end Campaign2
