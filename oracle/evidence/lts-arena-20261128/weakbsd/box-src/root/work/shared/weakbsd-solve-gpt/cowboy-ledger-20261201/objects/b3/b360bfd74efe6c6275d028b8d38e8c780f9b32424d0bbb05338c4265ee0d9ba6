import EulerCorrection
/-! Central logarithmic residue for finite meromorphic order. -/
namespace Campaign2
open Complex Filter
open scoped Topology

theorem log_residue_limit (L : ℂ → ℂ) (n : ℤ)
    (hL : MeromorphicAt L 1) (hn : meromorphicOrderAt L 1 = n) :
    Tendsto (fun z : ℂ ↦ (z-1) * logDeriv L z) (𝓝[≠] 1) (𝓝 (n : ℂ)) := by
  obtain ⟨g,hg,hg0,he⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hn
  have he' : L =ᶠ[𝓝[≠] (1:ℂ)] (fun z ↦ (z-1)^n * g z) := by
    filter_upwards [he] with z hz
    simpa [smul_eq_mul] using hz
  have hlog := logDeriv_congr_nhdsNE he'
  have hgcont : ContinuousAt (logDeriv g) 1 :=
    (hg.deriv.div hg hg0).continuousAt
  have hsmall : Tendsto (fun z : ℂ ↦ (z-1)*logDeriv g z) (𝓝[≠] 1) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ ↦ z-1) (𝓝[≠] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ ↦ z-1) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have ht := h.mul (hgcont.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using ht
  have hlim : Tendsto (fun z : ℂ ↦ (n:ℂ) + (z-1)*logDeriv g z)
      (𝓝[≠] 1) (𝓝 (n:ℂ)) := by
    simpa using tendsto_const_nhds.add hsmall
  apply hlim.congr'
  have hnz : ∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ), z ≠ 1 := self_mem_nhdsWithin
  have hgn : ∀ᶠ z in 𝓝[≠] (1:ℂ), g z ≠ 0 :=
    (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlog,hnz,hgn,hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz hne hgz hga
  rw [hz]
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w-1) z := by fun_prop
  have hzpow : DifferentiableAt ℂ (fun w : ℂ ↦ (w-1)^n) z :=
    hd.zpow (Or.inl (sub_ne_zero.mpr hne))
  rw [logDeriv_mul (f := fun w : ℂ ↦ (w-1)^n) (g := g) z
    (zpow_ne_zero _ (sub_ne_zero.mpr hne)) hgz hzpow hga.differentiableAt,
    logDeriv_fun_zpow hd n]
  have hid : logDeriv (fun w : ℂ ↦ w-1) z = (z-1)⁻¹ := by
    simp [logDeriv, div_eq_mul_inv]
  rw [hid]
  field_simp [sub_ne_zero.mpr hne] <;> ring

theorem close_from_log_residue
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (n : ℤ) (hn : meromorphicOrderAt L 1 = n)
    (hr : Tendsto (fun z : ℂ ↦ (z-1)*logDeriv L z)
      (𝓝[≠] 1) (𝓝 (Module.finrank ℤ E.Point : ℂ))) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have he := tendsto_nhds_unique (log_residue_limit L n (hL.1 1) hn) hr
  have hn' : n = (Module.finrank ℤ E.Point : ℤ) := by exact_mod_cast he
  refine ⟨L,hL,?_⟩
  rw [hn,hn']
  rfl

#print axioms log_residue_limit
#print axioms close_from_log_residue
end Campaign2
