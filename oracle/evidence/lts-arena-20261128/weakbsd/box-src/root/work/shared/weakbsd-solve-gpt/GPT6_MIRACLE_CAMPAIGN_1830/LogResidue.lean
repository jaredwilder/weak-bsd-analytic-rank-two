import LogProbe
/-! Full integer-order meromorphic logarithmic-residue certificate. -/
namespace GPT6MiracleLog
open Filter
open scoped Topology

theorem residue_from_factor (n : ℤ) (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0) :
    Tendsto (fun z : ℂ =>
      (z-1) * logDeriv (fun w : ℂ => (w-1)^n * g w) z)
      (𝓝[≠] (1:ℂ)) (𝓝 (n:ℂ)) := by
  have hgn : ∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ), g z ≠ 0 :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hg1
  have hgd : ∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ), DifferentiableAt ℂ g z := by
    filter_upwards [hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with z h
    exact h.differentiableAt
  have hzne : ∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ), z ≠ 1 :=
    self_mem_nhdsWithin
  have hlog : ContinuousAt (logDeriv g) 1 := by
    change ContinuousAt (fun z : ℂ => deriv g z / g z) 1
    exact hg.deriv.continuousAt.div hg.continuousAt hg1
  have hscaled :
      Tendsto (fun z : ℂ => (z-1) * logDeriv g z)
        (𝓝[≠] (1:ℂ)) (𝓝 (0:ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ => (z-1) * logDeriv g z) 1 :=
      (continuousAt_id.sub continuousAt_const).mul hlog
    have ht := hc.tendsto.mono_left
      (show 𝓝[≠] (1:ℂ) ≤ 𝓝 (1:ℂ) from nhdsWithin_le_nhds)
    simpa using ht
  have he :
      (fun z : ℂ => (z-1) *
        logDeriv (fun w : ℂ => (w-1)^n * g w) z)
      =ᶠ[𝓝[≠] (1:ℂ)]
      (fun z : ℂ => (n:ℂ) + (z-1) * logDeriv g z) := by
    filter_upwards [hgn, hgd, hzne] with z hgz hdz hz
    have hnon : (z-1)^n ≠ 0 :=
      zpow_ne_zero _ (sub_ne_zero.mpr hz)
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => (w-1)^n) z := by
      have hd : DifferentiableAt ℂ (fun w : ℂ => w-1) z := by fun_prop
      exact hd.zpow (Or.inl (sub_ne_zero.mpr hz))
    rw [logDeriv_mul z hnon hgz hdiff hdz,
      logDeriv_zpow_shift]
    have hden : z-1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp
    all_goals ring
  have ht := (tendsto_const_nhds (x := (n : ℂ))).add hscaled
  have ht' : Tendsto (fun z : ℂ =>
      (n:ℂ) + (z-1) * logDeriv g z)
      (𝓝[≠] (1:ℂ)) (𝓝 (n:ℂ)) := by
    simpa using ht
  exact ht'.congr' he.symm

#print axioms residue_from_factor
end GPT6MiracleLog

namespace GPT6MiracleLog
open Filter
open scoped Topology

theorem meromorphic_log_residue (F : ℂ → ℂ)
    (hF : MeromorphicAt F 1) (m : ℤ)
    (hm : meromorphicOrderAt F 1 = m) :
    Tendsto (fun z : ℂ => (z-1) * logDeriv F z)
      (𝓝[≠] (1:ℂ)) (𝓝 (m:ℂ)) := by
  obtain ⟨g, hg, hg1, he⟩ := (meromorphicOrderAt_eq_int_iff hF).mp hm
  have he' : F =ᶠ[𝓝[≠] (1:ℂ)]
      (fun z : ℂ => (z-1)^m * g z) := by
    filter_upwards [he] with z hz
    simpa [smul_eq_mul] using hz
  have hld := logDeriv_congr_nhdsNE he'
  have he'' :
      (fun z : ℂ => (z-1) * logDeriv F z)
      =ᶠ[𝓝[≠] (1:ℂ)]
      (fun z : ℂ => (z-1) *
        logDeriv (fun w : ℂ => (w-1)^m * g w) z) := by
    filter_upwards [hld] with z hz
    simp [hz]
  exact (residue_from_factor m g hg hg1).congr' he''.symm

#print axioms meromorphic_log_residue
end GPT6MiracleLog
