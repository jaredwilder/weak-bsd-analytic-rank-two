import FearlessDual
import GPTMordellWeilAudit
import Mathlib
/-! Scale ratios remove the unknown leading coefficient from a rank certificate. -/
namespace FearlessMeromorphic
open Filter
open scoped Topology

theorem dyadic_meromorphic_limit (F : ℂ → ℂ) (m : ℤ)
    (hf : MeromorphicAt F 1) (hm : meromorphicOrderAt F 1 = m) :
    Tendsto (fun z : ℂ => F z / F (1 + (z-1)/2))
      (𝓝[≠] (1:ℂ)) (𝓝 ((2:ℂ)^m)) := by
  obtain ⟨g,hg,hg0,he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  let T : ℂ → ℂ := fun z => 1+(z-1)/2
  have hT : ContinuousAt T 1 := by unfold T; fun_prop
  have hT1 : T 1 = 1 := by simp [T]
  have hT' : Tendsto T (𝓝[≠] (1:ℂ)) (𝓝 (1:ℂ)) := by
    have hh := hT.continuousWithinAt (s := ({1}:Set ℂ)ᶜ)
    change Tendsto T (𝓝[≠] (1:ℂ)) (𝓝 (T 1)) at hh
    rwa [hT1] at hh
  have hTne : ∀ᶠ z in 𝓝[≠] (1:ℂ), T z ≠ 1 := by
    filter_upwards [(show ∀ᶠ z in 𝓝[≠] (1:ℂ), z ≠ 1 from self_mem_nhdsWithin)] with z hz
    intro h
    apply hz
    dsimp [T] at h
    linear_combination 2*h
  have hTpunct : Tendsto T (𝓝[≠] (1:ℂ)) (𝓝[≠] (1:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT', hTne⟩
  have hg1 : Tendsto g (𝓝[≠] (1:ℂ)) (𝓝 (g 1)) := hg.continuousAt.continuousWithinAt
  have hg2 : Tendsto (fun z => g (T z)) (𝓝[≠] (1:ℂ)) (𝓝 (g 1)) :=
    hg.continuousAt.tendsto.comp hT'
  have hg2ne : ∀ᶠ z in 𝓝[≠] (1:ℂ), g (T z) ≠ 0 :=
    hg2.eventually_ne hg0
  have hh : Tendsto (fun z => (2:ℂ)^m * (g z / g (T z)))
      (𝓝[≠] (1:ℂ)) (𝓝 ((2:ℂ)^m)) := by
    have h := (hg1.div hg2 hg0).const_mul ((2:ℂ)^m)
    simpa [div_self hg0] using h
  apply hh.congr'
  filter_upwards [he, hTpunct.eventually he,
    hg2ne, (show ∀ᶠ z in 𝓝[≠] (1:ℂ), z ≠ 1 from self_mem_nhdsWithin)] with z hz htz hgtn hzne
  simp only [smul_eq_mul] at hz htz
  rw [hz, htz]
  have h0 : z-1 ≠ 0 := sub_ne_zero.mpr hzne
  have hTz : T z - 1 = (z-1)/2 := by dsimp [T]; ring
  rw [hTz, div_zpow]
  have hp0 : (z-1)^m ≠ 0 := zpow_ne_zero _ h0
  have h2 : (2:ℂ)^m ≠ 0 := zpow_ne_zero _ (by norm_num)
  field_simp


theorem meromorphic_band_iff (F : ℂ → ℂ) (r : ℕ)
    (l : Filter ℂ) [l.NeBot] (hl : l ≤ 𝓝[≠] (1:ℂ))
    (hf : MeromorphicAt F 1) :
    meromorphicOrderAt F 1 = r ↔
      ∀ᶠ z : ℂ in l,
        (3/4:ℝ)*2^r ≤ ‖F z / F (1 + (z-1)/2)‖ ∧
        ‖F z / F (1 + (z-1)/2)‖ ≤ (3/2:ℝ)*2^r := by
  constructor
  · intro hm
    have hm' : meromorphicOrderAt F 1 = ((r:ℤ):WithTop ℤ) := hm
    have ht := ((dyadic_meromorphic_limit F (r:ℤ) hf hm').mono_left hl).norm
    simp only [zpow_natCast, norm_pow, Complex.norm_ofNat] at ht
    have hp : (0:ℝ) < 2^r := by positivity
    have hlo := (tendsto_order.mp ht).1 ((3/4:ℝ)*2^r) (by linarith)
    have hhi := (tendsto_order.mp ht).2 ((3/2:ℝ)*2^r) (by linarith)
    filter_upwards [hlo,hhi] with z h1 h2
    exact ⟨h1.le,h2.le⟩
  · intro hb
    cases hm : meromorphicOrderAt F 1 with
    | top =>
      have hz := meromorphicOrderAt_eq_top_iff.mp hm
      have hc : ∀ᶠ z in l, False := by
        filter_upwards [hz.filter_mono hl, hb] with z hz h
        rw [hz, zero_div, norm_zero] at h
        have hp : (0:ℝ) < (3/4:ℝ)*2^r := by positivity
        exact (not_le_of_gt hp) h.1
      exact False.elim hc.exists.choose_spec
    | coe m =>
      have ht := ((dyadic_meromorphic_limit F m hf hm).mono_left hl).norm
      simp only [norm_zpow, Complex.norm_ofNat] at ht
      have hlo : (3/4:ℝ)*2^r ≤ (2:ℝ)^m :=
        ge_of_tendsto ht (hb.mono fun _ hz => hz.1)
      have hhi : (2:ℝ)^m ≤ (3/2:ℝ)*2^r :=
        le_of_tendsto ht (hb.mono fun _ hz => hz.2)
      have hpos : (0:ℝ) < 2^r := by positivity
      have hmr : m = (r:ℤ) := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h | h
        · have hp : (2:ℝ)^(m+1) ≤ 2^(r:ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          rw [zpow_add₀ (by norm_num), zpow_one, zpow_natCast] at hp
          linarith
        · have hp : (2:ℝ)^((r:ℤ)+1) ≤ 2^m :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          rw [zpow_add₀ (by norm_num), zpow_one, zpow_natCast] at hp
          linarith
      rw [hmr]
      rfl

#print axioms dyadic_meromorphic_limit
#print axioms meromorphic_band_iff
end FearlessMeromorphic
