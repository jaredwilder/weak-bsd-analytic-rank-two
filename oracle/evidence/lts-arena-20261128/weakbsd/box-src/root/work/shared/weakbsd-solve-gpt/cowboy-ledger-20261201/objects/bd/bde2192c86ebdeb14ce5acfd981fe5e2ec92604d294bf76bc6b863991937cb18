import FormalConjectures.Millennium.BSD
import Mathlib
/-! Scale ratios remove the unknown leading coefficient from a rank certificate. -/
namespace FearlessScale
open Filter
open scoped Topology

theorem dyadic_ratio_limit (F : ℂ → ℂ) (m : ℕ)
    (hf : AnalyticAt ℂ F 1) (hm : analyticOrderAt F 1 = m) :
    Tendsto (fun z : ℂ => F z / F (1 + (z-1)/2))
      (𝓝[≠] (1:ℂ)) (𝓝 ((2:ℂ)^m)) := by
  obtain ⟨g,hg,hg0,he⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  let T : ℂ → ℂ := fun z => 1+(z-1)/2
  have hT : ContinuousAt T 1 := by unfold T; fun_prop
  have hT1 : T 1 = 1 := by simp [T]
  have hT' : Tendsto T (𝓝[≠] (1:ℂ)) (𝓝 (1:ℂ)) := by
    have hh := hT.continuousWithinAt (s := ({1}:Set ℂ)ᶜ)
    change Tendsto T (𝓝[≠] (1:ℂ)) (𝓝 (T 1)) at hh
    rwa [hT1] at hh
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
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hT'.eventually he,
    hg2ne, (show ∀ᶠ z in 𝓝[≠] (1:ℂ), z ≠ 1 from self_mem_nhdsWithin)] with z hz htz hgtn hzne
  simp only [smul_eq_mul] at hz htz
  rw [hz, htz]
  have h0 : z-1 ≠ 0 := sub_ne_zero.mpr hzne
  have hTz : T z - 1 = (z-1)/2 := by dsimp [T]; ring
  rw [hTz, div_pow]
  field_simp

theorem dyadic_certificate (F : ℂ → ℂ) (r : ℕ)
    (hf : AnalyticAt ℂ F 1)
    (ht : Tendsto (fun z : ℂ => F z / F (1 + (z-1)/2))
      (𝓝[≠] (1:ℂ)) (𝓝 ((2:ℂ)^r))) :
    analyticOrderAt F 1 = r := by
  cases hm : analyticOrderAt F 1 with
  | top =>
    have hz := analyticOrderAt_eq_top.mp hm
    have he : (fun z : ℂ => F z / F (1 + (z-1)/2)) =ᶠ[𝓝[≠] (1:ℂ)] fun _ => 0 := by
      filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with z hz
      simp [hz]
    exact False.elim (pow_ne_zero r (by norm_num) (tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)))
  | coe m =>
    have hp : (2:ℂ)^m = (2:ℂ)^r := tendsto_nhds_unique (dyadic_ratio_limit F m hf hm) ht
    have hnorm := congrArg norm hp
    simp only [norm_pow, Complex.norm_ofNat] at hnorm
    have he : m = r := (pow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)) hnorm
    simpa [he]

theorem whole_from_dyadic_ratio
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧
        Tendsto (fun z : ℂ => L z / L (1 + (z-1)/2))
          (𝓝[≠] (1:ℂ)) (𝓝 ((2:ℂ)^(Module.finrank ℤ E.Point)))) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨L,hL,ht⟩ := h E
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, dyadic_certificate L _ (hL.1 1) ht]
  rfl

#print axioms dyadic_ratio_limit
#print axioms dyadic_certificate
#print axioms whole_from_dyadic_ratio
end FearlessScale
