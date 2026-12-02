import FearlessDual
import GPTMordellWeilAudit
import Mathlib
/-! Close BSD by a two-sided, coarse dual-scale distortion estimate. -/
namespace FearlessSparseBand
open Filter
open scoped Topology

theorem order_of_sparse_band (F : ℂ → ℂ) (r : ℕ)
    (l : Filter ℂ) [l.NeBot] (hl : l ≤ 𝓝[≠] (1:ℂ))
    (hf : AnalyticAt ℂ F 1)
    (hb : ∀ᶠ z : ℂ in l,
       (3/4 : ℝ) * 2^r ≤ ‖F z / F (1 + (z-1)/2)‖ ∧
       ‖F z / F (1 + (z-1)/2)‖ ≤ (3/2 : ℝ) * 2^r) :
    analyticOrderAt F 1 = r := by
  cases hm : analyticOrderAt F 1 with
  | top =>
    have hz := analyticOrderAt_eq_top.mp hm
    have hc : ∀ᶠ z in l, False := by
      filter_upwards [hz.filter_mono (hl.trans nhdsWithin_le_nhds), hb] with z hz h
      rw [hz, zero_div, norm_zero] at h
      have hp : (0:ℝ) < (3/4:ℝ)*2^r := by positivity
      exact (not_le_of_gt hp) h.1
    exact False.elim (hc.exists.choose_spec)
  | coe m =>
    have ht := ((FearlessScale.dyadic_ratio_limit F m hf hm).mono_left hl).norm
    simp only [norm_pow, Complex.norm_ofNat] at ht
    have hlo : (3/4 : ℝ) * 2^r ≤ (2:ℝ)^m :=
      ge_of_tendsto ht (hb.mono fun _ hz => hz.1)
    have hhi : (2:ℝ)^m ≤ (3/2 : ℝ) * 2^r :=
      le_of_tendsto ht (hb.mono fun _ hz => hz.2)
    have hpos : (0:ℝ) < 2^r := by positivity
    have hmr : m = r := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have hp : (2:ℝ)^(m+1) ≤ 2^r :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ] at hp
        linarith
      · have hp : (2:ℝ)^(r+1) ≤ 2^m :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ] at hp
        linarith
    simpa [hmr]


theorem sparse_band_iff (F : ℂ → ℂ) (r : ℕ)
    (l : Filter ℂ) [l.NeBot] (hl : l ≤ 𝓝[≠] (1:ℂ))
    (hf : AnalyticAt ℂ F 1) :
    analyticOrderAt F 1 = r ↔
      ∀ᶠ z : ℂ in l,
        (3/4:ℝ)*2^r ≤ ‖F z / F (1 + (z-1)/2)‖ ∧
        ‖F z / F (1 + (z-1)/2)‖ ≤ (3/2:ℝ)*2^r := by
  constructor
  · intro hm
    have ht := ((FearlessScale.dyadic_ratio_limit F r hf hm).mono_left hl).norm
    simp only [norm_pow, Complex.norm_ofNat] at ht
    have hp : (0:ℝ) < 2^r := by positivity
    have hlo := (tendsto_order.mp ht).1 ((3/4:ℝ)*2^r) (by linarith)
    have hhi := (tendsto_order.mp ht).2 ((3/2:ℝ)*2^r) (by linarith)
    filter_upwards [hlo,hhi] with z h1 h2
    exact ⟨h1.le,h2.le⟩
  · exact order_of_sparse_band F r l hl hf

def SparseDualBand : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (l : Filter ℂ),
      l.NeBot ∧ l ≤ 𝓝[≠] (1:ℂ) ∧ HasseWeil.HasAnalyticContinuation E L ∧
      ∃ N, ∀ n ≥ N,
      ∀ᶠ z : ℂ in l,
        (3/4:ℝ) * ((FearlessDual.count E.Point (n+1):ℝ) /
            (FearlessDual.count E.Point n:ℝ)) ≤ ‖L z / L (1 + (z-1)/2)‖ ∧
        ‖L z / L (1 + (z-1)/2)‖ ≤
          (3/2:ℝ) * ((FearlessDual.count E.Point (n+1):ℝ) /
            (FearlessDual.count E.Point n:ℝ))

theorem whole_from_sparse_band (h : SparseDualBand) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  haveI : Module.Finite ℤ E.Point := OMA.solution E
  obtain ⟨N,hN⟩ := FearlessDual.arithmetic_ratio E.Point
  obtain ⟨L,l,hn,hl,hL,M,hM⟩ := h E
  letI : l.NeBot := hn
  have hb := hM (max M N) (le_max_left _ _)
  have he := hN (max M N) (le_max_right _ _)
  have hre : (FearlessDual.count E.Point (max M N + 1):ℝ) /
      (FearlessDual.count E.Point (max M N):ℝ) =
      (2:ℝ)^(Module.finrank ℤ E.Point) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat] using he
  rw [hre] at hb
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, order_of_sparse_band L _ l hl (hL.1 1) hb]
  rfl

theorem positive_control (m : ℕ) :
    ∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ),
      (3/4:ℝ)*2^m ≤ ‖(z-1)^m / ((1 + (z-1)/2)-1)^m‖ ∧
      ‖(z-1)^m / ((1 + (z-1)/2)-1)^m‖ ≤ (3/2:ℝ)*2^m := by
  exact (sparse_band_iff (fun z : ℂ => (z-1)^m) m _ le_rfl (by fun_prop)).mp
    analyticOrderAt_centeredMonomial

theorem negative_control (m r : ℕ) (h : m ≠ r) :
    ¬ (∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ),
      (3/4:ℝ)*2^r ≤ ‖(z-1)^m / ((1 + (z-1)/2)-1)^m‖ ∧
      ‖(z-1)^m / ((1 + (z-1)/2)-1)^m‖ ≤ (3/2:ℝ)*2^r) := by
  intro hb
  have ho := (sparse_band_iff (fun z : ℂ => (z-1)^m) r _ le_rfl (by fun_prop)).mpr hb
  change analyticOrderAt ((· - (1:ℂ))^m) 1 = r at ho
  rw [analyticOrderAt_centeredMonomial] at ho
  exact h (by exact_mod_cast ho)

#print axioms order_of_sparse_band
#print axioms sparse_band_iff
#print axioms whole_from_sparse_band
#print axioms positive_control
#print axioms negative_control
end FearlessSparseBand
