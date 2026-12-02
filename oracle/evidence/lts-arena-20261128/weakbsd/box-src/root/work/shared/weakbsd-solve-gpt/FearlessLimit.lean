import FormalConjectures.Millennium.BSD
import Mathlib
/-! Derivative-free central rank certificate via a punctured limit. -/
namespace FearlessLimit
open Filter
open scoped Topology

theorem order_of_nonzero_quotient_limit
    (F : ℂ → ℂ) (r m : ℕ) (c : ℂ)
    (hf : AnalyticAt ℂ F 1) (hm : analyticOrderAt F 1 = m)
    (hc : c ≠ 0)
    (ht : Tendsto (fun z : ℂ => F z / (z-1)^r) (𝓝[≠] (1:ℂ)) (𝓝 c)) :
    m = r := by
  obtain ⟨g, hg, hg0, he⟩ := (hf.analyticOrderAt_eq_natCast).mp hm
  have he' : ∀ᶠ z in 𝓝[≠] (1:ℂ), F z = (z-1)^m * g z := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
    simpa [smul_eq_mul] using hz
  have hne : ∀ᶠ z in 𝓝[≠] (1:ℂ), z ≠ 1 := self_mem_nhdsWithin
  have hg' : Tendsto g (𝓝[≠] (1:ℂ)) (𝓝 (g 1)) :=
    hg.continuousAt.continuousWithinAt
  have hp (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun z : ℂ => (z-1)^k) (𝓝[≠] (1:ℂ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ => (z-1)^k) 1 := by fun_prop
    have h : Tendsto (fun z : ℂ => (z-1)^k) (𝓝[≠] (1:ℂ)) (𝓝 (((1:ℂ)-1)^k)) := hcont.continuousWithinAt
    simpa only [sub_self, zero_pow hk] using h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hk : r-m ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    have heq : (fun z : ℂ => (z-1)^(r-m) * (F z / (z-1)^r)) =ᶠ[𝓝[≠] (1:ℂ)] g := by
      filter_upwards [he', hne] with z hz hz1
      rw [hz, ← Nat.sub_add_cancel hlt.le, pow_add]
      have h0 : z-1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp
      simp [mul_comm]
    have hzero := (hp (r-m) hk).mul ht
    rw [zero_mul] at hzero
    exact hg0 (tendsto_nhds_unique hg' (hzero.congr' heq))
  · have hk : m-r ≠ 0 := Nat.sub_ne_zero_of_lt hgt
    have heq : (fun z : ℂ => (z-1)^(m-r) * g z) =ᶠ[𝓝[≠] (1:ℂ)]
        (fun z => F z / (z-1)^r) := by
      filter_upwards [he', hne] with z hz hz1
      rw [hz, ← Nat.sub_add_cancel hgt.le, pow_add]
      have h0 : z-1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp
      simp [mul_comm]
    have hzero := (hp (m-r) hk).mul hg'
    rw [zero_mul] at hzero
    exact hc (tendsto_nhds_unique ht (hzero.congr' heq))

theorem whole_from_limit
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (L : ℂ → ℂ) (m : ℕ) (c : ℂ), HasseWeil.HasAnalyticContinuation E L ∧
        analyticOrderAt L 1 = m ∧ c ≠ 0 ∧
        Tendsto (fun z : ℂ => L z / (z-1)^(Module.finrank ℤ E.Point))
          (𝓝[≠] (1:ℂ)) (𝓝 c)) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨L,m,c,hL,hm,hc,ht⟩ := h E
  have hmr := order_of_nonzero_quotient_limit L _ m c (hL.1 1) hm hc ht
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,hm,hmr]
  rfl
#print axioms order_of_nonzero_quotient_limit
#print axioms whole_from_limit
end FearlessLimit
