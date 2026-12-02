import FormalConjectures.Millennium.BSD
import Mathlib
/-! Derivative-free central rank certificate via a punctured limit. -/
namespace FearlessSparse
open Filter
open scoped Topology

theorem order_of_sparse_nonzero_limit
    (F : ℂ → ℂ) (r m : ℕ) (c : ℂ)
    (l : Filter ℂ) [l.NeBot] (hl : l ≤ 𝓝[≠] (1:ℂ))
    (hf : AnalyticAt ℂ F 1) (hm : analyticOrderAt F 1 = m)
    (hc : c ≠ 0)
    (ht : Tendsto (fun z : ℂ => F z / (z-1)^r) l (𝓝 c)) :
    m = r := by
  obtain ⟨g, hg, hg0, he⟩ := (hf.analyticOrderAt_eq_natCast).mp hm
  have he' : ∀ᶠ z in l, F z = (z-1)^m * g z := by
    filter_upwards [he.filter_mono (hl.trans nhdsWithin_le_nhds)] with z hz
    simpa [smul_eq_mul] using hz
  have hne : ∀ᶠ z in l, z ≠ 1 := (show ∀ᶠ z in 𝓝[≠] (1:ℂ), z ≠ 1 from self_mem_nhdsWithin).filter_mono hl
  have hg' : Tendsto g l (𝓝 (g 1)) :=
    (hg.continuousAt.continuousWithinAt (s := ({1}:Set ℂ)ᶜ)).mono_left hl
  have hp (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun z : ℂ => (z-1)^k) l (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ => (z-1)^k) 1 := by fun_prop
    have h : Tendsto (fun z : ℂ => (z-1)^k) l (𝓝 (((1:ℂ)-1)^k)) := (hcont.continuousWithinAt (s := ({1}:Set ℂ)ᶜ)).mono_left hl
    simpa only [sub_self, zero_pow hk] using h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hk : r-m ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    have heq : (fun z : ℂ => (z-1)^(r-m) * (F z / (z-1)^r)) =ᶠ[l] g := by
      filter_upwards [he', hne] with z hz hz1
      rw [hz, ← Nat.sub_add_cancel hlt.le, pow_add]
      have h0 : z-1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp
      simp [mul_comm]
    have hzero := (hp (r-m) hk).mul ht
    rw [zero_mul] at hzero
    exact hg0 (tendsto_nhds_unique hg' (hzero.congr' heq))
  · have hk : m-r ≠ 0 := Nat.sub_ne_zero_of_lt hgt
    have heq : (fun z : ℂ => (z-1)^(m-r) * g z) =ᶠ[l]
        (fun z => F z / (z-1)^r) := by
      filter_upwards [he', hne] with z hz hz1
      rw [hz, ← Nat.sub_add_cancel hgt.le, pow_add]
      have h0 : z-1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp
      simp [mul_comm]
    have hzero := (hp (m-r) hk).mul hg'
    rw [zero_mul] at hzero
    exact hc (tendsto_nhds_unique ht (hzero.congr' heq))


theorem sparse_certificate_iff (F : ℂ → ℂ) (r : ℕ)
    (l : Filter ℂ) [l.NeBot] (hl : l ≤ 𝓝[≠] (1:ℂ))
    (hf : AnalyticAt ℂ F 1) :
    analyticOrderAt F 1 = r ↔
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z : ℂ => F z / (z-1)^r) l (𝓝 c) := by
  constructor
  · intro hm
    obtain ⟨g, hg, hg0, he⟩ := hf.analyticOrderAt_eq_natCast.mp hm
    refine ⟨g 1, hg0, ?_⟩
    have hg' : Tendsto g l (𝓝 (g 1)) := hg.continuousAt.mono_left (hl.trans nhdsWithin_le_nhds)
    apply hg'.congr'
    filter_upwards [he.filter_mono (hl.trans nhdsWithin_le_nhds),
      (show ∀ᶠ z in 𝓝[≠] (1:ℂ), z ≠ 1 from self_mem_nhdsWithin).filter_mono hl] with z hz hz1
    have h0 : z-1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [hz, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ h0)]
  · rintro ⟨c,hc,ht⟩
    cases hm : analyticOrderAt F 1 with
    | top =>
      have hz := analyticOrderAt_eq_top.mp hm
      have he : (fun z : ℂ => F z / (z-1)^r) =ᶠ[l] fun _ => 0 := by
        filter_upwards [hz.filter_mono (hl.trans nhdsWithin_le_nhds)] with z hz
        simp [hz]
      exact False.elim (hc (tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)))
    | coe m =>
      have h := order_of_sparse_nonzero_limit F r m c l hl hf hm hc ht
      simpa [h]

theorem whole_from_sparse_certificate
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (L : ℂ → ℂ) (l : Filter ℂ) (c : ℂ),
        l.NeBot ∧ l ≤ 𝓝[≠] (1:ℂ) ∧ HasseWeil.HasAnalyticContinuation E L ∧
        c ≠ 0 ∧ Tendsto (fun z : ℂ => L z / (z-1)^(Module.finrank ℤ E.Point)) l (𝓝 c)) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨L,l,c,hn,hl,hL,hc,ht⟩ := h E
  letI : l.NeBot := hn
  have ho := (sparse_certificate_iff L _ l hl (hL.1 1)).mpr ⟨c,hc,ht⟩
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,ho]
  rfl

theorem positive_control (r : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z : ℂ => (z-1)^r / (z-1)^r)
      (𝓝[≠] (1:ℂ)) (𝓝 c) := by
  exact (sparse_certificate_iff (fun z : ℂ => (z-1)^r) r _ le_rfl (by fun_prop)).mp
    analyticOrderAt_centeredMonomial

theorem negative_control (m r : ℕ) (h : m ≠ r) :
    ¬ ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z : ℂ => (z-1)^m / (z-1)^r)
      (𝓝[≠] (1:ℂ)) (𝓝 c) := by
  intro ht
  have ho := (sparse_certificate_iff (fun z : ℂ => (z-1)^m) r _ le_rfl (by fun_prop)).mpr ht
  change analyticOrderAt ((· - (1:ℂ)) ^ m) 1 = r at ho
  rw [analyticOrderAt_centeredMonomial] at ho
  exact h (by exact_mod_cast ho)

#print axioms order_of_sparse_nonzero_limit
#print axioms sparse_certificate_iff
#print axioms whole_from_sparse_certificate
#print axioms positive_control
#print axioms negative_control
end FearlessSparse
