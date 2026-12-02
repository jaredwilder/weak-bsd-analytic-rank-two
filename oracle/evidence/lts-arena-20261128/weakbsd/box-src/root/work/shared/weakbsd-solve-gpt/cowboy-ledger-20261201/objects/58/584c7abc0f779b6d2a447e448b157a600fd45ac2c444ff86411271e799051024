import PrimeLog

/-! Campaign 2: 12 rank recovered from one nontrivial approach filter and finite order. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round14
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  have hr : ∃ l : Filter ℂ, l.NeBot ∧ l ≤ 𝓝[≠] (1:ℂ) ∧
      ∀ᶠ z in l, |((z-1)*logDeriv L z).re -
        (Module.finrank ℤ E.Point:ℝ)| ≤ 1/2 := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨l,hl0,hl,hb⟩ := hr
  letI := hl0
  have he := Campaign2.residue_band_order L n (Module.finrank ℤ E.Point : ℤ)
    l hl (hL.1 1) hn (by exact_mod_cast hb)
  refine ⟨L,hL,?_⟩
  rw [hn,he]
  rfl
#print axioms whole_target
end Campaign2Round14
