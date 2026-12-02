import WholePrime
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000

namespace Campaign3Round22
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,a,hL,ha⟩ := h
  have hr : Module.finrank ℤ E.Point = a := by
    by_cases h0 : a = 0
    · subst a
      first | exact? | (trace_state; fail "unclosed mathematical obligation")
    · by_cases h1 : a = 1
      · subst a
        first | exact? | (trace_state; fail "unclosed mathematical obligation")
      · have hh : 2 ≤ a := by omega
        first | exact? | (trace_state; fail "unclosed mathematical obligation")
  exact ⟨L,hL,ha.trans (by rw [hr])⟩
#print axioms whole_target
end Campaign3Round22

namespace Campaign3Round23
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ M : ℂ → ℂ, Meromorphic M ∧ (∀ z : ℂ, 2 < z.re → M z = E.LSeries z) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨M,hM,hmatch⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.patch_from_right E M hM hmatch
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round23

namespace Campaign3Round24
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (r : ℕ) (v : Fin r → E.Point),
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = r ∧
      LinearIndependent ℤ v ∧ Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,r,v,hL,ha,hv,hf⟩ := h
  exact ⟨L,hL,ha.trans (by rw [GPTConsolidated.finite_index_basis_rank E.Point r v hv hf])⟩
#print axioms whole_target
end Campaign3Round24

namespace Campaign3Round25
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point % 2 = a % 2 ∧
      Module.finrank ℤ E.Point ≤ a+1 ∧ a ≤ Module.finrank ℤ E.Point+1 := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,a,hL,ha,hp,h1,h2⟩ := h
  have he := GPTConsolidated.parity_squeeze hp h1 h2
  exact ⟨L,hL,ha.trans (by rw [he])⟩
#print axioms whole_target
end Campaign3Round25

namespace Campaign3Round26
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hz := Campaign3Inverse.higher_uniform_bound E
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := h
  have hmatch := Campaign3Inverse.continued_prime_square_agrees E L hL
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round26

namespace Campaign3Round27
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  intro E hE
  haveI := GPTConsolidatedDirect.finite_generation_all E
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  have h : ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧ GPTConsolidatedDirect.freeDescent E.Point 2 = 2^a := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨a,ha,hd⟩ := h
  exact GPTConsolidatedDirect.weakBSD_of_direct_descent E L hL.hasMeromorphicContinuation a ha hd
#print axioms whole_target
end Campaign3Round27

namespace Campaign3Round28
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply Campaign3Inverse.whole_iff_prime_square.mpr
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round28
