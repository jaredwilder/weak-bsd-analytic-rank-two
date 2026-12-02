import PrimeLog

/-! Campaign 2 exact-target batch. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000

namespace Campaign2Round01
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply Campaign2.whole_iff_corrected_prime_residue.mpr
  intro E hE
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round01

namespace Campaign2Round02
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply Campaign2.whole_iff_arithmetic_residue.mpr
  intro E hE
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round02

namespace Campaign2Round03
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ M : ℂ → ℂ, Meromorphic M ∧
      (∀ z : ℂ, 2 < z.re → M z = E.LSeries z) ∧
      meromorphicOrderAt M 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨M,hM,he,hr⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.patch_from_right E M hM he
  exact ⟨L,hL,ho.trans hr⟩
#print axioms whole_target
end Campaign2Round03

namespace Campaign2Round04
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round04

namespace Campaign2Round05
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  apply (Campaign2.weakBSD_iff_sparse_residue_band E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round05

namespace Campaign2Round06
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_dyadic_test GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round06

namespace Campaign2Round07
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (M : ℂ → ℂ) (S : Finset ℕ) (P Q : ℕ → ℂ → ℂ),
    Meromorphic M ∧
    (∀ i ∈ S, Differentiable ℂ (P i)) ∧ (∀ i ∈ S, Differentiable ℂ (Q i)) ∧
    (∀ i ∈ S, P i 1 ≠ 0) ∧ (∀ i ∈ S, Q i 1 ≠ 0) ∧
    (∀ z : ℂ, 3/2 < z.re → E.LSeries z =
      (∏ i ∈ S, P i z) / (∏ i ∈ S, Q i z) * M z) ∧
    meromorphicOrderAt M 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨M,S,P,Q,hM,hP,hQ,hP0,hQ0,ha,hr⟩ := h
  exact Campaign2.close_corrected_model E M S P Q hM hP hQ hP0 hQ0 ha hr
#print axioms whole_target
end Campaign2Round07
