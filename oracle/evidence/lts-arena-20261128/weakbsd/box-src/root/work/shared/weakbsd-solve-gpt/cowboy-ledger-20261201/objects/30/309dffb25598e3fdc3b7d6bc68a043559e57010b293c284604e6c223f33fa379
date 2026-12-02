import PrimeLog

/-! Campaign 2: 7 Mellin model, finite correction and central rank. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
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
