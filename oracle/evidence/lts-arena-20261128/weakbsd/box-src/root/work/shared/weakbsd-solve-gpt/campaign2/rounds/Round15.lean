import PrimeLog

/-! Campaign 2: 13 coefficient-clearing certificate with finite Dirichlet polynomials. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round15
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (M : ℂ → ℂ) (B P Q : ArithmeticFunction ℂ) (SP SQ : Finset ℕ),
      (∀ n ∉ SP, P n = 0) ∧ (∀ n ∉ SQ, Q n = 0) ∧
      LSeries P 1 ≠ 0 ∧ LSeries Q 1 ≠ 0 ∧ Meromorphic M ∧
      (∀ z : ℂ, 3/2 < z.re → LSeriesSummable B z ∧ M z = LSeries B z) ∧
      ((E.LFunction : ArithmeticFunction ℂ)*Q = B*P) ∧
      meromorphicOrderAt M 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨M,B,P,Q,SP,SQ,hP,hQ,hP0,hQ0,hM,hB,hclear,hr⟩ := h
  exact Campaign2.close_from_clearing_with_removable_points E M B P Q SP SQ hP hQ hP0 hQ0 hM hB hclear hr
#print axioms whole_target
end Campaign2Round15
