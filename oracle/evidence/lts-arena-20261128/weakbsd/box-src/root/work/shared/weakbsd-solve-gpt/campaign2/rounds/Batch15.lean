import PrimeLog

/-! Campaign 2 exact-target batch. -/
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

namespace Campaign2Round16
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (M : ℂ → ℂ) (B P Q : ArithmeticFunction ℂ) (SP SQ : Finset ℕ),
      (∀ n ∉ SP, P n = 0) ∧ (∀ n ∉ SQ, Q n = 0) ∧
      LSeries P 1 ≠ 0 ∧ LSeries Q 1 ≠ 0 ∧ Meromorphic M ∧
      (∀ z : ℂ, 2 < z.re → LSeriesSummable B z ∧ M z = LSeries B z) ∧
      ((E.LFunction : ArithmeticFunction ℂ)*Q = B*P) ∧
      meromorphicOrderAt M 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨M,B,P,Q,SP,SQ,hP,hQ,hP0,hQ0,hM,hB,hclear,hr⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.corrected_model_right E M B P Q SP SQ hP hQ hP0 hQ0 hM hB hclear
  exact ⟨L,hL,ho.trans hr⟩
#print axioms whole_target
end Campaign2Round16

namespace Campaign2Round17
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  haveI := GPTConsolidatedDirect.finite_generation_all E
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ GPTConsolidatedDirect.freeDescent E.Point 2 = 2^a := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,a,hL,ha,hd⟩ := h
  exact GPTConsolidatedDirect.weakBSD_of_direct_descent E L hL a ha hd
#print axioms whole_target
end Campaign2Round17

namespace Campaign2Round18
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨I,hI⟩ := Campaign2.elliptic_inverse_exists E
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round18

namespace Campaign2Round19
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hr := Campaign2.dyadicRank_eq E
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      Tendsto (fun z : ℂ ↦ (z-1)*logDeriv L z) (𝓝[≠] 1) (𝓝 (Campaign2.dyadicRank E:ℂ)) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  rw [hr] at h
  exact h
#print axioms whole_target
end Campaign2Round19

namespace Campaign2Round20
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point ≤ a ∧
      a ≤ Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,a,hL,ha,h1,h2⟩ := h
  exact ⟨L,hL,ha.trans (by rw [le_antisymm h1 h2])⟩
#print axioms whole_target
end Campaign2Round20

namespace Campaign2Round21
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (Λ U : ℂ → ℂ), HasseWeil.HasAnalyticContinuation E (U * Λ) ∧
      AnalyticAt ℂ Λ 1 ∧ AnalyticAt ℂ U 1 ∧ U 1 ≠ 0 ∧
      analyticOrderAt Λ 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨Λ,U,hL,hΛ,hU,hu,hr⟩ := h
  refine ⟨U*Λ,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,analyticOrderAt_mul hU hΛ,
    hU.analyticOrderAt_eq_zero.mpr hu,zero_add,hr]
  rfl
#print axioms whole_target
end Campaign2Round21
