import GPTConsolidatedNormalization

/-! Consolidated proof-search batch. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 30000
set_option maxRecDepth 1000

/- Round 2 -/
namespace GPTDoctrineRound02
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply (GPTConsolidatedDirect.whole_iff_direct_descent_law).mpr
  intro E hE
  first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound02

/- Round 3 -/
namespace GPTDoctrineRound03
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ (L : ℂ → ℂ) (r : ℕ) (v : Fin r → E.Point),
      HasseWeil.HasAnalyticContinuation E L ∧ LinearIndependent ℤ v ∧
      Finite (E.Point ⧸ Submodule.span ℤ (Set.range v)) ∧ analyticOrderAt L 1 = r := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,r,v,hL,hv,hf,ha⟩ := hc
  exact GPTConsolidated.finite_index_taylor_certificate E L hL r v hv hf ha
#print axioms whole_target
end GPTDoctrineRound03

/- Round 4 -/
namespace GPTDoctrineRound04
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.main GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound04

/- Round 5 -/
namespace GPTDoctrineRound05
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.main GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound05

/- Round 6 -/
namespace GPTDoctrineRound06
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_dyadic_test GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound06

/- Round 7 -/
namespace GPTDoctrineRound07
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a C₀ D₀ N : ℕ),
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = a ∧
      (∀ n ≥ N, 2^(Module.finrank ℤ E.Point*n) ≤ C₀*2^(a*n)) ∧
      (∀ n ≥ N, 2^(a*n) ≤ D₀*2^(Module.finrank ℤ E.Point*n)) := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,C₀,D₀,N,hL,ha,h1,h2⟩ := h
  have he := GPTConsolidated.exponent_eq_of_comparable_growth h1 h2
  exact ⟨L,hL,ha.trans (by rw [he])⟩
#print axioms whole_target
end GPTDoctrineRound07

/- Round 8 -/
namespace GPTDoctrineRound08
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasAnalyticContinuation E L ∧
      analyticOrderAt L 1 = a ∧ Module.finrank ℤ E.Point % 2 = a % 2 ∧
      Module.finrank ℤ E.Point ≤ a+1 ∧ a ≤ Module.finrank ℤ E.Point+1 := by
    first | exact? | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha,hp,hl,hu⟩ := h
  exact GPTConsolidated.rank_from_parity_jet E L hL a ha hp hl hu
#print axioms whole_target
end GPTDoctrineRound08
