import JensenCount
/-! An actual explicit analytic order bound in terms of the positive
Fricke scale, with no unknown zero-count or finite-panel hypotheses. -/
namespace FearlessJensen
open Complex FearlessUniversalFricke FearlessUniversalMomentBound FearlessSignVariation
set_option maxHeartbeats 10000000

noncomputable def cap (c:ℝ) : ℝ :=
  (4/c)*Real.log (2/(1-Real.exp (-c/2))^2)

theorem half_radius (c:ℝ) (hc:0<c) :
    Real.exp (-c)<Real.exp (-c/2) ∧ Real.exp (-c/2)<1 := by
  constructor
  · exact Real.exp_lt_exp.mpr (by linarith)
  · rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)

theorem zero_count_explicit (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) :
    (zeroCount E c:ℝ) ≤ (2/c)*Real.log (2/(1-Real.exp (-c/2))^2) := by
  have hh := zero_count_jensen E c _ hc (half_radius c hc).1 (half_radius c hc).2
  rw [←Real.exp_sub,Real.log_exp] at hh
  rw [show -c/2 - -c=c/2 by ring] at hh
  convert hh using 1
  field_simp

theorem analytic_rank_explicit (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) (p:ℕ) (hp:ε=(-1:ℂ)^p) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1=r ∧ (r:ℝ)≤(p:ℝ)+cap c := by
  obtain ⟨L,r,hL,hr,hb⟩ := order_le_zero_count E c hc ε h p hp
  have hh := zero_count_explicit E c hc
  have hb' : (r:ℝ)≤(p:ℝ)+2*(zeroCount E c:ℝ) := by exact_mod_cast hb
  refine ⟨L,r,hL,hr,?_⟩
  unfold cap
  linarith only [hb',hh,show (4/c)*Real.log (2/(1-Real.exp (-c/2))^2) =
    2*((2/c)*Real.log (2/(1-Real.exp (-c/2))^2)) by ring]

theorem rank_cap_any_continuation (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) (p:ℕ) (hp:ε=(-1:ℂ)^p)
    (L:ℂ→ℂ) (hL:HasseWeil.HasMeromorphicContinuation E.toAffine L) :
    ∃ r:ℕ, meromorphicOrderAt L 1=r ∧ (r:ℝ)≤(p:ℝ)+cap c := by
  obtain ⟨K,r,hK,hr,hbound⟩ := analytic_rank_explicit E c hc ε h p hp
  have he := meromorphicOrderAt_congr (hK.hasMeromorphicContinuation.unique hL 1)
  exact ⟨r,he.symm.trans hr,hbound⟩

theorem rank_cap_parity (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1=r ∧ (r:ℝ)≤1+cap c := by
  rcases GPT6UniversalHeatTail.actual_fricke_scalar_is_plus_or_minus_one E c hc ε h with hs|hs
  · obtain ⟨L,r,hL,hr,hbound⟩ := analytic_rank_explicit E c hc ε h 0 (by simpa using hs)
    refine ⟨L,r,hL,hr,?_⟩
    push_cast at hbound
    linarith
  · obtain ⟨L,r,hL,hr,hbound⟩ := analytic_rank_explicit E c hc ε h 1 (by simpa using hs)
    exact ⟨L,r,hL,hr,by simpa using hbound⟩

#print axioms zero_count_explicit
#print axioms analytic_rank_explicit
#print axioms rank_cap_any_continuation
#print axioms rank_cap_parity
end FearlessJensen
