import FearlessClaudeJet
import FearlessE41Rank
namespace FearlessE41Close
open Filter Set MeasureTheory Complex
open scoped Topology
abbrev W : WeierstrassCurve ℚ := ⟨0,0,0,-1681,0⟩
theorem rank_two : Module.finrank ℤ W.toAffine.Point = 2 := FearlessE41Rank.rank_two
theorem close (P : WeakFEPair ℂ) (G : ℂ → ℂ)
    (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = 1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = W.toAffine.LSeries s)
    (hzero : P.Λ 1 = 0)
    (hsecond : (∫ t in Ioi (0:ℝ), Real.log t ^ 2 • P.f t) ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  apply FearlessClaudeJet.close_all_rank W P G h0 hg hG hG1 hmatch
  · rw [rank_two]
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · rw [← FearlessClaudeJet.pair_central_jet P h0 hg 0, iteratedDeriv_zero]
      exact hzero
    · rw [← FearlessClaudeJet.pair_central_jet P h0 hg 1]
      exact FearlessClaudeJet.forced_parity_jet P hfg h0 hg hk 1 (by rw [he]; norm_num)
  · rw [rank_two]
    exact hsecond

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def ternary (a b c : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-7:ℤ) 7) ×ˢ ((Finset.Icc (-7:ℤ) 7) ×ˢ (Finset.Icc (-7:ℤ) 7))).filter
    fun p => a*p.1^2+b*p.2.1^2+c*p.2.2^2=41

theorem tunnell_count_equality : 2 * (ternary 2 1 32).card = (ternary 2 1 8).card := by decide
theorem ternary_complete (c : ℤ) (hc : 1 ≤ c) (p : ℤ × ℤ × ℤ)
    (h : 2*p.1^2+p.2.1^2+c*p.2.2^2=41) :
    p ∈ ternary 2 1 c := by
  have hc' : 0 ≤ (c-1)*p.2.2^2 := mul_nonneg (by omega) (sq_nonneg _)
  have hx : p.1^2 ≤ 41 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2.1,sq_nonneg p.2.2]
  have hy : p.2.1^2 ≤ 41 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2.1,sq_nonneg p.2.2]
  have hz : p.2.2^2 ≤ 41 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2.1,sq_nonneg p.2.2]
  have hbound (x : ℤ) (h : x^2 ≤ 41) : -7 ≤ x ∧ x ≤ 7 := by
    constructor
    · by_contra! hh
      nlinarith [sq_nonneg (x+7)]
    · by_contra! hh
      nlinarith [sq_nonneg (x-7)]
  rw [ternary,Finset.mem_filter]
  refine ⟨?_,?_⟩
  · rcases p with ⟨x,y,z⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨hbound _ hx, hbound _ hy, hbound _ hz⟩
  · simpa using h

theorem tunnell_count_32 : (ternary 2 1 32).card = 16 := by decide
theorem tunnell_count_8 : (ternary 2 1 8).card = 32 := by decide
#print axioms ternary_complete
#print axioms tunnell_count_32
#print axioms tunnell_count_8
#print axioms rank_two
#print axioms close
#print axioms tunnell_count_equality
end FearlessE41Close
