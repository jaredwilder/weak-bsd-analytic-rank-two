import E13D
import FearlessHigherJet
/-! All-rank analytic certificate extending the Claude rank-one Mellin engine.
Credit: the WeakFEPair construction and explicit elliptic kernels are from
the Claude E13 campaign and Mathlib; the moment tower is new integration work. -/
namespace FearlessClaudeJet
open Filter Set MeasureTheory Asymptotics Complex
open scoped Topology

theorem pair_rapid (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) :
    FearlessJet.Rapid P.f := by
  have hp : IsStrongFEPair P := ⟨h0,hg⟩
  exact ⟨P.hf_int,fun a => hp.hf_top (-a),fun b => hp.hf_zero (-b)⟩

theorem pair_central_jet (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (n : ℕ) :
    iteratedDeriv n P.Λ 1 = ∫ t in Ioi (0:ℝ), Real.log t ^ n • P.f t := by
  have h := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  rw [h]
  exact FearlessJet.central_jet _ (pair_rapid P h0 hg) n

theorem pair_exact_order (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (r : ℕ)
    (hvan : ∀ j < r, (∫ t in Ioi (0:ℝ), Real.log t ^ j • P.f t) = 0)
    (hne : (∫ t in Ioi (0:ℝ), Real.log t ^ r • P.f t) ≠ 0) :
    meromorphicOrderAt P.Λ 1 = r := by
  have h := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  rw [h,((FearlessJet.mellin_entire _ (pair_rapid P h0 hg)).analyticAt 1).meromorphicOrderAt_eq,
    FearlessJet.exact_order _ (pair_rapid P h0 hg) r hvan hne]
  rfl

theorem close_all_rank (W : WeierstrassCurve ℚ) (P : WeakFEPair ℂ) (G : ℂ → ℂ)
    (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = W.toAffine.LSeries s)
    (hvan : ∀ j < Module.finrank ℤ W.toAffine.Point,
      (∫ t in Ioi (0:ℝ), Real.log t ^ j • P.f t) = 0)
    (hne : (∫ t in Ioi (0:ℝ), Real.log t ^ (Module.finrank ℤ W.toAffine.Point) • P.f t) ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hdiff : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  refine ⟨G * P.Λ,⟨fun s => ((hG.mul hdiff).analyticAt s).meromorphicAt,?_⟩,?_⟩
  · intro s hs
    simpa [Pi.mul_apply,mul_comm] using hmatch s hs
  rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1) hG1,
    pair_exact_order P h0 hg _ hvan hne]

theorem forced_parity_jet (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0)
    (hg : P.g₀ = 0) (hk : P.k = 2) (n : ℕ)
    (hneq : P.ε ≠ (-1:ℂ)^n) :
    iteratedDeriv n P.Λ 1 = 0 := by
  have hs : ∀ s : ℂ, P.Λ (2-s) = P.ε * P.Λ s := by
    intro s
    have h := P.functional_equation s
    rw [hk,selfdual_symm_Λ P hfg h0 hg s] at h
    simpa [smul_eq_mul] using h
  have hn : iteratedDeriv n P.Λ 1 ≠ 0 → P.ε = (-1:ℂ)^n := by
    intro hn
    have hsym : (fun s : ℂ => P.Λ (2-s)) = fun s => P.ε * P.Λ s := funext hs
    have hd := congrArg (fun f : ℂ → ℂ => iteratedDeriv n f 1) hsym
    simp only [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field] at hd
    norm_num at hd
    exact (hd.resolve_right hn).symm
  by_contra h
  exact hneq (hn h)

#print axioms pair_rapid
#print axioms pair_central_jet
#print axioms pair_exact_order
#print axioms close_all_rank
#print axioms forced_parity_jet
end FearlessClaudeJet
