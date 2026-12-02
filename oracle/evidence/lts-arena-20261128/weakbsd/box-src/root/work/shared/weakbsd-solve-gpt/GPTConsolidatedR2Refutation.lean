import GPTConsolidatedNormalization

/-! Exact R2.H1 witness is inconsistent, instantiated using audited elliptic convergence. -/
namespace GPTConsolidatedR2Refutation
open Complex

def R2H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < N ∧ HasseWeil.HasAnalyticContinuation E L ∧ IsStrongFEPair P ∧
      P.k = 2 ∧ P.g = P.f ∧
      P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
        (Complex.Gammaℂ s / 2)) * L ∧
      ∀ t : ℝ, 0 < t → (P.f t).im = 0

theorem no_witness (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ)
    (L : ℂ → ℂ) (P : WeakFEPair ℂ)
    (hL : HasseWeil.HasAnalyticContinuation E L) (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hself : P.g = P.f)
    (hc : P.Λ = (fun s : ℂ ↦ exp (log (N : ℂ) * (s / 2)) *
        (Gammaℂ s / 2)) * L) : False := by
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have hsum : LSeriesSummable a 2 := GPTAbsoluteConvergence E 2 (by norm_num)
  exact GPTWeakBSD.no_strong_fe_pair_pointwise a L N P
    (by simp [a,GPTConsolidatedNormalization.LFunction_one])
    (hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    (fun s hs ↦ hL.2 s hs) hP hk hself hc

theorem not_R2H1 : ¬ R2H1 := by
  intro h
  let E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-1,0⟩
  haveI : E.IsElliptic := by
    constructor
    apply isUnit_iff_ne_zero.mpr
    norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  obtain ⟨N,L,P,_,hL,hP,hk,hself,hc,_⟩ := h E
  exact no_witness E N L P hL hP hk hself hc

#print axioms no_witness
#print axioms not_R2H1
end GPTConsolidatedR2Refutation
