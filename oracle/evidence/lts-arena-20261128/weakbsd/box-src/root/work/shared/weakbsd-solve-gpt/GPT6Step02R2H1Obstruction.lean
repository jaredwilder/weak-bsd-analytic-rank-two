import GPT6Step02FullAnalyticBridge
import PoleObstruction
import Mathlib
/-!
SOLVE step 2: pointwise Gamma completion for an elliptic L-function
is inconsistent with the arithmetic normalization a(1)=1 and
a functional-equation pair; no hypotheses about BSD rank.
-/

namespace GPT6Step02R2
open Complex

theorem no_pointwise_gamma_R2_anyE
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ)
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hP : IsStrongFEPair P) (hk : P.k = 2)
    (hSelf : P.g = P.f)
    (hcomp : P.Λ = (fun s : ℂ => exp (log (N : ℂ) * (s / 2)) *
      (Gammaℂ s / 2)) * L) : False := by
  let a : ℕ → ℂ := ((↑) ∘ E.LFunction)
  have ha : a 1 ≠ 0 := by
    change (E.LFunction 1 : ℂ) ≠ 0
    rw [GPT6WeakBSD.elliptic_LFunction_coeff_one]
    norm_num
  have hs : LSeries.abscissaOfAbsConv a < ⊤ :=
    GPT6WeakBSD.rat_absolute_convergence_finite E
  have hagree : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s := by
    intro s hRe
    simpa [a, WeierstrassCurve.LSeries] using hL.2 s hRe
  exact GPTWeakBSD.no_strong_fe_pair_pointwise a L N P ha hs hagree
    hP hk hSelf hcomp

#print axioms no_pointwise_gamma_R2_anyE
end GPT6Step02R2
