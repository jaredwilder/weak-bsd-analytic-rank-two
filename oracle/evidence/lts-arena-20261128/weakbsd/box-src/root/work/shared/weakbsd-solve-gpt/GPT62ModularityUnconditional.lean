import GPT6Step02FullAnalyticBridge
import GPT62ModularityFull
import GPT62EulerZero
/-! Full Hasse--Weil analytic continuation of E/Q given exact modular cusp-form coefficient matching.
No absolute-convergence or zero-coefficient assumptions. -/
namespace GPT62ModularityUnconditional
open Complex UpperHalfPlane ModularFormClass
open scoped Real ModularForm
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]

theorem abscissa_le_three_halves
    (E : WeierstrassCurve ℚ) :
    LSeries.abscissaOfAbsConv (((↑) ∘ E.LFunction) : ℕ → ℂ) ≤
      ((3/2 : ℝ) : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  exact HasseWeilR1H1.LSeriesSummable_of_gt_three_halves E hy

theorem elliptic_continuation_of_full_coeff_match
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : F)
    (ha : ∀ n : ℕ, (((↑) ∘ E.LFunction) : ℕ → ℂ) n =
        (UpperHalfPlane.qExpansion Γ.strictWidthInfty ⇑f).coeff n) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L := by
  exact GPT62ModularityFull.elliptic_continuation_of_full_coeff_match E f
    (GPT62EulerZero.elliptic_coeff_zero E) ha
    (abscissa_le_three_halves E)

#print axioms abscissa_le_three_halves
#print axioms elliptic_continuation_of_full_coeff_match
end GPT62ModularityUnconditional
