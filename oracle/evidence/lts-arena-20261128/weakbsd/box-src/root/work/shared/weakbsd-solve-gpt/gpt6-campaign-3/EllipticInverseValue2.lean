import InverseValueGeneric
import EllipticInverseLog
/-!
SOLVE campaign: the coefficient-level reciprocal identity for actual
elliptic L-series, entirely unconditional in Re(s)>5.
-/
namespace GPT6Campaign3
open Complex

theorem elliptic_inverse_value_unconditional_above_five
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (5:ℝ) < s.re) :
    ∃ (I : ArithmeticFunction ℂ),
      (E.LFunction : ArithmeticFunction ℂ) * I = 1 ∧
      LSeries (fun n => I n) s =
        (LSeries (fun n => (E.LFunction : ArithmeticFunction ℂ) n) s)⁻¹ := by
  obtain ⟨I,hI,habs⟩ := elliptic_dirichlet_inverse_summable_above_five E
  let A : ArithmeticFunction ℂ := E.LFunction
  have hsA : LSeriesSummable (fun n => A n) s :=
    HasseWeilR1H1.LSeriesSummable_of_gt_three_halves E (by linarith)
  refine ⟨I,hI,?_⟩
  exact normalized_LSeries_inverse_of_summable A I hI s hsA (habs s hs)

#print axioms elliptic_inverse_value_unconditional_above_five
end GPT6Campaign3
