import InverseSummability
import EllipticZeroFreeBest
import PrimeLog
/-!
SOLVE campaign: new UNCONDITIONAL analytic input for the actual elliptic
Dirichlet inverse I for every E/Q. We remove the inverse-summability
premise in the existing Campaign2.elliptic_log_coefficient_agreement
on an explicit, uniform half-plane Re(s)>5.
Only genuinely meromorphic L-series continuation is a premise in
the final logDeriv identity; neither modularity nor BSD is proved.
Credit: the log-derivative coefficient convolution identity is
from the parallel Campaign2/PrimeLog.lean proof.
-/
namespace GPT6Campaign3
open Complex

theorem elliptic_dirichlet_inverse_summable_above_five
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ (I : ArithmeticFunction ℂ),
      (E.LFunction : ArithmeticFunction ℂ) * I = 1 ∧
        ∀ s : ℂ, (5:ℝ) < s.re →
          LSeriesSummable (fun n => I n) s := by
  let A : ArithmeticFunction ℂ := E.LFunction
  have ha1 : A 1 = 1 := by
    change (E.LFunction 1:ℂ) = 1
    rw [GPT6WeakBSD.elliptic_LFunction_coeff_one]
    norm_num
  have ha : ∀ n : ℕ, ‖A n‖ ≤ (n:ℝ)^2 := by
    intro n
    change ‖(E.LFunction n:ℂ)‖ ≤ (n:ℝ)^2
    simpa only [Complex.norm_intCast] using
      FearlessGlobal.elliptic_coefficient_bound E n
  exact normalized_inverse_absolutely_summable_right A ha1 ha

theorem elliptic_log_coefficient_identity_above_five
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (hM : HasseWeil.HasMeromorphicContinuation E M)
    (s : ℂ) (hs : (5:ℝ) < s.re) :
    ∃ (I : ArithmeticFunction ℂ),
      (E.LFunction : ArithmeticFunction ℂ) * I = 1 ∧
      LSeries (fun n => (Campaign2.logCoefficients
          (E.LFunction : ArithmeticFunction ℂ) * I) n) s =
        -logDeriv M s := by
  obtain ⟨I,hI,habs⟩ := elliptic_dirichlet_inverse_summable_above_five E
  refine ⟨I,hI,?_⟩
  exact Campaign2.elliptic_log_coefficient_agreement
    E M hM I hI s (by linarith) (habs s hs)


/-- The arithmetic Dirichlet inverse gives an UNCONDITIONAL
coefficient formula for the logarithmic derivative of the actual
elliptic L-series on Re(s)>5, without assuming any continuation. -/
theorem elliptic_log_coefficient_identity_unconditional_above_five
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (5:ℝ) < s.re) :
    ∃ (I : ArithmeticFunction ℂ),
      (E.LFunction : ArithmeticFunction ℂ) * I = 1 ∧
      LSeries (fun n => (Campaign2.logCoefficients
          (E.LFunction : ArithmeticFunction ℂ) * I) n) s =
        -logDeriv (E.LSeries) s := by
  obtain ⟨I,hI,habs⟩ := elliptic_dirichlet_inverse_summable_above_five E
  let A : ArithmeticFunction ℂ := E.LFunction
  have h2 : LSeriesSummable A (2:ℂ) :=
    HasseWeilR1H1.LSeriesSummable_of_gt_three_halves E (by norm_num)
  have hAbsc : LSeries.abscissaOfAbsConv A < s.re := by
    have hb : LSeries.abscissaOfAbsConv A ≤ ((2:ℝ):EReal) := by
      simpa using h2.abscissaOfAbsConv_le
    exact hb.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  refine ⟨I,hI,?_⟩
  exact Campaign2.log_derivative_from_inverse A I hI s hAbsc (habs s hs)

#print axioms elliptic_dirichlet_inverse_summable_above_five
#print axioms elliptic_log_coefficient_identity_above_five
#print axioms elliptic_log_coefficient_identity_unconditional_above_five
end GPT6Campaign3
