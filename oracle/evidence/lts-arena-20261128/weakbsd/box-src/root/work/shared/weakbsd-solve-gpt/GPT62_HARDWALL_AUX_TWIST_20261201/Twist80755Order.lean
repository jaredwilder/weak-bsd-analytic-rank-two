import Twist80755Actual
import FearlessUniversalCloseV3
namespace GPT62AuxTwist
open FearlessSquarefreeAnalytic FearlessUniversalCloseV3
theorem even_analytic_order :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation (W 80755).toAffine L ∧
      meromorphicOrderAt L 1 = r ∧ (1:ℂ)=(-1:ℂ)^r ∧
      (∀ j<r, moment (W 80755) C j=0) ∧ moment (W 80755) C r≠0 :=
  fricke_finite_jets _ _ Cpos 1 (by norm_num) actual_fricke
#print axioms even_analytic_order
end GPT62AuxTwist
