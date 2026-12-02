import E2605BSDOfM1
import K5000UnconditionalM3
/-!
SOLVE campaign: strongest actual rank-three elliptic E2605 kernel
reduction after GPT fully closed all 128 finite 5000-coefficient panels.
Unconditional third central Mellin moment is STRICTLY POSITIVE from
actual integer CM arithmetic and real exponential logarithmic bounds.
Its published Gross-Zagier-Kolyvagin replacement is ONLY the single
EXACT zero identity for the first central Mellin moment.
This does not assume or prove that identity.
-/
namespace GPT6MomentOne
open FearlessSquarefreeAnalytic

theorem E2605_weakBSD_of_exact_first_central_moment_zero
    (hfirst :
      FearlessSemiprimeRank3.moment FearlessExplicit2605.C 1 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact E2605_BSD_of_first_zero_and_positive_real_half hfirst
    GPT6HardClose.E2605_genuine_third_half_Mellin_moment_strictly_positive

#print axioms E2605_weakBSD_of_exact_first_central_moment_zero
end GPT6MomentOne
