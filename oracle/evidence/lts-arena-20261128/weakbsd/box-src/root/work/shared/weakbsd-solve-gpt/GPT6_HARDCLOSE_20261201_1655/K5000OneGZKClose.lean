import K5000ActualTableToReal
import K5000AllSignedPanels
/-!
SOLVE K5000 closest genuine rank-three BSD closure.
ALL FINITE E2605 ARITHMETIC AND ANALYTIC INTEGRAL IS DISCHARGED:
- 998 actual Gaussian CM 5000-prefix coefficients from 53 trusted
  peer Lean modules, in forty groups + four aggregators,
- exact signed 258 positive / 269 negative real polynomials for ALL q,
- all 256 signed 128-panel fixedpoint Horner comparisons,
- all 129 real q exponential intervals and 128 real infinite-tail bounds,
- all 128 real logarithm-cube panel certificates, strict positivity,
- nonnegative infinite third-moment remote integral,
- exact E2605 CM elliptic L-function correspondence.
The ONE outstanding premise of this SPECIFIC E2605 theorem is the
published BUT UNFORMALIZED Gross--Zagier--Kolyvagin rank-one theorem.
NO claimed proof of that premise, and NO universal all-curves BSD.
-/
namespace GPT6HardClose
open FearlessSquarefreeAnalytic

theorem E2605_weakBSD_of_published_GZK_alone
    (hGZK : GPT6CloseRankThree.PublishedGZK2605) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact E2605_weakBSD_of_exact_5000_CM_table_and_published_GZK
    hGZK K5000ExactRealCMTable_no_numeric_assumptions

#print axioms E2605_weakBSD_of_published_GZK_alone
end GPT6HardClose
