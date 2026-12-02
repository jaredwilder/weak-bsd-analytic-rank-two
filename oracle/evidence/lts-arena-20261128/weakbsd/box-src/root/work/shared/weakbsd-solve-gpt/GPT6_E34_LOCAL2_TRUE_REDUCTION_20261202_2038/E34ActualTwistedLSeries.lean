import E34AllHasseWeilCoeff
import Mathlib
/-!
This is the actual ORIGINAL Hasse-Weil analytic L-series of E34
identified *as a complex Dirichlet series* with the primitive χ136
twist of true E32, for EVERY s∈ℂ, not just good primes.

It is an exact equality of the series already defined by Mathlib.
At the central point s=1, this LSeries expression need not
converge; any analytic extension/Abel-period identification is
independently required. Do not misuse this equality at s=1.
-/
namespace E34Local2
open FearlessSquarefreeCoeff
set_option maxHeartbeats 1500000
noncomputable section

noncomputable def genuinePrimitive136TwistCoeff (n:ℕ) : ℂ :=
  (trueChi136Int n : ℂ) * (E32Q.LFunction n : ℂ)

/-- Genuine original E34 Hasse-Weil analytic LSeries coincides
with the true χ136-twisted E32 Dirichlet series as complex functions.
No continuation/central value claim is made from this divergent-at-1
Dirichlet series identity. -/
theorem true_E34_original_HasseWeil_LSeries_eq_genuine_136_twist
   (s:ℂ) :
  (EnQ 34).toAffine.LSeries s =
    LSeries genuinePrimitive136TwistCoeff s := by
  change LSeries (fun n => ((EnQ 34).LFunction n : ℂ)) s = _
  apply LSeries_congr
  intro n hn
  unfold genuinePrimitive136TwistCoeff
  have h := true_E34_exact_ALL_n_HasseWeil_quadratic_primitive_twist n hn
  exact_mod_cast h

#print axioms true_E34_original_HasseWeil_LSeries_eq_genuine_136_twist
end
end E34Local2
