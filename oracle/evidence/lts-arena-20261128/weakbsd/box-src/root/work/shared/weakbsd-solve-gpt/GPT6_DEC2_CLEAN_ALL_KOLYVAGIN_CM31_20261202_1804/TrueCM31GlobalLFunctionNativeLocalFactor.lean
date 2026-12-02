import TrueCM31LocalPolynomialGood
import Mathlib
/-!
Directly couple the verified p-adic local model to the REAL global
WeierstrassCurve.LFunction over K=Q(sqrt(-31)), not a new local curve.
All coefficient comparisons are to the exact base-changed E2605
`(FearlessSquarefreeAnalytic.W 2605).baseChange K`, and the prime is
native HeightOneSpectrum(O_K) in the native Mathlib eulerProduct.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain Polynomial
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

/-- The actual NumberField LFunction's own native global elliptic
curve; this has integral local coordinates E2605, not a surrogate. -/
abbrev E2605_K31_GLOBAL : WeierstrassCurve K :=
  (FearlessSquarefreeAnalytic.W 2605).baseChange K

/-- Key exact commuting-square identity: the curve used by the native
number-field Hasse-Weil LFunction at place v, after base change to
the actual v-adic COMPLETION, is precisely our proven good-reduction
E2605_complete_model. No unproved isomorphism / normalization. -/
theorem true_CM31_GLOBAL_E2605_native_completion_exactly_same_model
   (v:HeightOneSpectrum OK) :
  E2605_K31_GLOBAL.baseChange (Fv v) = E2605_complete_model v := by
  ext <;>
    norm_num [E2605_K31_GLOBAL,E2605_complete_model,
       FearlessSquarefreeAnalytic.W,FearlessSquarefreeCoeff.EnQ,
       GPT6CM31TrueF121.E2605Integral,
       WeierstrassCurve.baseChange,WeierstrassCurve.map]
  change (-(algebraMap K (Fv v)) (6786025:K)).toCompletion =
    (-(6786025:Fv v)).toCompletion
  have hh : (algebraMap K (Fv v)) (6786025:K) = (6786025:Fv v) := by
    exact map_ofNat _ _
  rw [hh]

/-- The genuine curve in Mathlib's global `WeierstrassCurve.LFunction`
is minimal with good reduction over the TRUE p-adic completed local
field, uniformly in every true p3 Kolyvagin prime. -/
theorem true_CM31_global_E2605_ACTUAL_LFUNCTION_COMPLETED_GOOD_REDUCTION
  (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  WeierstrassCurve.HasGoodReduction (Rv v)
    (E2605_K31_GLOBAL.baseChange (Fv v)) := by
  dsimp
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  rw [true_CM31_GLOBAL_E2605_native_completion_exactly_same_model v]
  exact true_CM31_E2605_ACTUAL_COMPLETED_HAS_GOOD_REDUCTION p hp hm

/-- ACTUAL NATIVE LFUNCTION-LOCAL-POLYNOMIAL statement for the REAL
original elliptic number-field curve. The RHS's `q` and `a` are
Mathlib's true chosen minimal model's residue cardinal and trace.
Explicit q=p² and trace=−2p still require the completed-residue
field comparison; DO NOT silently replace them numerically. -/
theorem true_CM31_global_E2605_ACTUAL_LFUNCTION_LOCAL_FACTOR_QUADRATIC
  (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  let F := Fv v
  let R := Rv v
  let W := E2605_K31_GLOBAL.baseChange F
  let Wm := W.minimal R
  let q:ℤ := Nat.card (IsLocalRing.ResidueField R)
  let a:ℤ := q+1-Nat.card (Wm.reduction R).toAffine.Point
  W.localPolynomial R = (1:Polynomial ℤ)-C a*X+C q*X^2 := by
  dsimp
  let v := true_E2605_Kolyvagin_height_one_prime p hp hm
  have hw := true_CM31_GLOBAL_E2605_native_completion_exactly_same_model v
  rw [hw]
  exact true_CM31_E2605_ACTUAL_PADIC_LOCAL_EULER_GOOD_BRANCH p hp hm

#print axioms true_CM31_GLOBAL_E2605_native_completion_exactly_same_model
#print axioms true_CM31_global_E2605_ACTUAL_LFUNCTION_COMPLETED_GOOD_REDUCTION
#print axioms true_CM31_global_E2605_ACTUAL_LFUNCTION_LOCAL_FACTOR_QUADRATIC
end GPT6CM31TrueMaximalOrderBridge
