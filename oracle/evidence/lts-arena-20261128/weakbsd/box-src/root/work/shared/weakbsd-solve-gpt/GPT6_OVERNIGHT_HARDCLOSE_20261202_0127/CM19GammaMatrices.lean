import Hecke19CMHorizontalForms
import Hecke7CMRelations
import Mathlib
/-!
Direct truly level-N arithmetic-to-geometry bridge for two *distinct*
Hecke primes 7 and 19 in discriminant -31. Their same nonprincipal
ideal class is now witnessed by explicit gamma ∈ Γ0(217152800):
 c=-4*N, det=1, and both gamma transforms of the actual CM point
satisfy genuine cross-multiplied Möbius identities. This does not
assume global modular equivariance of elliptic qlog, which is the
separate missing analytic/geometric theorem.
-/
namespace GPT6HardTrace
open Complex GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem gamma19_a_det_one :
  (-368509017:ℤ)*7540247-3198956*(-868611200)=1 := by norm_num

theorem gamma19_b_det_one :
  (-642807291:ℤ)*379802189-281068925*(-868611200)=1 := by norm_num

theorem gamma19_common_lower_left_is_multiple_conductor :
  (-868611200:ℤ) = -4*217152800 := by norm_num

private theorem actual_tau0_quadratic_explicit :
  (217152800:ℂ)*(tau (0:Fin 3))^2 +
  (-26390863:ℂ)*tau (0:Fin 3) + 801829=0 := by
  have h := true_CM31_tau_quadratic (0:Fin 3)
  convert h using 1 <;> norm_num [heegnerA,heegnerB,heegnerC]

/-- Genuine p19 horizontal b8 CM neighbor is linked to p7 H1 by an
SL2(Z) element with c=-4*217152800. Cross multiplication avoids any
unproved nonzero-denominator assumption. -/
theorem gamma19_a_CM_tau_cross :
  (19:ℂ)*((-368509017:ℂ)*tau (0:Fin 3)+7*3198956) =
  (tau (0:Fin 3)+8)*((-868611200:ℂ)*tau (0:Fin 3)+7*7540247) := by
  linear_combination 4*actual_tau0_quadratic_explicit

/-- The other p19 horizontal b14 neighbor is linked to the p7 b3
class by another level-N SL2 matrix with identical c=-4N. -/
theorem gamma19_b_CM_tau_cross :
  (19:ℂ)*((-642807291:ℂ)*(tau (0:Fin 3)+3)+7*281068925) =
  (tau (0:Fin 3)+14)*((-868611200:ℂ)*(tau (0:Fin 3)+3)+7*379802189) := by
  linear_combination 4*actual_tau0_quadratic_explicit

#print axioms gamma19_a_det_one
#print axioms gamma19_b_det_one
#print axioms gamma19_common_lower_left_is_multiple_conductor
#print axioms gamma19_a_CM_tau_cross
#print axioms gamma19_b_CM_tau_cross
end GPT6HardTrace
