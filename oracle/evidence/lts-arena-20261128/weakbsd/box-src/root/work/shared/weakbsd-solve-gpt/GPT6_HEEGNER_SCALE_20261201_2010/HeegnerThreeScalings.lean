import HeegnerScaleCore
import Mathlib
/-!
PRODUCTION kernel certificates: the ACTUAL 217152800 and 1520069600
Heegner ideal lattices of discriminant -31, level E2605 conductor,
are principal multiples of the 3 CM reduced ideals 1,Q,P.
Explicit small conjugate scaling elements show this directly.
-/
namespace GPT6CMHeegnerScale
open GPT6GZKFullStrike GPT6CMClass31
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def T0 : O := cmOmega-13195432
def T2 : O := cmOmega+855415768

def scale0 : O := ⟨-2847,-4937⟩
def scale1 : O := ⟨-48037,-7027⟩
def scale2 : O := ⟨-33802,17658⟩

/-- The arithmetic is a NORM identity, not a numerically guessed
fractional equivalence: each scaling element is the true conjugate
of the FIRST large-ideal basis vector under the peer's exact SL2. -/
theorem scale0_is_actual_CM_conjugate :
  scale0 = cmConjugate ((300:O)*(217152800:O)+(4937:O)*T0) := by
  decide

theorem scale1_is_actual_CM_conjugate :
  scale1 = cmConjugate ((61:O)*(1520069600:O)+(7027:O)*T0) := by
  decide

theorem scale2_is_actual_CM_conjugate :
  scale2 = cmConjugate ((9937:O)*(1520069600:O)+(-17658:O)*T2) := by
  decide

/-- All six exact coefficient products are checked by the Lean kernel.
The SL2 determinants and matrix data also match the peer Heegner
form reductions, not an arbitrary matching of ideal generators. -/
theorem scale0_first :
  ((300:O)*(217152800:O)+(4937:O)*T0)*scale0 =
   (217152800:O)*1 := by
  decide

theorem scale0_second :
  ((-173:O)*(217152800:O)+(-2847:O)*T0)*scale0 =
   (217152800:O)*cmOmega := by
  decide

theorem scale1_first :
  ((61:O)*(1520069600:O)+(7027:O)*T0)*scale1 =
   (1520069600:O)*2 := by
  decide

theorem scale1_second :
  ((-239:O)*(1520069600:O)+(-27532:O)*T0)*scale1 =
   (1520069600:O)*(cmOmega-1) := by
  decide

theorem scale2_first :
  ((9937:O)*(1520069600:O)+(-17658:O)*T2)*scale2 =
   (1520069600:O)*2 := by
  decide

theorem scale2_second :
  ((9511:O)*(1520069600:O)+(-16901:O)*T2)*scale2 =
   (1520069600:O)*cmOmega := by
  decide

/-- Actual three conductor-level Heegner quadratic ideal lattices,
not the tiny form proxies. -/
def levelIdeal0 : Ideal O := Ideal.span {(217152800:O),T0}
def levelIdeal1 : Ideal O := Ideal.span {(1520069600:O),T0}
def levelIdeal2 : Ideal O := Ideal.span {(1520069600:O),T2}

/-- FIRST HUGE HEegner ideal belongs to the unit principal class. -/
theorem levelIdeal0_principal_scaled :
  levelIdeal0 * Ideal.span {scale0} =
     Ideal.span {(217152800:O)} * Ideal.span {(1:O),cmOmega} := by
  exact actual_CM_ideal_scaling
    (217152800:O) T0 (1:O) cmOmega scale0
    300 (-173) 4937 (-2847) (by norm_num)
    scale0_first scale0_second

/-- SECOND HUGE HEegner ideal belongs to the conjugate CM prime class. -/
theorem levelIdeal1_conjugate_prime_scaled :
  levelIdeal1 * Ideal.span {scale1} =
     Ideal.span {(1520069600:O)} * Ideal.span {(2:O),cmOmega-1} := by
  exact actual_CM_ideal_scaling
    (1520069600:O) T0 (2:O) (cmOmega-1) scale1
    61 (-239) 7027 (-27532) (by norm_num)
    scale1_first scale1_second

/-- THIRD HUGE HEegner ideal belongs to the other CM prime class. -/
theorem levelIdeal2_prime_scaled :
  levelIdeal2 * Ideal.span {scale2} =
     Ideal.span {(1520069600:O)} * Ideal.span {(2:O),cmOmega} := by
  exact actual_CM_ideal_scaling
    (1520069600:O) T2 (2:O) cmOmega scale2
    9937 9511 (-17658) (-16901) (by norm_num)
    scale2_first scale2_second

#print axioms scale0_is_actual_CM_conjugate
#print axioms scale1_is_actual_CM_conjugate
#print axioms scale2_is_actual_CM_conjugate
#print axioms scale0_first
#print axioms scale0_second
#print axioms scale1_first
#print axioms scale1_second
#print axioms scale2_first
#print axioms scale2_second
#print axioms levelIdeal0_principal_scaled
#print axioms levelIdeal1_conjugate_prime_scaled
#print axioms levelIdeal2_prime_scaled
end GPT6CMHeegnerScale
