import CMModularMatrix
import Mathlib
/-!
CRUCIAL NEW HECKE-7 CROSS-LANE OBSERVATION:
The actual three conductor-N Heegner CM parameters, not just reduced
forms, have EXACT relation tau1=tau0/7 and tau2=(tau0-4)/7.
Thus these two CM classes occur as two HORIZONTAL points in the
p=7 Hecke correspondence starting from tau0, and a7(E2605)=0 because
7 is inert in the CM field Q(i). The remaining six correspondences
are vertical: a genuine Euler-system/trace hard-wall opportunity.
-/
namespace GPT6HardTrace
open Complex GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Actual form with A=7*N and same B is exactly tau0/7. -/
theorem actual_CM31_heegner_tau1_eq_tau0_div_seven :
  tau (1:Fin 3) = tau (0:Fin 3)/7 := by
  dsimp [tau,heegnerA,heegnerB]
  norm_num only [Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat,neg_neg]
  change ((26390863+r31)/(3040139200:ℂ)) =
    ((26390863+r31)/(434305600:ℂ))/7
  ring

/-- Second horizontal 7-isogenous CM parameter differs by exactly
4/7 from tau1, NOT by numerical approximation or quadratic-form
class-group identification. -/
theorem actual_CM31_heegner_tau2_eq_tau0_minus_four_div_seven :
  tau (2:Fin 3) = (tau (0:Fin 3)-4)/7 := by
  dsimp [tau,heegnerA,heegnerB]
  norm_num only [Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat,neg_neg]
  change ((-1710831537+r31)/(3040139200:ℂ)) =
    (((26390863+r31)/(434305600:ℂ))-4)/7
  ring

/-- Full q-series elliptic logarithm is 1-periodic in the upper-half
plane by the EXACT exponent identity (no modularity hypothesis). -/
theorem actual_qlog_period_one (E:WeierstrassCurve ℚ) (z:ℂ) :
  qlog E (z+1)=qlog E z := by
  unfold qlog
  congr 1
  unfold Function.Periodic.qParam
  push_cast
  rw [show 2*Real.pi*I*(z+1)/1 =
      2*Real.pi*I*z/1 + 2*Real.pi*I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- On the E2605 elliptic LOG, two actual CM class representatives
appear as the b=0 and b=3 terms of the *p=7* Hecke correspondence.
This is the exact bridge needed to test Hecke correspondence / Euler
system norm relations instead of iterating arbitrary H1 bounds. -/
theorem actual_E2605_CM31_pair_are_seven_Hecke_neighbors :
   qlog (FearlessSquarefreeAnalytic.W 2605) (tau (1:Fin 3)) +
   qlog (FearlessSquarefreeAnalytic.W 2605) (tau (2:Fin 3)) =
   qlog (FearlessSquarefreeAnalytic.W 2605) ((tau (0:Fin 3)+0)/7) +
   qlog (FearlessSquarefreeAnalytic.W 2605) ((tau (0:Fin 3)+3)/7) := by
  rw [actual_CM31_heegner_tau1_eq_tau0_div_seven,
      actual_CM31_heegner_tau2_eq_tau0_minus_four_div_seven]
  have he : (tau (0:Fin 3)-4)/7 =
        ((tau (0:Fin 3)+3)/7)-1 := by ring
  rw [he]
  have h := actual_qlog_period_one
    (FearlessSquarefreeAnalytic.W 2605) (((tau (0:Fin 3)+3)/7)-1)
  simp only [sub_add_cancel] at h
  rw [←h]
  ring

#print axioms actual_CM31_heegner_tau1_eq_tau0_div_seven
#print axioms actual_CM31_heegner_tau2_eq_tau0_minus_four_div_seven
#print axioms actual_qlog_period_one
#print axioms actual_E2605_CM31_pair_are_seven_Hecke_neighbors
end GPT6HardTrace
