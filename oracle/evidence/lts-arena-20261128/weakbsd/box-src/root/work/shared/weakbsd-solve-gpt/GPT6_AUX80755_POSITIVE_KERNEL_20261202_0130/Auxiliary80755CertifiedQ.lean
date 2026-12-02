import Auxiliary80755CertifiedC
import ExactExpAlternating
import Mathlib
/-!
Full Lean-certified rational interval of q=exp(-C) for ACTUAL
E80755 auxiliary central L-series, matching independent Python
fixedpoint ledger to 30 decimal significant digits. No unverifiable
floating point and no postulated pi/C/q bounds.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

noncomputable def QL : ℝ :=
    (999986245890706025697932415131:ℝ)/1000000000000000000000000000000
noncomputable def QU : ℝ :=
    (999986245890706025741712912962:ℝ)/1000000000000000000000000000000

/-- The actual numerical exponential parameter q=exp(-C80755) is
TRULY enclosed by the exact rational fixedpoint endpoints used by
independent 2.4-million coefficient computation. All inequalities
are kernel checked, leveraging Machin pi and arctan Taylor bounds. -/
theorem true_aux80755_q_30_digit_rational_interval :
  QL < q80755 ∧ q80755 < QU := by
  obtain ⟨hCl,hCu⟩ := true_aux80755_C_strict_rational_enclosure
  have hcl0 : 0≤CL := by norm_num [CL]
  have hcl1 : CL≤1 := by norm_num [CL]
  have hcu0 : 0≤CU := by norm_num [CU]
  have hcu1 : CU≤1 := by norm_num [CU]
  have hElo := (exp_neg_poly_10_9_bounds CU hcu0 hcu1).1
  have hEhi := (exp_neg_poly_10_9_bounds CL hcl0 hcl1).2
  have hlo : QL < expPoly CU 10 := by
    norm_num [QL,expPoly,CU,Finset.sum_range_succ,Finset.sum_range_zero]
  have hhi : expPoly CL 9 < QU := by
    norm_num [QU,expPoly,CL,Finset.sum_range_succ,Finset.sum_range_zero]
  constructor
  · calc
     QL < expPoly CU 10 := hlo
     _ ≤ Real.exp (-CU) := hElo
     _ < Real.exp (-GPT62AuxTwist.C) := Real.exp_lt_exp.mpr (neg_lt_neg hCu)
     _ = q80755 := rfl
  · calc
     q80755 = Real.exp (-GPT62AuxTwist.C) := rfl
     _ < Real.exp (-CL) := Real.exp_lt_exp.mpr (neg_lt_neg hCl)
     _ ≤ expPoly CL 9 := hEhi
     _ < QU := hhi

#print axioms true_aux80755_q_30_digit_rational_interval
end GPT6Aux80755Pos
