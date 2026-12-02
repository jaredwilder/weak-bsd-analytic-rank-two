import Actual80755FiniteRankZeroGate
import PiMachinRational
import Mathlib
/-!
Exact rational enclosure for *the actual E80755* analytic
expansion scale C=2*pi/sqrt(2*(4*80755)^2), using a kernel-proved
15-digit Machin pi estimate. This discharges the irrational C
interval used by independent external 2.4m coefficient computation.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

noncomputable def CL : ℝ := (5501681553041126453:ℝ)/400000000000000000000000
noncomputable def CU : ℝ := (4298188713313393723:ℝ)/312500000000000000000000
private noncomputable def pilo : ℝ := (314159265358979:ℝ)/100000000000000
private noncomputable def pihi : ℝ := (314159265358980:ℝ)/100000000000000

theorem true_aux80755_C_strict_rational_enclosure :
  CL < GPT62AuxTwist.C ∧ GPT62AuxTwist.C < CU := by
  have hpi : pilo < Real.pi ∧ Real.pi < pihi := pi_15_digits_exact
  let s:ℝ := Real.sqrt (2*((4*80755:ℕ):ℝ)^2)
  have hspos:0<s := by
    dsimp [s]
    positivity
  have hs2 : s^2=2*((4*80755:ℕ):ℝ)^2 := by
    dsimp [s]
    rw [Real.sq_sqrt (by positivity)]
  have hcl0 : 0<CL := by norm_num [CL]
  have hcu0 : 0<CU := by norm_num [CU]
  have hpl0 : 0<pilo := by norm_num [pilo]
  have hpu0 : 0<pihi := by norm_num [pihi]
  have hcl : CL^2*(2*((4*80755:ℕ):ℝ)^2) < (2*pilo)^2 := by
    norm_num [CL,pilo]
  have hcu : (2*pihi)^2 < CU^2*(2*((4*80755:ℕ):ℝ)^2) := by
    norm_num [CU,pihi]
  have hcl' : (CL*s)^2 < (2*pilo)^2 := by
    rw [mul_pow,hs2]
    exact hcl
  have hcu' : (2*pihi)^2 < (CU*s)^2 := by
    calc
      (2*pihi)^2 < CU^2*(2*((4*80755:ℕ):ℝ)^2) := hcu
      _ = (CU*s)^2 := by rw [mul_pow,hs2]
  have hlow : CL*s < 2*pilo := by
    nlinarith [mul_nonneg hcl0.le hspos.le]
  have hupper : 2*pihi < CU*s := by
    nlinarith [mul_nonneg hcu0.le hspos.le]
  change CL<2*Real.pi/s ∧ 2*Real.pi/s<CU
  constructor
  · apply (lt_div_iff₀ hspos).mpr
    linarith
  · apply (div_lt_iff₀ hspos).mpr
    linarith

#print axioms true_aux80755_C_strict_rational_enclosure
end GPT6Aux80755Pos
