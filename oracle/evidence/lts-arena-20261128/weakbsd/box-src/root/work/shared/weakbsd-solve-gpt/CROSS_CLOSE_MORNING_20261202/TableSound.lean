import LiteralTables
import FixedPointPower
/-! Kernel-verified literal lookup tables for bounded computation.
The candidate data are not trusted: every character and recurrence
entry is rechecked by decide +kernel, and the analytic bounds follow
from the previously proved fixed-point soundness theorems. -/
namespace CrossCloseLattice
open BSDKernelFixedPoint GPT6Aux80755Pos
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tab5_check : ∀ n:Fin 5, tab5 n.val=legFast 5 n.val := by decide +kernel
theorem tab31_check : ∀ n:Fin 31, tab31 n.val=legFast 31 n.val := by decide +kernel
theorem tab521_check : ∀ n:Fin 521, tab521 n.val=legFast 521 n.val := by decide +kernel

def fastChi (n:ℕ) : ℤ := tab5 (n%5)*tab31 (n%31)*tab521 (n%521)

theorem fastChi_correct (n:ℕ) : fastChi n=FearlessSquarefreeCoeff.χJ 80755 n := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  letI : Fact (Nat.Prime 521) := ⟨by decide⟩
  unfold fastChi
  rw [tab5_check ⟨n%5,Nat.mod_lt _ (by decide)⟩,
    tab31_check ⟨n%31,Nat.mod_lt _ (by decide)⟩,
    tab521_check ⟨n%521,Nat.mod_lt _ (by decide)⟩]
  rw [legFast_correct 5 _ (by decide),legFast_correct 31 _ (by decide),
    legFast_correct 521 _ (by decide)]
  simp only [Int.natCast_mod]
  rw [←jacobiSym.mod_left,←jacobiSym.mod_left,←jacobiSym.mod_left]
  change _=jacobiSym (n:ℤ) 80755
  rw [show (80755:ℕ)=5*31*521 by decide,jacobiSym.mul_right,jacobiSym.mul_right]

theorem table_zero : tabLo 0=smallS ∧ tabHi 0=smallS := by decide +kernel
theorem table_recurrence : ∀ n:Fin 1000,
    tabLo (n.val+1)=tabLo n.val*baseLo/smallS ∧
    tabHi (n.val+1)=tabHi n.val*baseHi/smallS+1 := by decide +kernel

theorem table_eq (n:ℕ) (hn:n≤1000) :
    tabLo n=lower smallS baseLo n ∧ tabHi n=upper smallS baseHi n := by
  induction n with
  | zero => exact table_zero
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    have h := table_recurrence ⟨n,by omega⟩
    change tabLo (n+1)=tabLo n*baseLo/smallS ∧
      tabHi (n+1)=tabHi n*baseHi/smallS+1 at h
    simpa only [lower,upper,←hl,←hu] using h

-- The two inequalities are tiny exact comparisons after 1000 certified
-- fixed-point steps at the original 30-digit precision.
theorem base_lo_check : baseLo*BSDKernelFixedPoint.S ≤ lower BSDKernelFixedPoint.S L 1000*smallS := by decide +kernel
theorem base_hi_check : upper BSDKernelFixedPoint.S U 1000*smallS ≤ baseHi*BSDKernelFixedPoint.S := by decide +kernel

theorem base_bounds :
    (baseLo:ℝ)/(smallS:ℝ) ≤ q80755^1000 ∧
      q80755^1000 ≤ (baseHi:ℝ)/(smallS:ℝ) := by
  have hs : (0:ℝ)<BSDKernelFixedPoint.S := by norm_num [BSDKernelFixedPoint.S]
  have hsmall : (0:ℝ)<smallS := by norm_num [smallS]
  have hL : (L:ℝ)/(BSDKernelFixedPoint.S:ℝ)=QL := by norm_num [L,BSDKernelFixedPoint.S,QL]
  have hU : (U:ℝ)/(BSDKernelFixedPoint.S:ℝ)=QU := by norm_num [U,BSDKernelFixedPoint.S,QU]
  have hlo := lower_sound BSDKernelFixedPoint.S L 1000 (by norm_num [BSDKernelFixedPoint.S])
  have hhi := upper_sound BSDKernelFixedPoint.S U 1000 (by norm_num [BSDKernelFixedPoint.S])
  rw [hL] at hlo
  rw [hU] at hhi
  have hlo' : (baseLo:ℝ)/(smallS:ℝ) ≤ (lower BSDKernelFixedPoint.S L 1000:ℝ)/(BSDKernelFixedPoint.S:ℝ) := by
    apply (div_le_div_iff₀ hsmall hs).mpr
    exact_mod_cast base_lo_check
  have hhi' : (upper BSDKernelFixedPoint.S U 1000:ℝ)/(BSDKernelFixedPoint.S:ℝ) ≤ (baseHi:ℝ)/(smallS:ℝ) := by
    apply (div_le_div_iff₀ hs hsmall).mpr
    exact_mod_cast base_hi_check
  exact ⟨hlo'.trans (hlo.trans (pow_le_pow_left₀ (by norm_num [QL])
    true_aux80755_q_30_digit_rational_interval.1.le _)),
    (pow_le_pow_left₀ q80755_pos.le true_aux80755_q_30_digit_rational_interval.2.le _).trans
      (hhi.trans hhi')⟩

theorem table_bounds (n:ℕ) (hn:n≤1000) :
    (tabLo n:ℝ)/(smallS:ℝ) ≤ q80755^(1000*n) ∧
      q80755^(1000*n) ≤ (tabHi n:ℝ)/(smallS:ℝ) := by
  rw [pow_mul,(table_eq n hn).1,(table_eq n hn).2]
  exact ⟨(lower_sound smallS baseLo n (by norm_num [smallS])).trans
    (pow_le_pow_left₀ (by positivity) base_bounds.1 _),
    (pow_le_pow_left₀ (by positivity) base_bounds.2 _).trans
    (upper_sound smallS baseHi n (by norm_num [smallS]))⟩

#print axioms tab5_check
#print axioms tab31_check
#print axioms tab521_check
#print axioms fastChi_correct
#print axioms table_recurrence
#print axioms base_lo_check
#print axioms base_hi_check
#print axioms table_bounds
end CrossCloseLattice
