import AssemblyCore
import Table
import Panel00
import Panel01
import Panel02
import Panel03
import Panel04
import Panel05
import Panel06
import Panel07
import Panel08
import Panel09
import Panel10
import Panel11
import Panel12
import Panel13
import Panel14
import Panel15
import Panel16
import Panel17
import Panel18
import Panel19
import Panel20
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
theorem certified_second_moment : (6821/100:ℝ) ≤ ∫ t in Ioi (1:ℝ), Real.log t^2*f t := by
  have p00 : ((-191/25):ℝ) ≤ J 1 2 := by
    have h := panel00 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a00 := p00
  have p01 : ((-29/5):ℝ) ≤ J 2 3 := by
    have h := panel01 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a01 : ((-336/25):ℝ) ≤ J 1 3 := by
    have h := lower_extend 1 2 3 ((-191/25)) ((-29/5)) (by norm_num) (by norm_num) (by norm_num) a00 p01
    convert h using 1 <;> norm_num
  have p02 : ((-89/20):ℝ) ≤ J 3 4 := by
    have h := panel02 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a02 : ((-1789/100):ℝ) ≤ J 1 4 := by
    have h := lower_extend 1 3 4 ((-336/25)) ((-89/20)) (by norm_num) (by norm_num) (by norm_num) a01 p02
    convert h using 1 <;> norm_num
  have p03 : ((-153/50):ℝ) ≤ J 4 5 := by
    have h := panel03 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a03 : ((-419/20):ℝ) ≤ J 1 5 := by
    have h := lower_extend 1 4 5 ((-1789/100)) ((-153/50)) (by norm_num) (by norm_num) (by norm_num) a02 p03
    convert h using 1 <;> norm_num
  have p04 : ((-37/20):ℝ) ≤ J 5 6 := by
    have h := panel04 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a04 : ((-114/5):ℝ) ≤ J 1 6 := by
    have h := lower_extend 1 5 6 ((-419/20)) ((-37/20)) (by norm_num) (by norm_num) (by norm_num) a03 p04
    convert h using 1 <;> norm_num
  have p05 : ((-77/100):ℝ) ≤ J 6 7 := by
    have h := panel05 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a05 : ((-2357/100):ℝ) ≤ J 1 7 := by
    have h := lower_extend 1 6 7 ((-114/5)) ((-77/100)) (by norm_num) (by norm_num) (by norm_num) a04 p05
    convert h using 1 <;> norm_num
  have p06 : ((11/100):ℝ) ≤ J 7 8 := by
    have h := panel06 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a06 : ((-1173/50):ℝ) ≤ J 1 8 := by
    have h := lower_extend 1 7 8 ((-2357/100)) ((11/100)) (by norm_num) (by norm_num) (by norm_num) a05 p06
    convert h using 1 <;> norm_num
  have p07 : ((77/100):ℝ) ≤ J 8 9 := by
    have h := panel07 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a07 : ((-2269/100):ℝ) ≤ J 1 9 := by
    have h := lower_extend 1 8 9 ((-1173/50)) ((77/100)) (by norm_num) (by norm_num) (by norm_num) a06 p07
    convert h using 1 <;> norm_num
  have p08 : ((67/50):ℝ) ≤ J 9 10 := by
    have h := panel08 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a08 : ((-427/20):ℝ) ≤ J 1 10 := by
    have h := lower_extend 1 9 10 ((-2269/100)) ((67/50)) (by norm_num) (by norm_num) (by norm_num) a07 p08
    convert h using 1 <;> norm_num
  have p09 : ((152/25):ℝ) ≤ J 10 15 := by
    have h := panel09 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a09 : ((-1527/100):ℝ) ≤ J 1 15 := by
    have h := lower_extend 1 10 15 ((-427/20)) ((152/25)) (by norm_num) (by norm_num) (by norm_num) a08 p09
    convert h using 1 <;> norm_num
  have p10 : ((583/50):ℝ) ≤ J 15 20 := by
    have h := panel10 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a10 : ((-361/100):ℝ) ≤ J 1 20 := by
    have h := lower_extend 1 15 20 ((-1527/100)) ((583/50)) (by norm_num) (by norm_num) (by norm_num) a09 p10
    convert h using 1 <;> norm_num
  have p11 : ((324/25):ℝ) ≤ J 20 25 := by
    have h := panel11 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a11 : ((187/20):ℝ) ≤ J 1 25 := by
    have h := lower_extend 1 20 25 ((-361/100)) ((324/25)) (by norm_num) (by norm_num) (by norm_num) a10 p11
    convert h using 1 <;> norm_num
  have p12 : ((309/25):ℝ) ≤ J 25 30 := by
    have h := panel12 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a12 : ((2171/100):ℝ) ≤ J 1 30 := by
    have h := lower_extend 1 25 30 ((187/20)) ((309/25)) (by norm_num) (by norm_num) (by norm_num) a11 p12
    convert h using 1 <;> norm_num
  have p13 : ((549/50):ℝ) ≤ J 30 35 := by
    have h := panel13 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a13 : ((3269/100):ℝ) ≤ J 1 35 := by
    have h := lower_extend 1 30 35 ((2171/100)) ((549/50)) (by norm_num) (by norm_num) (by norm_num) a12 p13
    convert h using 1 <;> norm_num
  have p14 : ((189/20):ℝ) ≤ J 35 40 := by
    have h := panel14 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a14 : ((2107/50):ℝ) ≤ J 1 40 := by
    have h := lower_extend 1 35 40 ((3269/100)) ((189/20)) (by norm_num) (by norm_num) (by norm_num) a13 p14
    convert h using 1 <;> norm_num
  have p15 : ((203/25):ℝ) ≤ J 40 45 := by
    have h := panel15 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a15 : ((2513/50):ℝ) ≤ J 1 45 := by
    have h := lower_extend 1 40 45 ((2107/50)) ((203/25)) (by norm_num) (by norm_num) (by norm_num) a14 p15
    convert h using 1 <;> norm_num
  have p16 : ((649/100):ℝ) ≤ J 45 50 := by
    have h := panel16 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a16 : ((227/4):ℝ) ≤ J 1 50 := by
    have h := lower_extend 1 45 50 ((2513/50)) ((649/100)) (by norm_num) (by norm_num) (by norm_num) a15 p16
    convert h using 1 <;> norm_num
  have p17 : ((573/50):ℝ) ≤ J 50 75 := by
    have h := panel17 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a17 : ((6821/100):ℝ) ≤ J 1 75 := by
    have h := lower_extend 1 50 75 ((227/4)) ((573/50)) (by norm_num) (by norm_num) (by norm_num) a16 p17
    convert h using 1 <;> norm_num
  have p18 : ((0):ℝ) ≤ J 75 100 := by
    have h := panel18 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a18 : ((6821/100):ℝ) ≤ J 1 100 := by
    have h := lower_extend 1 75 100 ((6821/100)) ((0)) (by norm_num) (by norm_num) (by norm_num) a17 p18
    convert h using 1 <;> norm_num
  have p19 : ((0):ℝ) ≤ J 100 125 := by
    have h := panel19 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a19 : ((6821/100):ℝ) ≤ J 1 125 := by
    have h := lower_extend 1 100 125 ((6821/100)) ((0)) (by norm_num) (by norm_num) (by norm_num) a18 p19
    convert h using 1 <;> norm_num
  have p20 : ((0):ℝ) ≤ J 125 150 := by
    have h := panel20 actual_table
    norm_num at h
    simpa [J, neg_div] using h
  have a20 : ((6821/100):ℝ) ≤ J 1 150 := by
    have h := lower_extend 1 125 150 ((6821/100)) ((0)) (by norm_num) (by norm_num) (by norm_num) a19 p20
    convert h using 1 <;> norm_num
  apply full_lower _ a20
  have h := nodeq21.2
  norm_num at h
  exact h.trans (by norm_num)
theorem actual_E34_weakBSD :
    WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeCoeff.EnQ 34).toAffine := by
  apply weakBSD_of_positive_moment
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 6821/100) certified_second_moment
theorem original_E34_weakBSD :
    WeierstrassCurve.Affine.NumberField.WeakBSD R2.E := by
  rw [← E34ComplexPeriod.true_E34_native_analytic_is_Claude_unconditional_rank2_curve]
  exact actual_E34_weakBSD
theorem actual_E34_analytic_order_two :
    analyticOrderAt E34Local2.actualE34AnalyticL 1 = 2 := by
  obtain ⟨L,hL,hord⟩ := actual_E34_weakBSD
  have h := meromorphicOrderAt_congr (E34Local2.true_E34_actual_HasseWeil_has_analytic_continuation.hasMeromorphicContinuation.unique hL 1)
  rw [hord,E34ComplexPeriod.true_original_E34_analytic_model_algebraic_rank_two] at h
  rw [(E34Local2.true_E34_actual_HasseWeil_has_analytic_continuation.1 1).meromorphicOrderAt_eq] at h
  cases hh : analyticOrderAt E34Local2.actualE34AnalyticL 1 with
  | top => simp [hh] at h
  | coe n =>
    simp [hh] at h
    have hn : n = 2 := by exact_mod_cast h
    simp [hn]
theorem actual_E34_second_derivative_nonzero :
    iteratedDeriv 2 E34Local2.actualE34AnalyticL 1 ≠ 0 := by
  exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (E34Local2.true_E34_actual_HasseWeil_has_analytic_continuation.1 1)).mp
      actual_E34_analytic_order_two).2
#print axioms actual_E34_second_derivative_nonzero
#print axioms certified_second_moment
#print axioms actual_E34_weakBSD
#print axioms original_E34_weakBSD
#print axioms actual_E34_analytic_order_two
end E34Cert
