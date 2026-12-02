import FearlessAnalyticDivisionSeries
import FearlessUniversalFrickeControls
/-! Two integer convergence tests isolate the two BSD inequalities.
These are proof obligations, not numerical guesses at the rank. -/
namespace FearlessTwoSpectralTests
open FearlessAnalyticDivisionSeries FearlessUniversalCloseV3
open Complex Filter Set Asymptotics
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def lowerTest (E:WeierstrassCurve ℚ) (L:ℂ→ℂ) : Prop :=
  ¬ LSeriesSummable (weight L) ((Module.finrank ℤ E.toAffine.Point:ℂ)+1)
noncomputable def upperTest (E:WeierstrassCurve ℚ) (L:ℂ→ℂ) : Prop :=
  LSeriesSummable (weight L) ((Module.finrank ℤ E.toAffine.Point:ℂ)+2)

theorem lower_iff (E:WeierstrassCurve ℚ) (L:ℂ→ℂ) (r:ℕ)
    (hL:AnalyticAt ℂ L 1) (hr:analyticOrderAt L 1=r) :
    lowerTest E L ↔ Module.finrank ℤ E.toAffine.Point ≤ r := by
  unfold lowerTest
  rw [FearlessAnalyticDivisionSeries.summable_iff L r hL hr]
  simp only [Complex.add_re,Complex.natCast_re,Complex.one_re,not_lt]
  constructor <;> intro h
  · have hh : (Module.finrank ℤ E.toAffine.Point:ℝ) ≤ r := by linarith
    exact_mod_cast hh
  · have hh : (Module.finrank ℤ E.toAffine.Point:ℝ) ≤ r := by exact_mod_cast h
    linarith

theorem upper_iff (E:WeierstrassCurve ℚ) (L:ℂ→ℂ) (r:ℕ)
    (hL:AnalyticAt ℂ L 1) (hr:analyticOrderAt L 1=r) :
    upperTest E L ↔ r ≤ Module.finrank ℤ E.toAffine.Point := by
  unfold upperTest
  rw [FearlessAnalyticDivisionSeries.summable_iff L r hL hr]
  simp only [Complex.add_re,Complex.natCast_re]
  norm_num
  constructor <;> intro h
  · have hh : (r:ℝ)<(Module.finrank ℤ E.toAffine.Point:ℝ)+1 := by linarith
    have hh' : r<Module.finrank ℤ E.toAffine.Point+1 := by exact_mod_cast hh
    omega
  · have hh : (r:ℝ)≤(Module.finrank ℤ E.toAffine.Point:ℝ) := by exact_mod_cast h
    linarith

theorem close (E:WeierstrassCurve ℚ) [E.IsElliptic] (L:ℂ→ℂ) (r:ℕ)
    (hL:HasseWeil.HasAnalyticContinuation E.toAffine L) (hr:analyticOrderAt L 1=r)
    (hlo:lowerTest E L) (hhi:upperTest E L) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine := by
  have he := le_antisymm ((upper_iff E L r (hL.1 1) hr).mp hhi)
    ((lower_iff E L r (hL.1 1) hr).mp hlo)
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,hr,he]
  rfl

theorem E2605_arithmetic_tests :
    ¬ LSeriesSummable (FearlessDivisionZeta.coeff (FearlessSquarefreeAnalytic.W 2605).toAffine.Point) 4 ∧
    LSeriesSummable (FearlessDivisionZeta.coeff (FearlessSquarefreeAnalytic.W 2605).toAffine.Point) 5 := by
  haveI : (FearlessSquarefreeAnalytic.W 2605).IsElliptic := by
    have he : FearlessSquarefreeAnalytic.W 2605 = (⟨0,0,0,-6786025,0⟩ : WeierstrassCurve ℚ) := by
      ext <;> norm_num [FearlessSquarefreeCoeff.EnQ]
    rw [he]
    infer_instance
  rw [FearlessDivisionZeta.elliptic_arithmetic_series, FearlessDivisionZeta.elliptic_arithmetic_series,
      FearlessClose2605Final.rank_exact]
  norm_num

theorem power_order (r:ℕ) : analyticOrderAt (fun z:ℂ => (z-1)^r) 1=r := by
  have h : AnalyticAt ℂ (fun z:ℂ => (z-1)^r) 1 := by fun_prop
  apply h.analyticOrderAt_eq_natCast.mpr
  refine ⟨fun _=>1,analyticAt_const,one_ne_zero,?_⟩
  exact Eventually.of_forall (fun _=>by simp [smul_eq_mul])

theorem control_rank3 :
    ¬ LSeriesSummable (weight (fun z:ℂ => (z-1)^3)) 4 ∧
    LSeriesSummable (weight (fun z:ℂ => (z-1)^3)) 5 := by
  have h : AnalyticAt ℂ (fun z:ℂ => (z-1)^3) 1 := by fun_prop
  rw [FearlessAnalyticDivisionSeries.summable_iff _ 3 h (power_order 3),
      FearlessAnalyticDivisionSeries.summable_iff _ 3 h (power_order 3)]
  norm_num

theorem reject_rank2 :
    LSeriesSummable (weight (fun z:ℂ => (z-1)^2)) 4 := by
  have h : AnalyticAt ℂ (fun z:ℂ => (z-1)^2) 1 := by fun_prop
  rw [FearlessAnalyticDivisionSeries.summable_iff _ 2 h (power_order 2)]
  norm_num

theorem reject_rank4 :
    ¬ LSeriesSummable (weight (fun z:ℂ => (z-1)^4)) 5 := by
  have h : AnalyticAt ℂ (fun z:ℂ => (z-1)^4) 1 := by fun_prop
  rw [FearlessAnalyticDivisionSeries.summable_iff _ 4 h (power_order 4)]
  norm_num

#print axioms lower_iff
#print axioms upper_iff
#print axioms close
#print axioms E2605_arithmetic_tests
#print axioms control_rank3
#print axioms reject_rank2
#print axioms reject_rank4
end FearlessTwoSpectralTests
