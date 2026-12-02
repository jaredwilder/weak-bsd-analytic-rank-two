import ActualHalvingDescent
import Hecke19UpperHalf
import Gamma19Mobius
/-! Genuine point-group norm at the second certified split Hecke prime. -/
namespace GPT62Night
open Complex WeierstrassCurve FearlessGeometry FearlessSquarefreeAnalytic
open scoped BigOperators
set_option maxHeartbeats 10000000
theorem actual_Hecke19_point_group (m z:ℂ) (hz:0<z.im) :
    (∑ b:ZMod 19, phi 2605 (by decide) m ((z+(b.val:ℝ):ℂ)/19)) +
      phi 2605 (by decide) m (19*z) = 0 := by
  let f := logMap 2605 (by decide) m
  have hh := congrArg f (GPT6HardTrace.actual_E2605_Hecke19_qlog_geometric z hz)
  simp only [map_add,map_sum,map_zero] at hh
  simpa only [phi_eq_logMap] using hh
theorem actual_Hecke7_and_19 (m z:ℂ) (hz:0<z.im) :
    (∑ b:ZMod 7, phi 2605 (by decide) m ((z+(b.val:ℝ):ℂ)/7)) +
      phi 2605 (by decide) m (7*z) =
    (∑ b:ZMod 19, phi 2605 (by decide) m ((z+(b.val:ℝ):ℂ)/19)) +
      phi 2605 (by decide) m (19*z) := by
  rw [actual_Hecke7_point_group m z hz,actual_Hecke19_point_group m z hz]
#print axioms actual_Hecke19_point_group
#print axioms actual_Hecke7_and_19
end GPT62Night
