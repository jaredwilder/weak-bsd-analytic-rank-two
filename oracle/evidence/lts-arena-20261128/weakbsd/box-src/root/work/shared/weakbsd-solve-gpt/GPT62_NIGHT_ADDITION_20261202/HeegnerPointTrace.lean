import ScaledActualHom
import Hecke7TrueHeegnerTrace
/-! Transfer the actual full Hecke-7 logarithm identity and genuine CM31
three-point trace to the peer's actual elliptic point group. The arbitrary
scale is retained: this is not yet a normalized modular parametrization. -/
namespace GPT62Night
open Complex WeierstrassCurve FearlessGeometry FearlessSquarefreeAnalytic
open scoped BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def logMap (n:ℕ) (hn:0<n) (m:ℂ) : ℂ →+ (EC n).toAffine.Point where
  toFun := fun q => actualHom n hn (scale n hn*m*q)
  map_zero' := by simp
  map_add' x y := by rw [mul_add,map_add]

theorem qlog_same (E:WeierstrassCurve ℚ) (z:ℂ) :
    FearlessGeometry.qlog E z = GPT6HardTrace.qlog E z := rfl
theorem tau_same (i:Fin 3) : FearlessGeometry.tau i = GPT6HardTrace.tau i := rfl

theorem phi_eq_logMap (n:ℕ) (hn:0<n) (m z:ℂ) :
    phi n hn m z = logMap n hn m (GPT6HardTrace.qlog (W n) z) := by
  rfl

theorem actual_Hecke7_point_group (m z:ℂ) (hz:0<z.im) :
    (∑ b:ZMod 7, phi 2605 (by decide) m ((z+(b.val:ℝ):ℂ)/7)) +
      phi 2605 (by decide) m (7*z) = 0 := by
  let f := logMap 2605 (by decide) m
  have hh := congrArg f (GPT6HardTrace.actual_E2605_Hecke7_qlog_geometric z hz)
  simp only [map_add,map_sum,map_zero] at hh
  simpa only [phi_eq_logMap] using hh

theorem actual_cmSum_eq_logMap (m:ℂ) :
    cmSum m = logMap 2605 (by decide) m GPT6HardTrace.actual_CM31_heegner_E2605_logTrace := by
  unfold cmSum GPT6HardTrace.actual_CM31_heegner_E2605_logTrace
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold cmPoint
  rw [phi_eq_logMap,tau_same]

noncomputable def vertical7PointTrace (m:ℂ) : (EC 2605).toAffine.Point :=
  ∑ b ∈ ((Finset.univ : Finset (ZMod 7)).erase 0).erase 3,
    phi 2605 (by decide) m ((GPT6HardTrace.tau (0:Fin 3)+(b.val:ℝ):ℂ)/7)

theorem vertical_trace_eq_logMap (m:ℂ) :
    vertical7PointTrace m = logMap 2605 (by decide) m GPT6HardTrace.vertical7LogTrace := by
  unfold vertical7PointTrace GPT6HardTrace.vertical7LogTrace
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  exact phi_eq_logMap _ _ _ _

theorem actual_CM31_Hecke7_point_trace (m:ℂ) :
    cmSum m =
      phi 2605 (by decide) m (GPT6HardTrace.tau (0:Fin 3)) -
      phi 2605 (by decide) m (7*GPT6HardTrace.tau (0:Fin 3)) -
      vertical7PointTrace m := by
  let f := logMap 2605 (by decide) m
  have hh := congrArg f GPT6HardTrace.actual_E2605_CM31_Hecke7_horizontal_vertical_trace
  simp only [map_sub] at hh
  rw [actual_cmSum_eq_logMap,phi_eq_logMap,phi_eq_logMap,vertical_trace_eq_logMap]
  exact hh

theorem actual_cmSum_zero_iff_lattice (m:ℂ) :
    cmSum m = 0 ↔
      scale 2605 (by decide)*m*GPT6HardTrace.actual_CM31_heegner_E2605_logTrace ∈ square.lattice := by
  rw [actual_cmSum_eq_logMap]
  exact FearlessGeometry.point_zero_iff _ _ _

theorem actual_cmSum_nsmul_zero_iff_lattice (m:ℂ) (k:ℕ) :
    k • cmSum m = 0 ↔
      (k:ℂ)*(scale 2605 (by decide)*m*GPT6HardTrace.actual_CM31_heegner_E2605_logTrace) ∈ square.lattice := by
  rw [actual_cmSum_eq_logMap,← map_nsmul]
  change FearlessGeometry.point 2605 (by decide)
    (scale 2605 (by decide)*m*(k • GPT6HardTrace.actual_CM31_heegner_E2605_logTrace)) = 0 ↔ _
  rw [FearlessGeometry.point_zero_iff,nsmul_eq_mul]
  congr 1
  ring

#print axioms actual_Hecke7_point_group
#print axioms actual_CM31_Hecke7_point_trace
#print axioms actual_cmSum_zero_iff_lattice
#print axioms actual_cmSum_nsmul_zero_iff_lattice
end GPT62Night
