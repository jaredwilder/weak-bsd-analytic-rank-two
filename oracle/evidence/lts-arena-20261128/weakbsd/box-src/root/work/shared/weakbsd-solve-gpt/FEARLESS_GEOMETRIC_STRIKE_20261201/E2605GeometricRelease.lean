import FrickePrimitive
/-! Specialize the actual geometric map to the conductor of E2605. -/
namespace FearlessGeometry
open Complex FearlessSquarefreeAnalytic FearlessUniversalFricke
set_option maxHeartbeats 10000000

noncomputable def s2605 : ℝ := 1/Real.sqrt 217152800

theorem s2605_pos : 0<s2605 := by unfold s2605; positivity

theorem s2605_C : 2*Real.pi*s2605=FearlessExplicit2605.C := by
  unfold s2605 FearlessExplicit2605.C
  norm_num
  ring

theorem s2605_sq : (s2605:ℂ)^2=1/217152800 := by
  unfold s2605
  rw [←Complex.ofReal_pow]
  have h : (Real.sqrt 217152800)^2=217152800 := Real.sq_sqrt (by norm_num)
  rw [div_pow,one_pow,h]
  norm_num

theorem E2605_primitive_fricke (z:ℂ) (hz:0<z.im) :
    qlog (W 2605) (-1/(217152800*z))=qlog (W 2605) z := by
  have hh := primitive_fricke (W 2605) s2605 s2605_pos
    (by rw [s2605_C]; exact FearlessTwist.fricke2605) z hz
  have he : w s2605 z= -1/(217152800*z) := by
    unfold w
    rw [s2605_sq]
    ring
  rw [he] at hh
  exact hh

theorem E2605_phi_fricke (m z:ℂ) (hz:0<z.im) :
    phi 2605 (by decide) m (-1/(217152800*z))=phi 2605 (by decide) m z := by
  unfold phi arg
  rw [E2605_primitive_fricke z hz]

#print axioms E2605_primitive_fricke
#print axioms E2605_phi_fricke
#print axioms GPT6CMHeegnerScale.full_actual_E2605_conductor_heegner_arithmetic_bridge
end FearlessGeometry
