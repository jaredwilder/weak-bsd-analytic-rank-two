import E2605ActualEichlerLog
import Mathlib
/-!
Full-close geometric strike for E2605, no condition on Heegner
height and no unproved modular parametrization: prove the
EXACT translation in the upper half plane converting analytic
primitive into true level 32 CM shifted primitive.
-/
namespace GPT6HardTrace
open Complex GPT6HardGZK DirichletCharacter
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def qlog (E:WeierstrassCurve ℚ) (z:ℂ) : ℂ :=
  GPT6HardGZK.exactEichlerLog E (Function.Periodic.qParam 1 z)

/-- Completely literal Fourier q-rotation by an actual residue b mod2605. -/
theorem qParam_translate_by_residue (z:ℂ) (b:ZMod 2605) :
  Function.Periodic.qParam 1 (z + ((b.val:ℝ)/2605:ℂ)) =
  Function.Periodic.qParam 1 z * ZMod.stdAddChar b := by
  unfold Function.Periodic.qParam
  simp only [Complex.ofReal_one, div_one]
  rw [show 2*Real.pi*I*(z + ((b.val:ℝ)/2605:ℂ)) =
           2*Real.pi*I*z + 2*Real.pi*I*((b.val:ℝ)/2605:ℂ) by ring]
  rw [Complex.exp_add]
  congr 1
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- True E2605 elliptic qlog is a finite sum of 2605 translates
of E1 elliptic qlog, WITHOUT a synthetic q value or an unspecified
character. This is the analytic input to CM points. -/
theorem E2605_qlog_from_CM_level32 (z:ℂ) (hz:0<z.im) :
  qlog (FearlessSquarefreeAnalytic.W 2605) z =
  (∑ b:ZMod 2605, GPT6HardGZK.χ2605 b *
     qlog E32Q (z+((b.val:ℝ)/2605:ℂ))) /
    gaussSum GPT6HardGZK.χ2605 ZMod.stdAddChar := by
  have hnorm: ‖Function.Periodic.qParam 1 z‖<1 := by
    exact Function.Periodic.norm_qParam_lt_one (by norm_num) hz
  have hh := GPT6HardGZK.actual_E2605_Eichler_log_from_E32
     (Function.Periodic.qParam 1 z) hnorm
  unfold qlog
  convert hh using 1
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [qParam_translate_by_residue]

#print axioms qParam_translate_by_residue
#print axioms E2605_qlog_from_CM_level32
end GPT6HardTrace
