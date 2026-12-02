import BlockBridge
import HeatScale
import FearlessSemiprimeFE
import FearlessSquarefreeAnalytic
import FearlessClose2605Final
/-!
SOLVE campaign: remove the existential scale ambiguity from the E2605
heat functional equation. This is the EXACT self-dual scale used by
the pure-integer interval certificate:
  c0 := 2*pi / sqrt(2*(4*2605)^2) = 2*pi/sqrt(32*2605^2)
  heat(W,c0,1/t) = -t^2 * heat(W,c0,t).
No numerical hypothesis and no GZK input.
-/
namespace GPT6Close
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
open Complex FearlessSquarefreeAnalytic FearlessSemiprimeFE FearlessEvenFE

noncomputable def selfdualScale : ℝ :=
  2*Real.pi / Real.sqrt (scale 2605)

private theorem scale_pos : 0 < (scale 2605) := by
  unfold scale
  positivity

private theorem scale_sqrt_pos :
    0 < Real.sqrt (scale 2605) :=
  Real.sqrt_pos.mpr scale_pos

theorem selfdualScale_pos : 0 < selfdualScale := by
  unfold selfdualScale
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) scale_sqrt_pos

private theorem scale_prod :
    Real.sqrt (scale 2605) * Real.sqrt (scale 2605) =
      scale 2605 :=
  Real.mul_self_sqrt scale_pos.le

theorem E2605_explicit_heat_eq_block
    (t : ℝ) (ht : 0 < t) :
    FearlessUniversalMellin.heat (W 2605) selfdualScale t =
      ((4*2605:ℕ):ℂ) *
        blockF (famS 2605) (famW 2605) (4*2605)
          (Real.sqrt (scale 2605) * t) := by
  let a := Real.sqrt (scale 2605)
  have ha : 0 < a := scale_sqrt_pos
  have he : (selfdualScale/(2*Real.pi))*t = t/a := by
    unfold selfdualScale
    dsimp [a]
    field_simp
  rw [elliptic_heat_scale (W 2605) selfdualScale (2*Real.pi) t
      (by positivity : 2*Real.pi≠0), he]
  have h := FearlessSquarefreeAnalytic.heat_eq_block 2605
    (by norm_num) (by norm_num)
    FearlessClose2605Final.squarefree_2605 (by norm_num)
    (t/a) (div_pos ht ha)
  have hsc : scale 2605 * (t/a) = Real.sqrt (scale 2605)*t := by
    change scale 2605 * (t/a) = a*t
    rw [show scale 2605 = a*a from scale_prod.symm]
    field_simp
  rw [h, hsc]

theorem E2605_explicit_selfdual_heat_FE
    (t : ℝ) (ht : 0 < t) :
    FearlessUniversalMellin.heat (W 2605)
      selfdualScale (1/t) =
      -(t:ℂ)^2 *
        FearlessUniversalMellin.heat (W 2605) selfdualScale t := by
  let a := Real.sqrt (scale 2605)
  have ha : 0 < a := scale_sqrt_pos
  have hleft := E2605_explicit_heat_eq_block (1/t)
    (one_div_pos.mpr ht)
  have hright := E2605_explicit_heat_eq_block t ht
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 521) := ⟨by norm_num⟩
  have hFE := FearlessSemiprimeFE.kernel_FE 5 521
    (by decide) (by decide) (by decide) (by decide)
    (div_pos ht ha)
  have he1 : 1/(t/a) = a*(1/t) := by field_simp
  have he2 : (2*((4*(5*521:ℕ):ℕ):ℝ)^2)*(t/a)=a*t := by
    have hs : (2*((4*(5*521:ℕ):ℕ):ℝ)^2) = a*a := by
      change scale 2605 = a*a
      exact scale_prod.symm
    rw [hs]
    field_simp
  have he3 :
      ((2*((4*(5*521:ℕ):ℕ):ℝ)^2:ℝ):ℂ)*((t/a:ℝ):ℂ)^2 =
       (t:ℂ)^2 := by
    have hs : (2*((4*(5*521:ℕ):ℕ):ℝ)^2) = a*a := by
      change scale 2605 = a*a
      exact scale_prod.symm
    rw [hs]
    push_cast
    have hanz : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp [hanz]
  rw [he1,he2,he3] at hFE
  have hFE' :
      blockF (famS 2605) (famW 2605) (4*2605)
        (Real.sqrt (scale 2605) * (1/t)) =
      -(t:ℂ)^2 * blockF (famS 2605) (famW 2605) (4*2605)
        (Real.sqrt (scale 2605) * t) := by
    simpa only [a, blockF_same, famS_same, famW_same,
      show (5*521:ℕ)=2605 by norm_num] using hFE
  rw [hleft,hright,hFE']
  ring

#print axioms E2605_explicit_heat_eq_block
#print axioms E2605_explicit_selfdual_heat_FE
end GPT6Close
