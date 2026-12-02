import NoLargeScaleE2605
import FrickeRigidity
import FearlessExplicit2605
/-!
EXACT NEW STRONG UNIVERSAL-SCALE RIGIDITY FOR THE GENUINE E2605
self-dual Hasse-Weil heat.

Actual CM/Hecke/Poisson FE is already kernel proved for canonical
C=2π/sqrt(2*(4*2605)^2), multiplier -1.
Claude separately kernel proved GENERAL all-E Fricke scale/sign
uniqueness by actual first Fourier coefficient a1=1 and exponential
asymptotics (no BSD).

Integrating the two gives a fully unconditional UNIQUE actual
Fricke scale and sign for E2605:
  for ANY real c>0 and ANY ε∈ℂ,
    FrickeLaw(E2605,c,ε) iff c=C AND ε=-1.
This proves *every* wrong scale is impossible (not only c>=7/4).
No unformalized modularity/GZK/analytic rank-one assumptions.
-/
namespace GPT6FrickeRigidity
open FearlessUniversalFricke FearlessSquarefreeAnalytic Complex
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem E2605_canonical_actual_FrLaw :
    FrickeLaw (W 2605) FearlessExplicit2605.C (-1:ℂ) := by
  intro t ht
  change FearlessUniversalMellin.heat (W 2605)
      FearlessExplicit2605.C (1/t) =
    (-1:ℂ)*(t:ℂ)^2 *
      FearlessUniversalMellin.heat (W 2605) FearlessExplicit2605.C t
  rw [FearlessExplicit2605.heat_eq (1/t),
    FearlessExplicit2605.heat_eq t,
    FearlessExplicit2605.real_FE t ht]
  push_cast
  ring

theorem E2605_FrLaw_unique_exact_scale_and_sign
    (c:ℝ) (ε:ℂ)
    (hc:0<c)
    (hFricke:FrickeLaw (W 2605) c ε) :
    c=FearlessExplicit2605.C ∧ ε=(-1:ℂ) := by
  have hCpos : 0<FearlessExplicit2605.C :=
    FearlessExplicit2605.Cpos
  have hscale : c=FearlessExplicit2605.C :=
    FearlessFrickeRigidity.scale_unique (W 2605)
      c FearlessExplicit2605.C hc hCpos ε (-1)
      hFricke E2605_canonical_actual_FrLaw
  subst c
  have hsign : ε=(-1:ℂ) :=
    FearlessFrickeRigidity.sign_unique (W 2605)
      FearlessExplicit2605.C hCpos ε (-1)
      hFricke E2605_canonical_actual_FrLaw
  exact ⟨rfl,hsign⟩

theorem E2605_fricke_iff_canonical_exact
    (c:ℝ) (ε:ℂ) (hc:0<c) :
    FrickeLaw (W 2605) c ε ↔
      c=FearlessExplicit2605.C ∧ ε=(-1:ℂ) := by
  constructor
  · exact E2605_FrLaw_unique_exact_scale_and_sign c ε hc
  · rintro ⟨rfl,rfl⟩
    exact E2605_canonical_actual_FrLaw

theorem E2605_no_wrong_fricke_scale
    (c:ℝ) (ε:ℂ) (hc:0<c) (hneq:c≠FearlessExplicit2605.C) :
    ¬FrickeLaw (W 2605) c ε := by
  intro hf
  exact hneq (E2605_FrLaw_unique_exact_scale_and_sign c ε hc hf).1

#print axioms E2605_canonical_actual_FrLaw
#print axioms E2605_FrLaw_unique_exact_scale_and_sign
#print axioms E2605_fricke_iff_canonical_exact
#print axioms E2605_no_wrong_fricke_scale
end GPT6FrickeRigidity
