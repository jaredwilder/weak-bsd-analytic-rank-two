import FearlessUniversalCuspHeat
import FearlessCorrectedModularity
import FearlessClaudeJet
import Mathlib
/-!
Direct arbitrary-curve heat-moment reduction for the EXACT unrestricted weak
BSD target, using the existing Claude/GPT normalized actual Euler-series
machinery. This is a genuine theorem of the full target shape with the two
unresolved universal premises EXPLICIT, not a purported proof of the open
conjecture. It reduces all-rank L-function order to the true heat integral
moments of the actual elliptic coefficients for EVERY curve E/Q.
-/
namespace GPT6UniversalHeatMoment
open Complex Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def h (E : WeierstrassCurve ℚ) : ℝ → ℂ :=
  FearlessUniversalMellin.heat E (2*Real.pi)

noncomputable def Moment (E : WeierstrassCurve ℚ) (j : ℕ) : ℂ :=
  ∫ t in Ioi (0:ℝ), Real.log t ^ j • h E t

/-- The nonvanishing-of-exact-rank-moment condition for the ACTUAL elliptic
Fourier coefficients. No false polynomial surrogate and no informal rank. -/
def MomentOrder (E : WeierstrassCurve ℚ) : Prop :=
  (∀ j < Module.finrank ℤ E.toAffine.Point, Moment E j = 0) ∧
  Moment E (Module.finrank ℤ E.toAffine.Point) ≠ 0

/-- If every E/Q admits its correct normalized weight-two cusp form, and
if every actual heat kernel has the exact prescribed moment vanishing tower,
then the literal universal weak BSD theorem holds. This closes all
remaining analytic normalization and heat-to-L-series plumbing uniformly.
It does NOT prove either missing premise. -/
theorem universal_weakBSD_of_modularity_and_moments
    (hMod : FearlessCorrectedModularity.CorrectModularity)
    (hMom : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], MomentOrder E) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine := by
  intro E hE
  obtain ⟨N,f,hN,hEigen⟩ := hMod E
  letI : NeZero N := ⟨hN.ne'⟩
  let P : WeakFEPair ℂ := FearlessUniversalCuspHeat.P N f
  let G : ℂ → ℂ := Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  have hCoeff := FearlessUniversalCuspHeat.corrected_full_match E N f hEigen
  have hZeros : P.f₀=0 ∧ P.g₀=0 :=
    FearlessUniversalCuspHeat.pair_zero N f
  obtain ⟨h0,hg⟩ := hZeros
  have hf (t:ℝ) (ht:0<t) : P.f t=h E t := by
    change (FearlessUniversalCuspHeat.P N f).f t = FearlessUniversalMellin.heat E (2*Real.pi) t
    exact (FearlessUniversalCuspHeat.heat_eq_cusp E N f hCoeff t ht).symm
  have hInt (j:ℕ) :
      (∫ t in Ioi (0:ℝ), Real.log t^j • P.f t) = Moment E j := by
    unfold Moment
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hf t ht])
  have hMatch : ∀ s:ℂ, 3/2 < s.re → P.Λ s * G s = E.toAffine.LSeries s := by
    intro s hs
    rw [WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg]
    have heq : mellin P.f s = mellin (h E) s := by
      unfold mellin
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hf t ht])
    rw [heq]
    exact FearlessUniversalMellin.heat_match E (2*Real.pi) (by positivity) s hs
  have hDiff : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  obtain ⟨hV,hNZ⟩ := hMom E
  have hVan : ∀ j < Module.finrank ℤ E.toAffine.Point,
       (∫ t in Ioi (0:ℝ), Real.log t^j • P.f t)=0 := by
    intro j hj
    rw [hInt]
    exact hV j hj
  have hNonzero :
    (∫ t in Ioi (0:ℝ), Real.log t ^ (Module.finrank ℤ E.toAffine.Point) • P.f t) ≠ 0 := by
    rw [hInt]
    exact hNZ
  exact FearlessClaudeJet.close_all_rank E P G h0 hg hDiff hG1 hMatch hVan hNonzero

#print axioms universal_weakBSD_of_modularity_and_moments
end GPT6UniversalHeatMoment
