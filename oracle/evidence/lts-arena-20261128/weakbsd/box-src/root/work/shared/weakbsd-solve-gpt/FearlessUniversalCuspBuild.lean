import FearlessUniversalFourier
/-! The exact arbitrary rational elliptic Fourier function can be bundled
as a cusp form once its transformation and cusp laws are established.
The coefficient identification is not an extra premise. -/
namespace FearlessUniversalCuspBuild
open Complex UpperHalfPlane CongruenceSubgroup Filter Set MeasureTheory
open scoped Topology Manifold ModularForm CongruenceSubgroup
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def Transformation (E : WeierstrassCurve ℚ) (N : ℕ) : Prop :=
  ∀ γ ∈ (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ),
    FearlessUniversalFourier.fourier E ∣[(2:ℤ)] γ = FearlessUniversalFourier.fourier E

def CuspLaw (E : WeierstrassCurve ℚ) (N : ℕ) : Prop :=
  ∀ c : OnePoint ℝ, IsCusp c ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) →
    c.IsZeroAt (FearlessUniversalFourier.fourier E) 2

noncomputable def bundle (E : WeierstrassCurve ℚ) (N : ℕ)
    (ht : Transformation E N) (hc : CuspLaw E N) : CuspForm (Gamma0 N) 2 where
  toFun := FearlessUniversalFourier.fourier E
  slash_action_eq' := ht
  holo' := FearlessUniversalFourier.holomorphic E
  zero_at_cusps' := fun {c} h => hc c h

theorem pair_actual (E : WeierstrassCurve ℚ) (N : ℕ) [NeZero N]
    (ht : Transformation E N) (hc : CuspLaw E N) :
    ∃ P : WeakFEPair ℂ, P.f₀=0 ∧ P.g₀=0 ∧
      (∀ t>0, P.f t=FearlessUniversalMellin.heat E (2*Real.pi) t) ∧
      (∀ s:ℂ,3/2<s.re → P.Λ s*Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ)) s=E.toAffine.LSeries s) := by
  let f := bundle E N ht hc
  have hm := FearlessUniversalFourier.coeff_match_of_cusp E N f (fun z=>rfl)
  let P := FearlessUniversalCuspHeat.P N f
  obtain ⟨h0,hg⟩ := FearlessUniversalCuspHeat.pair_zero N f
  have hf (t:ℝ) (ht:0<t) : P.f t=FearlessUniversalMellin.heat E (2*Real.pi) t :=
    (FearlessUniversalCuspHeat.heat_eq_cusp E N f hm t ht).symm
  refine ⟨P,h0,hg,hf,?_⟩
  intro s hs
  rw [WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg]
  have h : mellin P.f s = mellin (FearlessUniversalMellin.heat E (2*Real.pi)) s := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht=>by rw [hf t ht])
  rw [h]
  exact FearlessUniversalMellin.heat_match E (2*Real.pi) (by positivity) s hs

theorem rapid_of_transformations (E : WeierstrassCurve ℚ) (N : ℕ) [NeZero N]
    (ht : Transformation E N) (hc : CuspLaw E N) :
    FearlessJet.Rapid (FearlessUniversalMellin.heat E (2*Real.pi)) := by
  obtain ⟨P,h0,hg,hf,hm⟩ := pair_actual E N ht hc
  exact FearlessSquarefreeMoments.rapid_congr_positive _ _
    (FearlessClaudeJet.pair_rapid P h0 hg) hf

#print axioms bundle
#print axioms pair_actual
#print axioms rapid_of_transformations
end FearlessUniversalCuspBuild
