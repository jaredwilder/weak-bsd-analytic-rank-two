import UniversalHeatMoment
import FearlessUniversalCuspBuild
import Mathlib
/-!
Full ALL-ranks exact equivalence for arbitrary nonsingular elliptic E/Q,
conditional ONLY on the standard corrected modularity eigenform input:

   weakBSD(E)  ↔  (∀j<MWrank, M_j(E)=0) ∧ M_rank(E) ≠ 0

The Mellin heat here uses the actual E.LFunction coefficients and no
independent primitive L-series, no oracle of signs, no special family, no
numerical grid and no assumption on the unknown BSD equality itself.
The modularity input is explicit because it is not formalized in Mathlib.
This theorem does not prove MomentOrder universally.
-/
namespace GPT6UniversalHeatMoment
open Complex Filter Set MeasureTheory CongruenceSubgroup UpperHalfPlane
open scoped Topology CongruenceSubgroup ModularForm
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- Independent instance-wise equivalence, connecting the original
number-field predicate and the exact moment tower of the TRUE elliptic
coefficients. The only premise is the matching normalized cusp form. -/
theorem weakBSD_iff_actual_heat_moment_order
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) (hN : 0 < N)
    (f : CuspForm (Gamma0 N) 2)
    (hEigen : FearlessCorrectedModularity.CorrectEigenform E N f) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine ↔ MomentOrder E := by
  letI : NeZero N := ⟨hN.ne'⟩
  let P : WeakFEPair ℂ := FearlessUniversalCuspHeat.P N f
  let G : ℂ → ℂ := Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  let L : ℂ → ℂ := G * P.Λ
  have hCoeff := FearlessUniversalCuspHeat.corrected_full_match E N f hEigen
  obtain ⟨h0,hg⟩ := FearlessUniversalCuspHeat.pair_zero N f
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
  have hDiffP : Differentiable ℂ P.Λ :=
    fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  have hDiffG : Differentiable ℂ G := Gnorm_differentiable _
  have hG1 : G 1 ≠ 0 := Gnorm_one_ne_zero _
  have hL : HasseWeil.HasAnalyticContinuation E.toAffine L := by
    refine ⟨fun s => (hDiffG.mul hDiffP).analyticAt s,?_⟩
    intro s hs
    simpa [L,Pi.mul_apply,mul_comm] using hMatch s hs
  have hOrder : meromorphicOrderAt L 1 =
      (analyticOrderAt P.Λ 1).map (Nat.cast : ℕ → ℤ) := by
    rw [(hL.1 1).meromorphicOrderAt_eq]
    change (analyticOrderAt (G * P.Λ) 1).map (Nat.cast : ℕ → ℤ) = _
    rw [analyticOrderAt_mul (hDiffG.analyticAt 1) (hDiffP.analyticAt 1),
      (hDiffG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1, zero_add]
  let r : ℕ := Module.finrank ℤ E.toAffine.Point
  have hWeak : WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine ↔
      analyticOrderAt P.Λ 1 = r := by
    constructor
    · rintro ⟨L',hL',hr⟩
      have hc : meromorphicOrderAt L 1 = (r : WithTop ℤ) := by
        rwa [meromorphicOrderAt_congr (hL.hasMeromorphicContinuation.unique hL' 1)]
      rw [hOrder] at hc
      change (analyticOrderAt P.Λ 1).map (Nat.cast : ℕ → ℤ) = ((r:ℤ):WithTop ℤ) at hc
      have hcan : ENat.map (Nat.cast : ℕ → ℤ) ((r:ℕ):ℕ∞) = ((r:ℤ):WithTop ℤ) :=
        ENat.map_natCast _ _
      rw [← hcan, ENat.map_natCast_inj] at hc
      exact hc
    · intro hr
      refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
      rw [hOrder,hr]
      rfl
  have hMom : (analyticOrderAt P.Λ 1 = r) ↔ MomentOrder E := by
    have hh := analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hDiffP.analyticAt 1) (n:=r)
    rw [hh]
    change ((∀ j < r, iteratedDeriv j P.Λ 1 = 0) ∧ iteratedDeriv r P.Λ 1 ≠ 0) ↔
      ((∀ j < r, Moment E j = 0) ∧ Moment E r ≠ 0)
    constructor
    · rintro ⟨hvan,hne⟩
      constructor
      · intro j hj
        rw [← hInt,← FearlessClaudeJet.pair_central_jet P h0 hg]
        exact hvan j hj
      · rw [← hInt,← FearlessClaudeJet.pair_central_jet P h0 hg]
        exact hne
    · rintro ⟨hvan,hne⟩
      constructor
      · intro j hj
        rw [FearlessClaudeJet.pair_central_jet P h0 hg, hInt]
        exact hvan j hj
      · rw [FearlessClaudeJet.pair_central_jet P h0 hg, hInt]
        exact hne
  exact hWeak.trans hMom

/-- Exactly the universal statement: under classical modularity, the
UNRESTRICTED weak BSD theorem is logically equivalent to the real heat
moment tower being correct at the actual Mordell-Weil rank for *every*
rational elliptic curve. -/
theorem universal_weakBSD_iff_universal_heat_moments
    (hMod : FearlessCorrectedModularity.CorrectModularity) :
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine) ↔
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], MomentOrder E) := by
  constructor
  · intro hAll E hE
    obtain ⟨N,f,hN,hEigen⟩ := hMod E
    exact (weakBSD_iff_actual_heat_moment_order E N hN f hEigen).mp (hAll E)
  · intro hMom
    exact universal_weakBSD_of_modularity_and_moments hMod hMom

#print axioms weakBSD_iff_actual_heat_moment_order
#print axioms universal_weakBSD_iff_universal_heat_moments
end GPT6UniversalHeatMoment
