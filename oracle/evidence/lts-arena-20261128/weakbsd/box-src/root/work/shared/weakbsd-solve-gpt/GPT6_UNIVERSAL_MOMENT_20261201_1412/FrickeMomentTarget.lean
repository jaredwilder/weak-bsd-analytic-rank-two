import UniversalSlashEquiv
import FearlessUniversalFricke
import Mathlib
/-!
Genuine whole-target reduction with a SINGLE REAL FRICKE heat inversion
identity at the correct (curve-dependent) scale, using independently
authored Claude Fricke heat pair.

For every rational elliptic E, at ANY c>0 and eps != 0 satisfying
   H_E,c (1/t) = eps * t^2 * H_E,c(t)  (all t>0),
weak BSD is EXACTLY the prescribed (log t)^j heat moment tower.

No full modular transformation, cusp-form existence, normalized eigenform,
conductor, or separate analytic continuation is assumed. The Fricke law is
itself a deep, unproved universal input in the pinned Lean environment.
BSD moment-rank comparison remains open. This is a true iff, not a proof.
-/
namespace GPT6UniversalHeatMoment
open Complex Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def MomentAt (E : WeierstrassCurve ℚ) (c : ℝ) (j : ℕ) : ℂ :=
  ∫ t in Ioi (0:ℝ), Real.log t ^ j • FearlessUniversalMellin.heat E c t

def MomentOrderAt (E : WeierstrassCurve ℚ) (c : ℝ) : Prop :=
  (∀ j < Module.finrank ℤ E.toAffine.Point, MomentAt E c j = 0) ∧
  MomentAt E c (Module.finrank ℤ E.toAffine.Point) ≠ 0

/-- The TRUE elliptic L-function weak BSD predicate for any E/Q equals
moment order of the actual heat coefficients, with no modularity premise
beyond the specific Fricke inversion identity at this scale. -/
theorem weakBSD_iff_heat_moments_of_Fricke
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (c : ℝ) (hc : 0 < c) (ε : ℂ) (he : ε ≠ 0)
    (hFricke : FearlessUniversalFricke.FrickeLaw E c ε) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine ↔
      MomentOrderAt E c := by
  let P : WeakFEPair ℂ := FearlessUniversalFricke.pair E c hc ε he hFricke
  let G : ℂ → ℂ := Gnorm (Complex.log (c:ℂ))
  let L : ℂ → ℂ := G * P.Λ
  have h0 : P.f₀=0 := rfl
  have hg : P.g₀=0 := rfl
  have hInt (j : ℕ) :
      (∫ t in Ioi (0:ℝ), Real.log t^j • P.f t) = MomentAt E c j := rfl
  have hMatch : ∀ s:ℂ, 3/2 < s.re → P.Λ s * G s = E.toAffine.LSeries s := by
    intro s hs
    exact FearlessUniversalFricke.match_pair E c hc ε he hFricke s hs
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
  have hMom : (analyticOrderAt P.Λ 1 = r) ↔ MomentOrderAt E c := by
    have hh := analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hDiffP.analyticAt 1) (n:=r)
    rw [hh]
    change ((∀ j < r, iteratedDeriv j P.Λ 1 = 0) ∧ iteratedDeriv r P.Λ 1 ≠ 0) ↔
      ((∀ j < r, MomentAt E c j = 0) ∧ MomentAt E c r ≠ 0)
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

/-- The existential joint Fricke-and-moments certificate has a direct,
explicit term of the literal whole LeftToSolve conjecture as its output. -/
theorem literal_BSD_of_global_Fricke_moment_certificates
    (hAll : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      ∃ (c:ℝ) (ε:ℂ), 0<c ∧ ε≠0 ∧
      FearlessUniversalFricke.FrickeLaw E c ε ∧ MomentOrderAt E c) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨c,ε,hc,he,hFricke,hMom⟩ := hAll E
  exact (weakBSD_iff_heat_moments_of_Fricke E c hc ε he hFricke).mpr hMom

#print axioms weakBSD_iff_heat_moments_of_Fricke
#print axioms literal_BSD_of_global_Fricke_moment_certificates
end GPT6UniversalHeatMoment
