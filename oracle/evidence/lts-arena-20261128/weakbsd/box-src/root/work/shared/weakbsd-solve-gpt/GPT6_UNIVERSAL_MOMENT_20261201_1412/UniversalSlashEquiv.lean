import UniversalHeatEquiv
import SelmerHeatCertificate
import FearlessCuspAuto
import Mathlib
/-!
FUSED CLAUDE/GPT ALL-RANK CLOSE: no CorrectEigenform premise and NO CuspLaw
premise. The **single** modularity premise is that the actual elliptic
Fourier series obeys the Gamma0(N) weight-two slash-transformation law.
Claude's kernel-checked cusp-auto theorem supplies the cusp condition;
Claude's pair_actual supplies the true elliptic L-series and FE;
GPT's exact heat moment equivalence supplies the central rank criterion.

This is strictly stronger than a reduction assuming the complete modularity
package. The still-missing universal transformation law and BSD moment-rank
comparison remain explicit. Does NOT solve unrestricted BSD.
-/
namespace GPT6UniversalHeatMoment
open Complex Filter Set MeasureTheory CongruenceSubgroup UpperHalfPlane
open scoped Topology CongruenceSubgroup ModularForm
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- One curve: the only analytic input is *slash invariance* of the actual
E.LFunction Fourier series. Automatic cusp closure eliminates a separate
cuspidality premise. -/
theorem weakBSD_iff_actual_heat_moment_of_slash
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) (hN : 0 < N)
    (ht : FearlessUniversalCuspBuild.Transformation E N) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine ↔ MomentOrder E := by
  letI : NeZero N := ⟨hN.ne'⟩
  have hc : FearlessUniversalCuspBuild.CuspLaw E N :=
    FearlessCuspAuto.cusp_law_of_transformation E N ht
  obtain ⟨P,h0,hg,hf,hm⟩ := FearlessUniversalCuspBuild.pair_actual E N ht hc
  let G : ℂ → ℂ := Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  let L : ℂ → ℂ := G * P.Λ
  have hInt (j:ℕ) :
      (∫ t in Ioi (0:ℝ), Real.log t^j • P.f t) = Moment E j := by
    unfold Moment h
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hf t ht])
  have hMatch : ∀ s:ℂ, 3/2 < s.re → P.Λ s * G s = E.toAffine.LSeries s := by
    intro s hs
    exact hm s hs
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

/-- The only modularity hypothesis is the transformation law; cuspidality
is automatic for the actual series, by Claude's independent proof. -/
def UniversalSlashLaw : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (N : ℕ), 0 < N ∧ FearlessUniversalCuspBuild.Transformation E N

/-- DIRECT original LeftToSolve target equivalence after eliminating the
separate cusp and eigenform assumptions. Still conditional on modularity. -/
theorem literal_weakBSD_target_iff_heat_moments_of_slash
    (hSlash : UniversalSlashLaw) :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔
      (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], MomentOrder E) := by
  constructor
  · intro hAll E hE
    obtain ⟨N,hN,ht⟩ := hSlash E
    exact (weakBSD_iff_actual_heat_moment_of_slash E N hN ht).mp (hAll E)
  · intro hAll E hE
    obtain ⟨N,hN,ht⟩ := hSlash E
    exact (weakBSD_iff_actual_heat_moment_of_slash E N hN ht).mpr (hAll E)

/-- Full explicit computational 2-descent + real L-function moment
certificate. One Gamma0 slash law remains as the modularity premise. -/
theorem literal_weakBSD_target_iff_descent_receipts_of_slash
    (hSlash : UniversalSlashLaw) :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔
      (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], DescentHeatCertificate E) := by
  rw [literal_weakBSD_target_iff_heat_moments_of_slash hSlash]
  constructor
  · intro hAll E hE
    exact descent_heat_certificate_of_momentOrder E (hAll E)
  · intro hAll E hE
    exact momentOrder_of_descent_heat_certificate E (hAll E)

#print axioms weakBSD_iff_actual_heat_moment_of_slash
#print axioms literal_weakBSD_target_iff_heat_moments_of_slash
#print axioms literal_weakBSD_target_iff_descent_receipts_of_slash
end GPT6UniversalHeatMoment
