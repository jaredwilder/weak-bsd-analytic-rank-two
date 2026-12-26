module
public import Mathlib
public import OAI.NumberTheory.BSD.WeakBSD
public import OAI.NumberTheory.ShaFiniteness.Comparator
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
public import OAI.NumberTheory.EllipticRank.Main
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Radial
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Frob
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Complete
public import OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.GoodProof
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Pair
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Bridge
public import OAI.NumberTheory.Transcendence.Modularity.EC.TateEquation
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.WeightedProof
public import OAI.NumberTheory.Transcendence.Proofs.ZetaAndCurvePeriods
public import OAI.NumberTheory.RankCircuits.LT.Coda
public import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Detection
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Galois
public import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates
public import OAI.NumberTheory.Transcendence.Proofs.ComparisonAndMotives
public import OAI.NumberTheory.ShaFiniteness.Green.Galois
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Calibration
public import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import all OAI.NumberTheory.BSD.WeakBSD

noncomputable section

namespace WeierstrassCurve

section Real
variable (W : WeierstrassCurve ℝ)
def realPeriodIntegrand (x : ℝ) : ℝ := (√(W.Ψ₂Sq.eval x))⁻¹
def realPeriod : ℝ := 2 * ∫ x, W.realPeriodIntegrand x
end Real

end WeierstrassCurve

namespace FullBSDQ.LC

/-- LC7: the three coefficient relations between the curve over ℂ and the standard curve `Short τ`. -/
theorem torus_coeffs (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso
      (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) :
    (C.map (algebraMap ℚ ℂ)).b₂ + 12 * σ.c.r = 0 ∧
    (C.map (algebraMap ℚ ℂ)).b₄ + σ.c.r * (C.map (algebraMap ℚ ℂ)).b₂ + 6 * σ.c.r ^ 2 =
      ((σ.c.u : ℂˣ) : ℂ) ^ 4 * (-(OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).g₂ / 2) ∧
    (C.map (algebraMap ℚ ℂ)).b₆ + 2 * σ.c.r * (C.map (algebraMap ℚ ℂ)).b₄ +
        σ.c.r ^ 2 * (C.map (algebraMap ℚ ℂ)).b₂ + 4 * σ.c.r ^ 3 =
      ((σ.c.u : ℂˣ) : ℂ) ^ 6 * (-(OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).g₃) := by
  have e := σ.equation
  have s2 : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).toWeierstrassCurve.b₂ = 0 := by
    simp [OAI.NumberTheory.Transcendence.Modularity.EC.Short, OAI.NumberTheory.Transcendence.Modularity.EC.shortW,
      WeierstrassCurve.b₂]
  have s4 : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).toWeierstrassCurve.b₄ =
      -(OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).g₂ / 2 := by
    simp [OAI.NumberTheory.Transcendence.Modularity.EC.Short, OAI.NumberTheory.Transcendence.Modularity.EC.shortW,
      WeierstrassCurve.b₄] <;> ring
  have s6 : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).toWeierstrassCurve.b₆ =
      -(OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).g₃ := by
    simp [OAI.NumberTheory.Transcendence.Modularity.EC.Short, OAI.NumberTheory.Transcendence.Modularity.EC.shortW,
      WeierstrassCurve.b₆] <;> ring
  have key : ∀ (n : ℕ) (A B : ℂ), ((σ.c.u⁻¹ : ℂˣ) : ℂ) ^ n * A = B → A = ((σ.c.u : ℂˣ) : ℂ) ^ n * B :=
    fun n A B h => by rw [← h, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have h2 := congrArg WeierstrassCurve.b₂ e
  rw [WeierstrassCurve.variableChange_b₂, s2] at h2
  have h2' := key _ _ _ h2
  have h4 := congrArg WeierstrassCurve.b₄ e
  rw [WeierstrassCurve.variableChange_b₄, s4] at h4
  have h4' := key _ _ _ h4
  have h6 := congrArg WeierstrassCurve.b₆ e
  rw [WeierstrassCurve.variableChange_b₆, s6] at h6
  have h6' := key _ _ _ h6
  dsimp only at h2' h4' h6'
  refine ⟨?_, h4', h6'⟩
  rw [h2', mul_zero]

/-- LC7: the curve's own lattice (the standard lattice scaled by u⁻¹) has RATIONAL invariants, and the shift r is
rational: u⁴ g₂ = -2 b₄ + b₂²/12, u⁶ g₃ = -b₆ + b₂ b₄/6 - b₂³/216, r = -b₂/12, all read off the curve over ℚ. -/
theorem torus_rational (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso
      (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) :
    σ.c.r = ((-C.b₂ / 12 : ℚ) : ℂ) ∧
    ((σ.c.u : ℂˣ) : ℂ) ^ 4 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).g₂ =
      ((-2 * C.b₄ + C.b₂ ^ 2 / 12 : ℚ) : ℂ) ∧
    ((σ.c.u : ℂˣ) : ℂ) ^ 6 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).g₃ =
      ((-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216 : ℚ) : ℂ) := by
  obtain ⟨h2, h4, h6⟩ := torus_coeffs C τ hCE σ
  simp only [WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, eq_ratCast] at h2 h4 h6
  have hr : σ.c.r = -(C.b₂ : ℂ) / 12 := by linear_combination h2 / 12
  rw [hr] at h4 h6
  refine ⟨by rw [hr]; push_cast; ring, ?_, ?_⟩
  · push_cast
    linear_combination 2 * h4
  · push_cast
    linear_combination h6

/-- LC7: the period equation's turning points are exactly the half-lattice points: X'(s) = 0 iff 2 u s is in the
standard lattice. -/
theorem torus_turning (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso
      (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (s : ℂ) :
    ((σ.c.u : ℂˣ) : ℂ) ^ 3 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * s) = 0 ↔
      2 * (((σ.c.u : ℂˣ) : ℂ) * s) ∈ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice := by
  rw [mul_eq_zero, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Y_zero]
  exact or_iff_right (pow_ne_zero 3 (Units.ne_zero _))

end FullBSDQ.LC

#print axioms FullBSDQ.LC.torus_rational
#print axioms FullBSDQ.LC.torus_turning

