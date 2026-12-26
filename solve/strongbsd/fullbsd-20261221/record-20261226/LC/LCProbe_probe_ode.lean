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

/-- LC2a/LC4 (kernel-accepted inside the whole proof): the curve's 2-torsion cubic in the torus coordinate.
For an isomorphism σ from the standard curve `Short τ` to the curve over ℂ,
Ψ₂Sq_C(u² X + r) = u⁶ (4 X³ - g₂ X - g₃). -/
theorem psi_on_torus (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso
      (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (X : ℂ) :
    Polynomial.eval (((σ.c.u : ℂˣ) : ℂ) ^ 2 * X + σ.c.r) (C.map (algebraMap ℚ ℂ)).Ψ₂Sq =
      ((σ.c.u : ℂˣ) : ℂ) ^ 6 * (4 * X ^ 3 -
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).g₂ * X -
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).g₃) := by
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
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  dsimp only at h2' h4' h6'
  linear_combination (((σ.c.u : ℂˣ) : ℂ) ^ 4 * X ^ 2) * h2' + (2 * ((σ.c.u : ℂˣ) : ℂ) ^ 2 * X) * h4' + h6'

/-- LC6: the torus coordinate solves the curve's period equation. With X(t) = u² ℘(u t) + r,
X'(s) = u³ ℘'(u s) and X'(s)² = Ψ₂Sq_C(X(s)), for u s off the lattice. -/
theorem torus_ode (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso
      (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (s : ℂ)
    (hs : ((σ.c.u : ℂˣ) : ℂ) * s ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice) :
    HasDerivAt (fun t : ℂ => ((σ.c.u : ℂˣ) : ℂ) ^ 2 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * t) + σ.c.r)
      (((σ.c.u : ℂˣ) : ℂ) ^ 3 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * s)) s ∧
    (((σ.c.u : ℂˣ) : ℂ) ^ 3 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * s)) ^ 2 =
      Polynomial.eval (((σ.c.u : ℂˣ) : ℂ) ^ 2 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * s) + σ.c.r)
        (C.map (algebraMap ℚ ℂ)).Ψ₂Sq := by
  constructor
  · have h1 := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.deriv_X hs
    have h2 : HasDerivAt (fun t : ℂ => ((σ.c.u : ℂˣ) : ℂ) * t) ((σ.c.u : ℂˣ) : ℂ) s := by
      simpa using (hasDerivAt_id s).const_mul ((σ.c.u : ℂˣ) : ℂ)
    have h3 := HasDerivAt.comp s h1 h2
    have h4 := (h3.const_mul (((σ.c.u : ℂˣ) : ℂ) ^ 2)).add_const (σ.c.r)
    have h5 : HasDerivAt (fun t : ℂ => ((σ.c.u : ℂˣ) : ℂ) ^ 2 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * t) + σ.c.r)
        (((σ.c.u : ℂˣ) : ℂ) ^ 2 *
          ((OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * s) *
            ((σ.c.u : ℂˣ) : ℂ))) s := h4
    exact h5.congr_deriv (by ring)
  · have hsq := PeriodPair.derivWeierstrassP_sq
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) (((σ.c.u : ℂˣ) : ℂ) * s) hs
    rw [psi_on_torus C τ hCE σ, mul_pow, hsq]
    ring

end FullBSDQ.LC

#print axioms FullBSDQ.LC.torus_ode

