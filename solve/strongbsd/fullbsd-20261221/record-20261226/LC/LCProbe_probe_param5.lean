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

/-- LC11: the curve's OWN period pair exists: the standard pair scaled by u⁻¹, and its invariants g₂, g₃ are the
rational numbers -2 b₄ + b₂²/12 and -b₆ + b₂ b₄/6 - b₂³/216 of the curve over ℚ. -/
theorem curve_pair (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) :
    ∃ M : PeriodPair, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹ ∧
      M.g₂ = ((-2 * C.b₄ + C.b₂ ^ 2 / 12 : ℚ) : ℂ) ∧
      M.g₃ = ((-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216 : ℚ) : ℂ) := by
  obtain ⟨-, hg2, hg3⟩ := torus_rational C τ hCE σ
  have hu : (((σ.c.u : ℂˣ) : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Units.ne_zero _)
  have hs := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.scalePair_scale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) (((σ.c.u : ℂˣ) : ℂ))⁻¹ hu
  refine ⟨_, hs, ?_, ?_⟩
  · rw [hs.g₂, inv_pow, div_inv_eq_mul, mul_comm]
    exact hg2
  · rw [hs.g₃, inv_pow, div_inv_eq_mul, mul_comm]
    exact hg3

/-- LC8: two real numbers that both land in the rational span of the standard lattice after multiplication by the
same nonzero complex number are rationally proportional (the lattice's rational span meets a real line in at most a
rational line, because τ is not real). -/
theorem ratio_of_lattice (τ : UpperHalfPlane) (w : ℂ) (hw : w ≠ 0) (x y : ℝ) (hy : y ≠ 0)
    (hx : ∃ m n : ℚ, w * (x : ℂ) = (m : ℂ) * (τ : ℂ) + (n : ℂ))
    (hy' : ∃ m n : ℚ, w * (y : ℂ) = (m : ℂ) * (τ : ℂ) + (n : ℂ)) :
    ∃ q : ℚ, x = (q : ℝ) * y := by
  obtain ⟨m₁, n₁, h₁⟩ := hx
  obtain ⟨m₂, n₂, h₂⟩ := hy'
  have E : (x : ℂ) * ((m₂ : ℂ) * (τ : ℂ) + (n₂ : ℂ)) = (y : ℂ) * ((m₁ : ℂ) * (τ : ℂ) + (n₁ : ℂ)) := by
    rw [← h₁, ← h₂]; ring
  have ht : τ.im ≠ 0 := τ.im_pos.ne'
  have him : x * ((m₂ : ℝ) * τ.im) = y * ((m₁ : ℝ) * τ.im) := by
    have := congrArg Complex.im E
    simpa [Complex.mul_im, Complex.add_im] using this
  have hre : x * ((m₂ : ℝ) * τ.re + (n₂ : ℝ)) = y * ((m₁ : ℝ) * τ.re + (n₁ : ℝ)) := by
    have := congrArg Complex.re E
    simpa [Complex.mul_re, Complex.add_re] using this
  have hm0 : (x * (m₂ : ℝ) - y * (m₁ : ℝ)) * τ.im = 0 := by linear_combination him
  have hm : x * (m₂ : ℝ) - y * (m₁ : ℝ) = 0 := (mul_eq_zero.mp hm0).resolve_right ht
  have hn : x * (n₂ : ℝ) - y * (n₁ : ℝ) = 0 := by linear_combination hre - τ.re * hm
  by_cases hm2 : m₂ = 0
  · by_cases hn2 : n₂ = 0
    · exfalso
      rw [hm2, hn2] at h₂
      have h0 : w * (y : ℂ) = 0 := by simpa using h₂
      rcases mul_eq_zero.mp h0 with h | h
      · exact hw h
      · exact hy (by exact_mod_cast h)
    · have hn2' : (n₂ : ℝ) ≠ 0 := by exact_mod_cast hn2
      refine ⟨n₁ / n₂, ?_⟩
      rw [Rat.cast_div, div_mul_eq_mul_div, eq_div_iff hn2']
      linarith
  · have hm2' : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm2
    refine ⟨m₁ / m₂, ?_⟩
    rw [Rat.cast_div, div_mul_eq_mul_div, eq_div_iff hm2']
    linarith

/-- LC10: the complex conjugates of a period pair are again linearly independent over ℝ. -/
theorem conj_indep (L : PeriodPair) :
    LinearIndependent ℝ ![(starRingEnd ℂ) L.ω₁, (starRingEnd ℂ) L.ω₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h' := congrArg (starRingEnd ℂ) h
  simp only [map_add, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj, map_zero] at h'
  exact LinearIndependent.pair_iff.mp L.indep s t (by simpa [Complex.real_smul] using h')

/-- LC10: the conjugate period pair exists, and its lattice is the complex conjugate of the lattice. This is the
object the curve's real structure lives on: a lattice with real invariants equals its own conjugate. -/
theorem conj_pair_exists (L : PeriodPair) :
    ∃ Lc : PeriodPair, Lc.ω₁ = (starRingEnd ℂ) L.ω₁ ∧ Lc.ω₂ = (starRingEnd ℂ) L.ω₂ ∧
      ∀ z : ℂ, z ∈ Lc.lattice ↔ (starRingEnd ℂ) z ∈ L.lattice := by
  refine ⟨⟨_, _, conj_indep L⟩, rfl, rfl, fun z => ?_⟩
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp⟩
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have h' := congrArg (starRingEnd ℂ) h
    simpa using h'

/-- LC14: the lattice sums of the conjugate lattice are the conjugates of the lattice sums. -/
theorem G_conj (L Lc : PeriodPair) (h : ∀ z : ℂ, z ∈ Lc.lattice ↔ (starRingEnd ℂ) z ∈ L.lattice) (n : ℕ) :
    Lc.G n = (starRingEnd ℂ) (L.G n) := by
  unfold PeriodPair.G
  rw [Complex.conj_tsum]
  let e : Lc.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨(starRingEnd ℂ) (l : ℂ), (h l).mp l.2⟩
      invFun := fun l => ⟨(starRingEnd ℂ) (l : ℂ), (h _).mpr (by simpa using l.2)⟩
      left_inv := fun l => by ext; simp
      right_inv := fun l => by ext; simp }
  rw [← e.tsum_eq]
  refine tsum_congr (fun l => ?_)
  simp [e]

/-- LC14: a lattice whose invariants g₂, g₃ are real equals its own complex conjugate. -/
theorem lattice_conj_of_real (L : PeriodPair) (h2 : (starRingEnd ℂ) L.g₂ = L.g₂)
    (h3 : (starRingEnd ℂ) L.g₃ = L.g₃) (z : ℂ) :
    (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice := by
  obtain ⟨Lc, -, -, hmem⟩ := conj_pair_exists L
  have e2 : Lc.g₂ = L.g₂ := by
    have h2' : (starRingEnd ℂ) (L.G 4) = L.G 4 := by
      have h := h2
      unfold PeriodPair.g₂ at h
      rw [map_mul, map_ofNat] at h
      exact mul_left_cancel₀ (by norm_num) h
    unfold PeriodPair.g₂
    rw [G_conj L Lc hmem, h2']
  have e3 : Lc.g₃ = L.g₃ := by
    have h3' : (starRingEnd ℂ) (L.G 6) = L.G 6 := by
      have h := h3
      unfold PeriodPair.g₃ at h
      rw [map_mul, map_ofNat] at h
      exact mul_left_cancel₀ (by norm_num) h
    unfold PeriodPair.g₃
    rw [G_conj L Lc hmem, h3']
  have hl := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.lattice_ext e2 e3
  rw [← hmem z, hl]

/-- LC14: on a lattice that equals its own conjugate, the Weierstrass function commutes with conjugation. -/
theorem wp_conj (L : PeriodPair) (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice) (z : ℂ) :
    L.weierstrassP ((starRingEnd ℂ) z) = (starRingEnd ℂ) (L.weierstrassP z) := by
  unfold PeriodPair.weierstrassP
  rw [Complex.conj_tsum]
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨(starRingEnd ℂ) (l : ℂ), (hL l).mpr l.2⟩
      invFun := fun l => ⟨(starRingEnd ℂ) (l : ℂ), (hL l).mpr l.2⟩
      left_inv := fun l => by ext; simp
      right_inv := fun l => by ext; simp }
  rw [← e.tsum_eq]
  refine tsum_congr (fun l => ?_)
  simp [e]

/-- LC14: so the Weierstrass function of such a lattice is real on the real line. -/
theorem wp_real_on_reals (L : PeriodPair) (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice)
    (s : ℝ) : (L.weierstrassP (s : ℂ)).im = 0 := by
  have h := wp_conj L hL (s : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- LC15: the torus coordinate of the curve is real on the real line: for every real s,
X(s) = u² ℘(u s) + r has imaginary part 0. -/
theorem torus_real (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (s : ℝ) :
    (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).im = 0 := by
  obtain ⟨M, hMs, hg2, hg3⟩ := curve_pair C τ hCE σ
  obtain ⟨hr, -, -⟩ := torus_rational C τ hCE σ
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hconj := lattice_conj_of_real M (by rw [hg2]; exact map_ratCast (starRingEnd ℂ) _)
    (by rw [hg3]; exact map_ratCast (starRingEnd ℂ) _)
  have hX := hMs.X (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))
  rw [inv_mul_cancel_left₀ hu] at hX
  have e : ((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) = M.weierstrassP (s : ℂ) := by
    rw [hX]; field_simp
  rw [e, hr, Complex.add_im, wp_real_on_reals M hconj s, Complex.ratCast_im, add_zero]

/-- LC13: a complex-differentiable function that is real-valued on a real neighbourhood of s has a real derivative
there, and its real part is differentiable along the real line with that derivative. This carries the complex
period equation of the torus coordinate to a real one. -/
theorem real_branch (g : ℂ → ℂ) (g' : ℂ) (s : ℝ) (hg : HasDerivAt g g' (s : ℂ))
    (hreal : ∀ᶠ t : ℝ in nhds s, (g (t : ℂ)).im = 0) :
    HasDerivAt (fun t : ℝ => (g (t : ℂ)).re) g'.re s ∧ g'.im = 0 := by
  refine ⟨hg.real_of_complex, ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => g (t : ℂ)) g' s := hg.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) g'.im s := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1
    exact h
  have h3 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hreal
  exact h2.unique h3

/-- LC16: the 2-torsion cubic of the curve over ℂ, evaluated at a real point, is the cubic of the curve over ℝ. -/
theorem psi_real_complex (C : WeierstrassCurve ℚ) (φ : ℚ →+* ℝ) (x : ℝ) :
    Polynomial.eval (x : ℂ) (C.map (algebraMap ℚ ℂ)).Ψ₂Sq =
      ((Polynomial.eval x (C.map φ).Ψ₂Sq : ℝ) : ℂ) := by
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, eq_ratCast]
  push_cast
  ring

/-- LC16: the REAL period equation. For real s with u s off the lattice, Xr(t) = Re X(t) is differentiable at s
with derivative d = Re X'(s), and d² = Ψ₂Sq of the curve over ℝ at Xr(s). -/
theorem torus_real_ode (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (φ : ℚ →+* ℝ) (s : ℝ)
    (hs : ((σ.c.u : ℂˣ) : ℂ) * (s : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice) :
    HasDerivAt (fun t : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) + σ.c.r).re) (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re s ∧
      (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re ^ 2 = Polynomial.eval ((((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (C.map φ).Ψ₂Sq := by
  obtain ⟨hd, hsq⟩ := torus_ode C τ hCE σ (s : ℂ) hs
  obtain ⟨h1, h2⟩ := real_branch _ _ s hd (Filter.Eventually.of_forall (fun t => torus_real C τ hCE σ t))
  refine ⟨h1, ?_⟩
  have hXre : (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r) = (((((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by rw [torus_real C τ hCE σ s]; simp)
  have hdre : (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))) = (((((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by rw [h2]; simp)
  rw [hXre, psi_real_complex C φ, hdre] at hsq
  exact_mod_cast hsq

/-- LC10: the tail of an improper integral is differentiable in its lower end: for f integrable on (a, ∞) and
continuous at x > a, the function y ↦ ∫ t in (y, ∞), f t has derivative -f x at x. Applied to the curve's period
integrand this is F'(x) = -1/√Ψ₂Sq(x) for F(x) = ∫ from x to ∞. -/
theorem tail_deriv (f : ℝ → ℝ) (a x : ℝ) (hf : MeasureTheory.IntegrableOn f (Set.Ioi a)) (hx : a < x)
    (hc : ContinuousAt f x) (hm : StronglyMeasurableAtFilter f (nhds x)) :
    HasDerivAt (fun y : ℝ => ∫ t in Set.Ioi y, f t) (-f x) x := by
  have key : (fun y : ℝ => ∫ t in Set.Ioi y, f t) =ᶠ[nhds x]
      (fun y : ℝ => (∫ t in y..(x + 1), f t) + ∫ t in Set.Ioi (x + 1), f t) := by
    filter_upwards [Ioo_mem_nhds hx (lt_add_one x)] with y hy
    have hy' : MeasureTheory.IntegrableOn f (Set.Ioi y) := hf.mono_set (Set.Ioi_subset_Ioi hy.1.le)
    have h := intervalIntegral.integral_Ioi_sub_Ioi hy' hy.2.le
    linarith
  have hint : IntervalIntegrable f MeasureTheory.volume x (x + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hf.mono_set (fun t ht => (lt_trans hx ht.1 : a < t)))
  have hd := intervalIntegral.integral_hasDerivAt_left hint hm hc
  have hd2 := hd.add_const (∫ t in Set.Ioi (x + 1), f t)
  exact hd2.congr_of_eventuallyEq key

/-- LC11: for the curve's own period integrand the tail integral F(y) = ∫ over (y, ∞) is differentiable at every x
where the 2-torsion cubic is positive, with F'(x) = -1/√Ψ₂Sq(x). -/
theorem integrand_tail_deriv (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand)
    (x : ℝ) (hx : 0 < W.Ψ₂Sq.eval x) :
    HasDerivAt (fun y : ℝ => ∫ t in Set.Ioi y, W.realPeriodIntegrand t) (-(W.realPeriodIntegrand x)) x := by
  have hc : ContinuousAt W.realPeriodIntegrand x := by
    unfold WeierstrassCurve.realPeriodIntegrand
    exact ContinuousAt.inv₀ ((Real.continuous_sqrt.continuousAt).comp (W.Ψ₂Sq.continuous.continuousAt))
      (Real.sqrt_ne_zero'.mpr hx)
  have hmeas : Measurable W.realPeriodIntegrand := by
    unfold WeierstrassCurve.realPeriodIntegrand
    exact (Real.continuous_sqrt.measurable.comp W.Ψ₂Sq.continuous.measurable).inv
  exact tail_deriv _ (x - 1) x hint.integrableOn (by linarith) hc
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter

/-- LC12: the tail integral carried along a real solution of the period equation has derivative exactly 1.
If Xr is differentiable at s with derivative d < 0, d² = Ψ₂Sq(Xr s) and Ψ₂Sq(Xr s) > 0, then
t ↦ ∫ over (Xr t, ∞) of the period integrand has derivative 1 at s. -/
theorem tail_along (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand)
    (Xr : ℝ → ℝ) (s d : ℝ) (hX : HasDerivAt Xr d s) (hpos : 0 < W.Ψ₂Sq.eval (Xr s))
    (hd : d ^ 2 = W.Ψ₂Sq.eval (Xr s)) (hneg : d < 0) :
    HasDerivAt (fun t : ℝ => ∫ u in Set.Ioi (Xr t), W.realPeriodIntegrand u) 1 s := by
  have h := (integrand_tail_deriv W hint (Xr s) hpos).comp s hX
  have hval : -(W.realPeriodIntegrand (Xr s)) * d = 1 := by
    unfold WeierstrassCurve.realPeriodIntegrand
    rw [← hd, Real.sqrt_sq_eq_abs, abs_of_neg hneg, inv_neg, neg_neg, inv_mul_cancel₀ hneg.ne]
  exact h.congr_deriv hval

/-- LC12: the period integral between two points of a real decreasing solution of the period equation equals the
distance between their parameters: on an open interval where Xr' < 0, Xr'² = Ψ₂Sq(Xr) and Ψ₂Sq(Xr) > 0,
(∫ over (Xr y, ∞)) - (∫ over (Xr x, ∞)) = y - x. -/
theorem tail_length (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand)
    (Xr d : ℝ → ℝ) (a b : ℝ)
    (hcond : ∀ t ∈ Set.Ioo a b, HasDerivAt Xr (d t) t ∧ 0 < W.Ψ₂Sq.eval (Xr t) ∧
      (d t) ^ 2 = W.Ψ₂Sq.eval (Xr t) ∧ d t < 0)
    (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    (∫ u in Set.Ioi (Xr y), W.realPeriodIntegrand u) - (∫ u in Set.Ioi (Xr x), W.realPeriodIntegrand u) =
      y - x := by
  have hG : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ => (∫ u in Set.Ioi (Xr t), W.realPeriodIntegrand u) - t) 0 t := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hcond t ht
    have h0 : HasDerivAt (fun t : ℝ => (∫ u in Set.Ioi (Xr t), W.realPeriodIntegrand u) - t) (1 - 1) t :=
      (tail_along W hint Xr t (d t) h1 h2 h3 h4).sub (hasDerivAt_id' t)
    simpa using h0
  have hconst := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (hG t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hG t ht).deriv) hx hy
  have hconst' : (∫ u in Set.Ioi (Xr x), W.realPeriodIntegrand u) - x =
      (∫ u in Set.Ioi (Xr y), W.realPeriodIntegrand u) - y := hconst
  linarith

/-- LC17: the curve's period integral along its real branch. On a real interval (a, b) where u t stays off the
lattice and Re X'(t) < 0, the integral of the curve's period integrand between X(y) and X(x) equals y - x. -/
theorem branch_length (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (φ : ℚ →+* ℝ)
    (hint : MeasureTheory.Integrable (C.map φ).realPeriodIntegrand) (a b : ℝ)
    (hoff : ∀ t ∈ Set.Ioo a b, ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice)
    (hneg : ∀ t ∈ Set.Ioo a b, (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ))).re < 0)
    (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    (∫ v in Set.Ioi ((((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (y : ℂ)) + σ.c.r).re), (C.map φ).realPeriodIntegrand v) -
        (∫ v in Set.Ioi ((((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (x : ℂ)) + σ.c.r).re), (C.map φ).realPeriodIntegrand v) = y - x := by
  refine tail_length (C.map φ) hint (fun t : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) + σ.c.r).re) (fun t : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ))).re) a b
    (fun t ht => ?_) x y hx hy
  obtain ⟨h1, h2⟩ := torus_real_ode C τ hCE σ φ t (hoff t ht)
  have hn := hneg t ht
  refine ⟨h1, ?_, h2, hn⟩
  rw [← h2]
  nlinarith [hn]

/-- LC13: the tail of an integrable function goes to 0: ∫ over (y, ∞) → 0 as y → ∞. For the period integrand this
is F(∞) = 0, the value of the tail integral at the pole of the torus coordinate. -/
theorem tail_tendsto_zero (f : ℝ → ℝ) (a : ℝ) (hf : MeasureTheory.IntegrableOn f (Set.Ioi a)) :
    Filter.Tendsto (fun y : ℝ => ∫ t in Set.Ioi y, f t) Filter.atTop (nhds 0) := by
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hf Filter.tendsto_id
  have h2 : Filter.Tendsto (fun y : ℝ => (∫ t in Set.Ioi a, f t) - ∫ t in a..y, f t) Filter.atTop
      (nhds ((∫ t in Set.Ioi a, f t) - ∫ t in Set.Ioi a, f t)) := tendsto_const_nhds.sub h1
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop a] with y hy
  have h3 := intervalIntegral.integral_Ioi_sub_Ioi hf hy
  linarith

/-- LC13: the torus coordinate has a double pole with leading coefficient exactly 1 at the origin:
X(s) = 1/s² + (u² ℘₀(u s) + r), where ℘₀ is the Weierstrass function with its pole term removed. -/
theorem torus_pole (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (s : ℂ) (hs : s ≠ 0) :
    ((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * s) + σ.c.r =
      1 / s ^ 2 + (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0 (((σ.c.u : ℂˣ) : ℂ) * s) + σ.c.r) := by
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  rw [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.expand_X]
  field_simp
  ring

/-- LC17: the torus coordinate runs to +∞ at the pole: Re X(t) → +∞ as t → 0 from the right. -/
theorem torus_tendsto_atTop (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) :
    Filter.Tendsto (fun t : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) + σ.c.r).re) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hA : AnalyticAt ℂ ((OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0) 0 :=
    PeriodPair.analyticAt_weierstrassPExcept _ 0
  have hc : ContinuousAt (fun z : ℂ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0 (((σ.c.u : ℂˣ) : ℂ) * z) + σ.c.r)) 0 := by
    have h1 : ContinuousAt (fun z : ℂ => ((σ.c.u : ℂˣ) : ℂ) * z) 0 := (continuous_const.mul continuous_id).continuousAt
    have h2 : ContinuousAt ((OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0) (((σ.c.u : ℂˣ) : ℂ) * 0) := by
      rw [mul_zero]; exact hA.continuousAt
    exact (continuousAt_const.mul (h2.comp h1)).add continuousAt_const
  have hRt : Filter.Tendsto (fun t : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0 (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) + σ.c.r).re) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((fun z : ℂ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0 (((σ.c.u : ℂˣ) : ℂ) * z) + σ.c.r)) 0).re) := by
    have h := (Complex.continuous_re.continuousAt.comp hc).tendsto
    have h2 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℂ)) := by
      have h3 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h3
    exact h.comp h2
  have hinv : Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have h0 : Filter.Tendsto (fun t : ℝ => t ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h4 : Filter.Tendsto (fun t : ℝ => t ^ 2) (nhds 0) (nhds (0 ^ 2)) := (continuous_pow 2).tendsto 0
        simpa using h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact pow_pos ht 2
    first
      | exact tendsto_inv_nhdsGT_zero.comp h0
      | exact tendsto_inv_zero_atTop.comp h0
  have hsum := hinv.atTop_add hRt
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  have e1 : (1 : ℂ) / (t : ℂ) ^ 2 = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rw [one_div]
  rw [torus_pole C τ hCE σ (t : ℂ) ht0, e1]
  simp only [Complex.add_re, Complex.ofReal_re]

/-- LC13: reflection at a half-lattice point: if 2 u s0 is in the lattice then ℘(u (2 s0 - s)) = ℘(u s), so the
torus coordinate retraces its values after a turning point. -/
theorem torus_reflect (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (s0 s : ℂ)
    (h : 2 * (((σ.c.u : ℂˣ) : ℂ) * s0) ∈ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice) :
    (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (2 * s0 - s)) =
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * s) := by
  have e : ((σ.c.u : ℂˣ) : ℂ) * (2 * s0 - s) = -(((σ.c.u : ℂˣ) : ℂ) * s) + 2 * (((σ.c.u : ℂˣ) : ℂ) * s0) := by ring
  rw [e, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.per_X h (-(((σ.c.u : ℂˣ) : ℂ) * s))]
  first
    | exact PeriodPair.weierstrassP_neg _ _
    | simp

/-- LC13: the whole-line integral splits at any real e into the part up to e and the tail beyond e. -/
theorem whole_split (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f) (e : ℝ) :
    (∫ x, f x) = (∫ x in Set.Iic e, f x) + ∫ x in Set.Ioi e, f x := by
  first
    | exact (MeasureTheory.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm
    | exact (intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm
    | (rw [← MeasureTheory.integral_add_compl measurableSet_Iic hf, Set.compl_Iic])

/-- LC18: a lattice that equals its own conjugate contains a nonzero REAL period. -/
theorem real_period_exists (L : PeriodPair)
    (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice) :
    ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ L.lattice := by
  by_cases h1 : L.ω₁.re = 0
  · by_cases h2 : L.ω₂.re = 0
    · exfalso
      have hind := LinearIndependent.pair_iff.mp L.indep (L.ω₂.im) (-L.ω₁.im) (by
        apply Complex.ext <;> simp [h1, h2] <;> ring)
      have hω2 : L.ω₂ = 0 := Complex.ext h2 (by simpa using hind.1)
      have h01 := LinearIndependent.pair_iff.mp L.indep 0 1 (by simp [hω2])
      exact one_ne_zero h01.2
    · refine ⟨2 * L.ω₂.re, mul_ne_zero two_ne_zero h2, ?_⟩
      have e : ((2 * L.ω₂.re : ℝ) : ℂ) = L.ω₂ + (starRingEnd ℂ) L.ω₂ := (Complex.add_conj L.ω₂).symm
      rw [e]
      exact L.lattice.add_mem L.ω₂_mem_lattice ((hL _).mpr L.ω₂_mem_lattice)
  · refine ⟨2 * L.ω₁.re, mul_ne_zero two_ne_zero h1, ?_⟩
    have e : ((2 * L.ω₁.re : ℝ) : ℂ) = L.ω₁ + (starRingEnd ℂ) L.ω₁ := (Complex.add_conj L.ω₁).symm
    rw [e]
    exact L.lattice.add_mem L.ω₁_mem_lattice ((hL _).mpr L.ω₁_mem_lattice)

/-- LC18: the real periods of such a lattice are exactly the integer multiples of one positive real number,
its smallest positive real period. -/
theorem real_periods_cyclic (L : PeriodPair)
    (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * a := by
  let S : AddSubgroup ℝ :=
    { carrier := {x : ℝ | (x : ℂ) ∈ L.lattice}
      add_mem' := fun {x y} hx hy => by
        show ((x + y : ℝ) : ℂ) ∈ L.lattice
        rw [Complex.ofReal_add]; exact L.lattice.add_mem hx hy
      zero_mem' := by
        show ((0 : ℝ) : ℂ) ∈ L.lattice
        rw [Complex.ofReal_zero]; exact L.lattice.zero_mem
      neg_mem' := fun {x} hx => by
        show ((-x : ℝ) : ℂ) ∈ L.lattice
        rw [Complex.ofReal_neg]; exact L.lattice.neg_mem hx }
  have hmemS : ∀ x : ℝ, x ∈ S ↔ (x : ℂ) ∈ L.lattice := fun x => Iff.rfl
  obtain ⟨x0, hx0, hx0m⟩ := real_period_exists L hL
  rcases S.dense_or_cyclic with hd | ⟨a, ha⟩
  · exfalso
    have hcl : IsClosed (S : Set ℝ) := L.isClosed_lattice.preimage Complex.continuous_ofReal
    have huniv : (S : Set ℝ) = Set.univ := by rw [← hcl.closure_eq]; exact hd.closure_eq
    have hall : ∀ x : ℝ, (x : ℂ) ∈ L.lattice := fun x => by
      have hx : x ∈ (S : Set ℝ) := by rw [huniv]; trivial
      exact hx
    haveI : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
    have hinj : Function.Injective (fun x : ℝ => (⟨(x : ℂ), hall x⟩ : L.lattice)) := fun x y h => by
      have h' : (x : ℂ) = (y : ℂ) := congrArg Subtype.val h
      exact Complex.ofReal_injective h'
    exact not_countable hinj.countable
  · have ha0 : a ≠ 0 := by
      intro h0
      have hx : x0 ∈ S := hx0m
      rw [ha, h0] at hx
      obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.mp hx
      simp at hn
      exact hx0 hn.symm
    refine ⟨|a|, abs_pos.mpr ha0, fun x => ?_⟩
    rw [← hmemS x, ha, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨k, by rw [h, zsmul_eq_mul]⟩
      · exact ⟨-k, by rw [h, zsmul_eq_mul]; push_cast; ring⟩
    · rintro ⟨n, rfl⟩
      rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨n, by rw [h, zsmul_eq_mul]⟩
      · exact ⟨-n, by rw [h, zsmul_eq_mul]; push_cast; ring⟩

/-- LC18: the tail integral of an integrable function is continuous in its lower end. -/
theorem tail_continuous (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f) :
    Continuous (fun y : ℝ => ∫ t in Set.Ioi y, f t) := by
  have key : (fun y : ℝ => ∫ t in Set.Ioi y, f t) =
      fun y : ℝ => (∫ t in Set.Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..y, f t := by
    funext y
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (hf.integrableOn (s := Set.Ioi (0 : ℝ)))
      (hf.integrableOn (s := Set.Ioi y))
    linarith
  rw [key]
  exact continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable) 0)

/-- LC18: the torus coordinate is the Weierstrass function of the curve's OWN lattice plus the rational shift:
u² ℘_τ(u z) = ℘_M(z) for the curve's period pair M. -/
theorem torus_eq_curve_wp (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹) (z : ℂ) :
    ((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * z) = M.weierstrassP z := by
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hX := hMs.X (((σ.c.u : ℂˣ) : ℂ) * z)
  rw [inv_mul_cancel_left₀ hu] at hX
  rw [hX]; field_simp

/-- LC18: turning points in the curve's own lattice: 2 u s is a standard lattice point iff 2 s is a period of M. -/
theorem turning_curve_lattice (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹) (s : ℂ) :
    2 * (((σ.c.u : ℂˣ) : ℂ) * s) ∈ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice ↔ 2 * s ∈ M.lattice := by
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h := hMs.mem (2 * (((σ.c.u : ℂˣ) : ℂ) * s))
  have e : (((σ.c.u : ℂˣ) : ℂ))⁻¹ * (2 * (((σ.c.u : ℂˣ) : ℂ) * s)) = 2 * s := by field_simp
  rw [e] at h
  exact h.symm

/-- LC18: poles in the curve's own lattice: u s is a standard lattice point iff s is a period of M. -/
theorem off_curve_lattice (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹) (s : ℂ) :
    ((σ.c.u : ℂˣ) : ℂ) * s ∈ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice ↔ s ∈ M.lattice := by
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h := hMs.mem (((σ.c.u : ℂˣ) : ℂ) * s)
  rw [inv_mul_cancel_left₀ hu] at h
  exact h.symm

/-- LC18: a continuous real function with no zero on an open interval keeps its sign there. -/
theorem sign_const_on_Ioo (g : ℝ → ℝ) (a b : ℝ) (hg : ContinuousOn g (Set.Ioo a b))
    (h0 : ∀ t ∈ Set.Ioo a b, g t ≠ 0) (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hneg : g x < 0) : g y < 0 := by
  by_contra hcon
  have hy0 : 0 < g y := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (h0 y hy))
  have hsub := isPreconnected_Ioo.intermediate_value hx hy hg
  obtain ⟨t, ht, hgt⟩ := hsub ⟨hneg.le, hy0.le⟩
  exact h0 t ht hgt

/-- LC19: strictly between 0 and the smallest positive real period there is no real period. -/
theorem no_real_period_below (M : PeriodPair) (a : ℝ) (ha : 0 < a)
    (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a) (t : ℝ) (ht : 0 < t) (hta : t < a) :
    (t : ℂ) ∉ M.lattice := by
  intro h
  obtain ⟨n, hn⟩ := (hcyc t).mp h
  have hna : (0 : ℝ) < n * a := hn ▸ ht
  have hn0 : (0 : ℝ) < n := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have h1 : (0 : ℤ) < n := by exact_mod_cast hn0
    exact_mod_cast (Int.add_one_le_iff.mpr h1)
  nlinarith

/-- LC19: before the half period the torus coordinate has no pole and no turning point: for 0 < t < a/2,
u t is off the standard lattice and the real derivative Re X'(t) is not zero. -/
theorem no_turning_before_half (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso
      (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair)
    (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹)
    (a : ℝ) (ha : 0 < a) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a)
    (t : ℝ) (ht : 0 < t) (hta : t < a / 2) :
    ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice ∧
      (((σ.c.u : ℂˣ) : ℂ) ^ 3 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
          (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ))).re ≠ 0 := by
  have hoff : ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice :=
    (off_curve_lattice C τ hCE σ M hMs (t : ℂ)).not.mpr
      (no_real_period_below M a ha hcyc t ht (by linarith))
  refine ⟨hoff, ?_⟩
  have h2t : ((2 * t : ℝ) : ℂ) ∉ M.lattice := no_real_period_below M a ha hcyc (2 * t) (by linarith) (by linarith)
  have hne : ((σ.c.u : ℂˣ) : ℂ) ^ 3 *
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
        (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) ≠ 0 := by
    intro h0
    have h1 := (torus_turning C τ hCE σ (t : ℂ)).mp h0
    have h3 := (turning_curve_lattice C τ hCE σ M hMs (t : ℂ)).mp h1
    apply h2t
    have e : ((2 * t : ℝ) : ℂ) = 2 * (t : ℂ) := by push_cast; ring
    rw [e]; exact h3
  obtain ⟨-, him⟩ := real_branch _ _ t (torus_ode C τ hCE σ (t : ℂ) hoff).1
    (Filter.Eventually.of_forall (fun s => torus_real C τ hCE σ s))
  intro hre
  exact hne (Complex.ext (by simpa using hre) (by simpa using him))

/-- LC19: the real derivative Re X' is continuous at every real t with u t off the lattice. -/
theorem deriv_re_continuousAt (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso
      (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (t : ℝ)
    (hoff : ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice) :
    ContinuousAt (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
          (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) t := by
  have h1 : ContinuousAt (fun z : ℂ => ((σ.c.u : ℂˣ) : ℂ) * z) (t : ℂ) :=
    (continuous_const.mul continuous_id).continuousAt
  have h2 : ContinuousAt (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
      (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) :=
    (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ana_Y hoff).continuousAt
  have h3 : ContinuousAt (fun z : ℂ => ((σ.c.u : ℂˣ) : ℂ) ^ 3 *
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
        (((σ.c.u : ℂˣ) : ℂ) * z)) (t : ℂ) := continuousAt_const.mul (h2.comp h1)
  exact Complex.continuous_re.continuousAt.comp (h3.comp Complex.continuous_ofReal.continuousAt)

/-- LC20: before the half period the torus coordinate is strictly decreasing: Re X'(y) < 0 for 0 < y < a/2.
(It has no zero there, so it keeps one sign; a positive sign would make X increasing, against X → +∞ at 0.) -/
theorem deriv_neg_before_half (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹)
    (a : ℝ) (ha : 0 < a) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a)
    (y : ℝ) (hy : 0 < y) (hya : y < a / 2) : (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (y : ℂ))).re < 0 := by
  have hfacts : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice ∧ (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) t ≠ 0 :=
    fun t ht => no_turning_before_half C τ hCE σ M hMs a ha hcyc t ht.1 ht.2
  have hcont : ContinuousOn (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) (Set.Ioo (0 : ℝ) (a / 2)) :=
    fun t ht => (deriv_re_continuousAt C τ hCE σ t (hfacts t ht).1).continuousWithinAt
  by_contra hcon
  have hpos_y : 0 < (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) y := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (hfacts y ⟨hy, hya⟩).2)
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), 0 < (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) t := by
    intro t ht
    by_contra hc
    have hneg : (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) t < 0 := lt_of_le_of_ne (not_lt.mp hc) (hfacts t ht).2
    have h := sign_const_on_Ioo (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) 0 (a / 2) hcont (fun s hs => (hfacts s hs).2) t y ht ⟨hy, hya⟩ hneg
    linarith
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), HasDerivAt (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) t) t := fun t ht =>
    (real_branch _ _ t (torus_ode C τ hCE σ (t : ℂ) (hfacts t ht).1).1
      (Filter.Eventually.of_forall (fun s => torus_real C τ hCE σ s))).1
  have hmono : StrictMonoOn (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (Set.Ioo (0 : ℝ) (a / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (a / 2))
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hderiv t ht).deriv]
      exact hpos t ht
  have htop := torus_tendsto_atTop C τ hCE σ
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) y + 1 ≤ (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) t :=
    htop.eventually (Filter.eventually_ge_atTop ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) y + 1))
  have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) y := by
    first
      | exact Ioo_mem_nhdsGT hy
      | exact Ioo_mem_nhdsWithin_Ioi' hy
  obtain ⟨t, ht1, ht2⟩ := (hev.and hev2).exists
  have hlt := hmono ⟨ht2.1, by linarith [ht2.2]⟩ ⟨hy, hya⟩ ht2.2
  linarith

/-- LC20: THE TAIL IS THE HALF PERIOD. For the smallest positive real period a of the curve's lattice, the curve's
period integral over (Re X(a/2), ∞) equals a/2. -/
theorem tail_half_period (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹)
    (a : ℝ) (ha : 0 < a) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a)
    (φ : ℚ →+* ℝ) (hint : MeasureTheory.Integrable (C.map φ).realPeriodIntegrand) :
    (∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (a / 2)), (C.map φ).realPeriodIntegrand v) = a / 2 := by
  have hoff : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice :=
    fun t ht => (no_turning_before_half C τ hCE σ M hMs a ha hcyc t ht.1 ht.2).1
  have hneg : ∀ t ∈ Set.Ioo (0 : ℝ) (a / 2), (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) t < 0 :=
    fun t ht => deriv_neg_before_half C τ hCE σ M hMs a ha hcyc t ht.1 ht.2
  have hlen := branch_length C τ hCE σ φ hint 0 (a / 2) hoff hneg
  have hA : ∀ y ∈ Set.Ioo (0 : ℝ) (a / 2),
      (∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) y), (C.map φ).realPeriodIntegrand v) = y := by
    intro y hy
    have h0 : Filter.Tendsto (fun x : ℝ => ∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) x), (C.map φ).realPeriodIntegrand v)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
      (tail_tendsto_zero (C.map φ).realPeriodIntegrand 0 hint.integrableOn).comp
        (torus_tendsto_atTop C τ hCE σ)
    have h1 : Filter.Tendsto
        (fun x : ℝ => (∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) y), (C.map φ).realPeriodIntegrand v) - (y - x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) y), (C.map φ).realPeriodIntegrand v) - (y - 0))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.sub (Filter.tendsto_id.mono_left nhdsWithin_le_nhds))
    have heq : (fun x : ℝ => ∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) x), (C.map φ).realPeriodIntegrand v)
        =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun x : ℝ => (∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) y), (C.map φ).realPeriodIntegrand v) - (y - x)) := by
      have hmem : Set.Ioo (0 : ℝ) y ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        first
          | exact Ioo_mem_nhdsGT hy.1
          | exact Ioo_mem_nhdsWithin_Ioi' hy.1
      filter_upwards [hmem] with x hx
      have h2 := hlen x y ⟨hx.1, by linarith [hx.2, hy.2]⟩ hy
      linarith
    have h3 := tendsto_nhds_unique (h0.congr' heq) h1
    linarith
  have hoffa : ((σ.c.u : ℂˣ) : ℂ) * ((a / 2 : ℝ) : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice :=
    (off_curve_lattice C τ hCE σ M hMs ((a / 2 : ℝ) : ℂ)).not.mpr
      (no_real_period_below M a ha hcyc (a / 2) (by linarith) (by linarith))
  have hcontX : ContinuousAt (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (a / 2) :=
    (real_branch _ _ (a / 2) (torus_ode C τ hCE σ ((a / 2 : ℝ) : ℂ) hoffa).1
      (Filter.Eventually.of_forall (fun s => torus_real C τ hCE σ s))).1.continuousAt
  have hcontF := tail_continuous (C.map φ).realPeriodIntegrand hint
  have hH : Filter.Tendsto (fun y : ℝ => ∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) y), (C.map φ).realPeriodIntegrand v)
      (nhdsWithin (a / 2) (Set.Iio (a / 2)))
      (nhds (∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (a / 2)), (C.map φ).realPeriodIntegrand v)) :=
    ((hcontF.continuousAt.comp hcontX).tendsto).mono_left nhdsWithin_le_nhds
  have hid : Filter.Tendsto (fun y : ℝ => y) (nhdsWithin (a / 2) (Set.Iio (a / 2))) (nhds (a / 2)) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have heq2 : (fun y : ℝ => ∫ v in Set.Ioi ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) y), (C.map φ).realPeriodIntegrand v)
      =ᶠ[nhdsWithin (a / 2) (Set.Iio (a / 2))] (fun y : ℝ => y) := by
    have hmem : Set.Ioo (0 : ℝ) (a / 2) ∈ nhdsWithin (a / 2) (Set.Iio (a / 2)) := by
      first
        | exact Ioo_mem_nhdsLT (by linarith)
        | exact Ioo_mem_nhdsWithin_Iio' (by linarith)
    filter_upwards [hmem] with y hy using hA y hy
  exact tendsto_nhds_unique (hH.congr' heq2) hid

/-- LC21: the torus value at the half period is a root of the curve's 2-torsion cubic over ℝ. -/
theorem turning_value_is_root (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹)
    (a : ℝ) (ha : 0 < a) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a)
    (φ : ℚ →+* ℝ) :
    Polynomial.eval ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (a / 2)) (C.map φ).Ψ₂Sq = 0 := by
  have hoffa : ((σ.c.u : ℂˣ) : ℂ) * ((a / 2 : ℝ) : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice :=
    (off_curve_lattice C τ hCE σ M hMs ((a / 2 : ℝ) : ℂ)).not.mpr
      (no_real_period_below M a ha hcyc (a / 2) (by linarith) (by linarith))
  obtain ⟨-, h2⟩ := torus_real_ode C τ hCE σ φ (a / 2) hoffa
  have hmem : 2 * ((a / 2 : ℝ) : ℂ) ∈ M.lattice := by
    have e : 2 * ((a / 2 : ℝ) : ℂ) = (a : ℂ) := by push_cast; ring
    rw [e]; exact (hcyc a).mpr ⟨1, by simp⟩
  have hturn : (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * ((a / 2 : ℝ) : ℂ))) = 0 :=
    (torus_turning C τ hCE σ ((a / 2 : ℝ) : ℂ)).mpr
      ((turning_curve_lattice C τ hCE σ M hMs ((a / 2 : ℝ) : ℂ)).mpr hmem)
  rw [hturn] at h2
  simpa using h2.symm

/-- LC21: the 2-torsion cubic is positive everywhere above the torus value at the half period, so that value is the
LARGEST real root. (The torus coordinate runs continuously from +∞ down to it, and Ψ₂Sq(X) = X'² > 0 on the way.) -/
theorem psi_pos_above (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹)
    (a : ℝ) (ha : 0 < a) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a)
    (φ : ℚ →+* ℝ) (x : ℝ) (hx : (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (a / 2) < x) :
    0 < Polynomial.eval x (C.map φ).Ψ₂Sq := by
  have hoff : ∀ t : ℝ, 0 < t → t ≤ a / 2 → ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice := fun t ht hta =>
    (off_curve_lattice C τ hCE σ M hMs (t : ℂ)).not.mpr
      (no_real_period_below M a ha hcyc t ht (by linarith))
  have hcont : ∀ t : ℝ, 0 < t → t ≤ a / 2 → ContinuousAt (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) t := fun t ht hta =>
    (real_branch _ _ t (torus_ode C τ hCE σ (t : ℂ) (hoff t ht hta)).1
      (Filter.Eventually.of_forall (fun s => torus_real C τ hCE σ s))).1.continuousAt
  have htop := torus_tendsto_atTop C τ hCE σ
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ≤ (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) t :=
    htop.eventually (Filter.eventually_ge_atTop x)
  have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) (a / 2) := by
    first
      | exact Ioo_mem_nhdsGT (by linarith)
      | exact Ioo_mem_nhdsWithin_Ioi' (by linarith)
  obtain ⟨t1, ht1x, ht1⟩ := (hev.and hev2).exists
  have hcontOn : ContinuousOn (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (Set.Icc t1 (a / 2)) := fun t ht =>
    (hcont t (lt_of_lt_of_le ht1.1 ht.1) ht.2).continuousWithinAt
  have hivt := intermediate_value_Icc' (le_of_lt ht1.2) hcontOn
  obtain ⟨t, ht, hxt⟩ := hivt ⟨le_of_lt hx, ht1x⟩
  have htlt : t < a / 2 := by
    rcases lt_or_eq_of_le ht.2 with h | h
    · exact h
    · exfalso
      rw [h] at hxt
      linarith
  have ht0 : 0 < t := lt_of_lt_of_le ht1.1 ht.1
  obtain ⟨hofft, hd0⟩ := no_turning_before_half C τ hCE σ M hMs a ha hcyc t ht0 htlt
  obtain ⟨-, hsq⟩ := torus_real_ode C τ hCE σ φ t hofft
  have hxt' : (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) + σ.c.r).re = x := hxt
  rw [hxt'] at hsq
  rw [← hsq]
  positivity

/-- LC22: where the 2-torsion cubic is not positive the period integrand is zero, so the period integral over
(-∞, e] vanishes when the cubic is ≤ 0 on that whole half-line. -/
theorem rest_zero_of_nonpos (W : WeierstrassCurve ℝ) (e : ℝ)
    (h : ∀ x ≤ e, Polynomial.eval x W.Ψ₂Sq ≤ 0) :
    (∫ x in Set.Iic e, W.realPeriodIntegrand x) = 0 := by
  apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  unfold WeierstrassCurve.realPeriodIntegrand
  rw [Real.sqrt_eq_zero'.mpr (h x hx), inv_zero]

/-- LC22: the 2-torsion cubic factors through any real root e:
Ψ₂Sq(x) = 4 (x - e) (x² + (e + b₂/4) x + (e² + b₂ e/4 + b₄/2)). -/
theorem cubic_factor (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0) (x : ℝ) :
    Polynomial.eval x W.Ψ₂Sq =
      4 * (x - e) * (x ^ 2 + (e + W.b₂ / 4) * x + (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) := by
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at he ⊢
  linear_combination he

/-- LC22: one real root. If the quadratic factor has negative discriminant, the cubic is ≤ 0 everywhere at or
below the root e. -/
theorem psi_nonpos_below (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0)
    (hD : (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) < 0) (x : ℝ) (hx : x ≤ e) :
    Polynomial.eval x W.Ψ₂Sq ≤ 0 := by
  rw [cubic_factor W e he x]
  have hq : 0 < x ^ 2 + (e + W.b₂ / 4) * x + (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) := by
    nlinarith [sq_nonneg (x + (e + W.b₂ / 4) / 2)]
  have h4 : 4 * (x - e) ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg h4 hq.le

/-- LC23: the curve's discriminant through a real root e of the 2-torsion cubic:
Δ = 16 · (discriminant of the quadratic factor) · (quadratic factor at e)². -/
theorem delta_factor (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0) :
    W.Δ = 16 * ((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) *
      (e ^ 2 + (e + W.b₂ / 4) * e + (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) ^ 2 := by
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at he
  have hb6 : W.b₆ = -(4 * e ^ 3 + W.b₂ * e ^ 2 + 2 * W.b₄ * e) := by linarith
  have hb8 : W.b₈ = (W.b₂ * W.b₆ - W.b₄ ^ 2) / 4 := by
    have h := W.b_relation
    linarith
  unfold WeierstrassCurve.Δ
  rw [hb8, hb6]
  ring

/-- LC23: three real roots. If the quadratic factor has positive discriminant, the 2-torsion cubic is
4 (x - e)(x - e1)(x - e2) with e1 < e2 real. -/
theorem cubic_three_roots (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0)
    (hD : 0 < (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) :
    ∃ e1 e2 : ℝ, e1 < e2 ∧ ∀ x : ℝ, Polynomial.eval x W.Ψ₂Sq = 4 * (x - e) * (x - e1) * (x - e2) := by
  have hs : √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) *
      √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) =
      (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) := Real.mul_self_sqrt hD.le
  have hpos := Real.sqrt_pos.mpr hD
  refine ⟨(-(e + W.b₂ / 4) - √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2))) / 2,
    (-(e + W.b₂ / 4) + √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2))) / 2,
    by linarith, fun x => ?_⟩
  rw [cubic_factor W e he x]
  linear_combination (x - e) * hs

/-- LC23: translation by the 2-torsion point (e1, 0) on a cubic with three real roots. With
T(y) = e1 + (e0 - e1)(e2 - e1)/(y - e1), the cubic at T(y) is the cubic at y times T'(y)². This is why the
period integral over the bounded component equals the tail. -/
theorem two_torsion_translate (e0 e1 e2 y : ℝ) (hy : y ≠ e1) :
    4 * ((e1 + (e0 - e1) * (e2 - e1) / (y - e1)) - e0) * ((e1 + (e0 - e1) * (e2 - e1) / (y - e1)) - e1) *
        ((e1 + (e0 - e1) * (e2 - e1) / (y - e1)) - e2) =
      4 * (y - e0) * (y - e1) * (y - e2) * ((e0 - e1) * (e2 - e1) / (y - e1) ^ 2) ^ 2 := by
  have h : y - e1 ≠ 0 := sub_ne_zero.mpr hy
  field_simp
  ring

/-- LC24: three real roots, with the value of the quadratic factor at the root e recorded:
Ψ₂Sq(x) = 4 (x - e)(x - e1)(x - e2), e1 < e2, and (e - e1)(e - e2) = the quadratic factor at e. -/
theorem cubic_three_roots_at (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0)
    (hD : 0 < (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) :
    ∃ e1 e2 : ℝ, e1 < e2 ∧ (∀ x : ℝ, Polynomial.eval x W.Ψ₂Sq = 4 * (x - e) * (x - e1) * (x - e2)) ∧
      (e - e1) * (e - e2) = e ^ 2 + (e + W.b₂ / 4) * e + (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) := by
  have hs : √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) *
      √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) =
      (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) := Real.mul_self_sqrt hD.le
  have hpos := Real.sqrt_pos.mpr hD
  refine ⟨(-(e + W.b₂ / 4) - √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2))) / 2,
    (-(e + W.b₂ / 4) + √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2))) / 2,
    by linarith, fun x => ?_, ?_⟩
  · rw [cubic_factor W e he x]
    linear_combination (x - e) * hs
  · linear_combination (-1 / 4 : ℝ) * hs

/-- LC24: the bounded oval has the same period integral as the unbounded tail. For the cubic
4 (x - e0)(x - e1)(x - e2) with e1 < e2 < e0, translation by the 2-torsion point (e1, 0),
y ↦ e1 + (e0 - e1)(e2 - e1)/(y - e1), carries (e0, ∞) onto (e1, e2) and preserves dx/√Ψ₂Sq. -/
theorem oval_eq_tail (W : WeierstrassCurve ℝ) (e0 e1 e2 : ℝ) (h12 : e1 < e2) (h20 : e2 < e0)
    (hfac : ∀ x : ℝ, Polynomial.eval x W.Ψ₂Sq = 4 * (x - e0) * (x - e1) * (x - e2)) :
    (∫ x in Set.Ioo e1 e2, W.realPeriodIntegrand x) = ∫ y in Set.Ioi e0, W.realPeriodIntegrand y := by
  have hK : 0 < (e0 - e1) * (e2 - e1) := mul_pos (by linarith) (by linarith)
  have hK' := hK.ne'
  have himg : (fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) / (y - e1)) '' Set.Ioi e0 = Set.Ioo e1 e2 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hd : 0 < y - e1 := by linarith
      have h1 : 0 < (e0 - e1) * (e2 - e1) / (y - e1) := div_pos hK hd
      have h2 : (e0 - e1) * (e2 - e1) / (y - e1) < e2 - e1 := by
        rw [div_lt_iff₀ hd]
        nlinarith [mul_pos (sub_pos.mpr h12) (sub_pos.mpr hy)]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      have hd : 0 < x - e1 := by linarith
      have hd' := hd.ne'
      have h1 : e0 - e1 < (e0 - e1) * (e2 - e1) / (x - e1) := by
        rw [lt_div_iff₀ hd]
        nlinarith [mul_pos (sub_pos.mpr (h12.trans h20)) (sub_pos.mpr hx2)]
      have h2 : (e0 - e1) * (e2 - e1) / ((e0 - e1) * (e2 - e1) / (x - e1)) = x - e1 := by
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hK']
      refine ⟨e1 + (e0 - e1) * (e2 - e1) / (x - e1), by linarith, ?_⟩
      have h3 : e1 + (e0 - e1) * (e2 - e1) / (x - e1) - e1 = (e0 - e1) * (e2 - e1) / (x - e1) := by ring
      rw [h3, h2]
      ring
  have hder : ∀ y ∈ Set.Ioi e0, HasDerivWithinAt (fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) / (y - e1))
      (-((e0 - e1) * (e2 - e1) / (y - e1) ^ 2)) (Set.Ioi e0) y := by
    intro y hy
    have hy0 : e0 < y := hy
    have hd : y - e1 ≠ 0 := by intro h; linarith
    have h1 : HasDerivAt (fun y : ℝ => y - e1) 1 y := (hasDerivAt_id y).sub_const e1
    have h3 := ((h1.inv hd).const_mul ((e0 - e1) * (e2 - e1))).const_add e1
    have hfun : (fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) / (y - e1)) =
        fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) * (y - e1)⁻¹ := by
      funext y
      rw [div_eq_mul_inv]
    rw [hfun]
    exact (h3.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn (fun y : ℝ => e1 + (e0 - e1) * (e2 - e1) / (y - e1)) (Set.Ioi e0) := by
    intro y hy z hz h
    have hy0 : e0 < y := hy
    have hz0 : e0 < z := hz
    have hy' : y - e1 ≠ 0 := by intro h; linarith
    have hz' : z - e1 ≠ 0 := by intro h; linarith
    have h' : e1 + (e0 - e1) * (e2 - e1) / (y - e1) = e1 + (e0 - e1) * (e2 - e1) / (z - e1) := h
    have h1 : (e0 - e1) * (e2 - e1) / (y - e1) = (e0 - e1) * (e2 - e1) / (z - e1) := by linarith
    rw [div_eq_div_iff hy' hz'] at h1
    have h2 : (e0 - e1) * (e2 - e1) * ((z - e1) - (y - e1)) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hK'
    · linarith
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy0 : e0 < y := hy
  have hd : 0 < y - e1 := by linarith
  have hpsi : 0 < Polynomial.eval y W.Ψ₂Sq := by
    rw [hfac y]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hd) (by linarith)
  have hTpos : 0 < (e0 - e1) * (e2 - e1) / (y - e1) ^ 2 := div_pos hK (pow_pos hd 2)
  have hkey : Polynomial.eval (e1 + (e0 - e1) * (e2 - e1) / (y - e1)) W.Ψ₂Sq =
      Polynomial.eval y W.Ψ₂Sq * ((e0 - e1) * (e2 - e1) / (y - e1) ^ 2) ^ 2 := by
    rw [hfac, hfac y]
    exact two_torsion_translate e0 e1 e2 y (by intro h; linarith)
  show |(-((e0 - e1) * (e2 - e1) / (y - e1) ^ 2))| • W.realPeriodIntegrand (e1 + (e0 - e1) * (e2 - e1) / (y - e1)) =
    W.realPeriodIntegrand y
  unfold WeierstrassCurve.realPeriodIntegrand
  rw [hkey, Real.sqrt_mul hpsi.le, Real.sqrt_sq hTpos.le, abs_neg, abs_of_pos hTpos, smul_eq_mul, mul_inv,
    mul_left_comm, mul_inv_cancel₀ hTpos.ne', mul_one]

/-- LC24: three real roots. Below the largest root e0 the period integral is exactly the tail: the integrand
vanishes off the bounded oval (e1, e2), and the oval equals the tail. -/
theorem below_eq_tail (W : WeierstrassCurve ℝ) (e0 : ℝ) (he : Polynomial.eval e0 W.Ψ₂Sq = 0)
    (hpos : ∀ x : ℝ, e0 < x → 0 < Polynomial.eval x W.Ψ₂Sq) (hΔ : W.Δ ≠ 0)
    (hD : 0 < (e0 + W.b₂ / 4) ^ 2 - 4 * (e0 ^ 2 + W.b₂ * e0 / 4 + W.b₄ / 2)) :
    (∫ x in Set.Iic e0, W.realPeriodIntegrand x) = ∫ y in Set.Ioi e0, W.realPeriodIntegrand y := by
  obtain ⟨e1, e2, h12, hfac, hQ⟩ := cubic_three_roots_at W e0 he hD
  have hQ0 : e0 ^ 2 + (e0 + W.b₂ / 4) * e0 + (e0 ^ 2 + W.b₂ * e0 / 4 + W.b₄ / 2) ≠ 0 := by
    intro h
    apply hΔ
    rw [delta_factor W e0 he, h]
    ring
  have h2ne : e2 ≠ e0 := by
    intro h
    apply hQ0
    rw [← hQ, h]
    ring
  have h20 : e2 < e0 := by
    rcases lt_or_gt_of_ne h2ne with h | h
    · exact h
    · exfalso
      have h0 : Polynomial.eval e2 W.Ψ₂Sq = 0 := by
        rw [hfac e2]
        ring
      linarith [hpos e2 h]
  rw [← oval_eq_tail W e0 e1 e2 h12 h20 hfac]
  refine MeasureTheory.setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Iic
    (fun x hx => le_of_lt (lt_trans hx.2 h20)) (fun x hx => ?_)
  have hx0 : x ≤ e0 := hx.1
  have hxn : ¬ (e1 < x ∧ x < e2) := hx.2
  have hle : Polynomial.eval x W.Ψ₂Sq ≤ 0 := by
    rw [hfac x]
    by_cases h1 : x ≤ e1
    · have ha : 0 ≤ (x - e0) * (x - e1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hb : 0 ≤ -(x - e2) := by linarith
      nlinarith [mul_nonneg ha hb]
    · have h1' : e1 < x := not_le.mp h1
      have h2 : e2 ≤ x := by
        by_contra hc
        exact hxn ⟨h1', not_le.mp hc⟩
      have ha : 0 ≤ -(x - e0) * (x - e1) := mul_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ x - e2 := by linarith
      nlinarith [mul_nonneg ha hb]
  unfold WeierstrassCurve.realPeriodIntegrand
  rw [Real.sqrt_eq_zero'.mpr hle, inv_zero]

/-- LC24: THE COUNT. For a real Weierstrass curve with Δ ≠ 0 whose 2-torsion cubic has largest real root e0,
the period integral below e0 is 0 (one real root) or equals the tail above e0 (three real roots). -/
theorem below_zero_or_tail (W : WeierstrassCurve ℝ) (e0 : ℝ) (he : Polynomial.eval e0 W.Ψ₂Sq = 0)
    (hpos : ∀ x : ℝ, e0 < x → 0 < Polynomial.eval x W.Ψ₂Sq) (hΔ : W.Δ ≠ 0) :
    (∫ x in Set.Iic e0, W.realPeriodIntegrand x) = 0 ∨
      (∫ x in Set.Iic e0, W.realPeriodIntegrand x) = ∫ y in Set.Ioi e0, W.realPeriodIntegrand y := by
  rcases lt_trichotomy ((e0 + W.b₂ / 4) ^ 2 - 4 * (e0 ^ 2 + W.b₂ * e0 / 4 + W.b₄ / 2)) 0 with h | h | h
  · exact Or.inl (rest_zero_of_nonpos W e0 (fun x hx => psi_nonpos_below W e0 he h x hx))
  · exfalso
    apply hΔ
    rw [delta_factor W e0 he, h]
    ring
  · exact Or.inr (below_eq_tail W e0 he hpos hΔ h)

/-- LC25: LATTICE COMPARISON GIVES THE ANCHOR. If a nonzero rational multiple of z lies in a lattice that is
stable under complex conjugation and whose real points are ℤ·a, then Re z is a rational multiple of a. -/
theorem re_rat_of_lattice (L : PeriodPair)
    (hL : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice)
    (a : ℝ) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * a)
    (z : ℂ) (c : ℚ) (hc : c ≠ 0) (hz : (c : ℂ) * z ∈ L.lattice) :
    ∃ q : ℚ, z.re = (q : ℝ) * a := by
  have h1 : (starRingEnd ℂ) ((c : ℂ) * z) ∈ L.lattice := (hL _).mpr hz
  have hre : ((c : ℂ) * z).re = (c : ℝ) * z.re := by
    simp [Complex.mul_re]
  have e : (c : ℂ) * z + (starRingEnd ℂ) ((c : ℂ) * z) = ((2 * ((c : ℝ) * z.re) : ℝ) : ℂ) := by
    rw [Complex.add_conj, hre]
  have h2 : ((2 * ((c : ℝ) * z.re) : ℝ) : ℂ) ∈ L.lattice := by
    rw [← e]
    exact L.lattice.add_mem hz h1
  obtain ⟨n, hn⟩ := (hcyc _).mp h2
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have h3 : z.re = (n : ℝ) / (2 * (c : ℝ)) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hc')]
    linear_combination hn
  exact ⟨n / (2 * c), by push_cast; exact h3⟩

/-- LC26: A PERIOD OF ℘ LIES IN THE LATTICE. If ℘(z + w) = ℘(z) at points z ≠ 0 arbitrarily close to 0, then w is
a lattice point: z²℘(z) → 1 at the pole, while z²℘(z + w) → 0 when ℘ is analytic at w. -/
theorem period_of_frequently (L : PeriodPair) (w : ℂ)
    (h : Filter.Frequently (fun z : ℂ => L.weierstrassP (z + w) = L.weierstrassP z) (nhdsWithin (0 : ℂ) {0}ᶜ)) :
    w ∈ L.lattice := by
  by_contra hw
  have hA : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := PeriodPair.analyticAt_weierstrassPExcept _ 0
  have hB : AnalyticAt ℂ L.weierstrassP w := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ana_X hw
  have hp : Filter.Tendsto (fun z : ℂ => z ^ 2) (nhds 0) (nhds ((0 : ℂ) ^ 2)) := (continuous_pow 2).tendsto 0
  have hE : Filter.Tendsto (L.weierstrassPExcept 0) (nhds 0) (nhds (L.weierstrassPExcept 0 0)) :=
    hA.continuousAt.tendsto
  have h1 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP z) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 1) := by
    have ht0 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1) (nhds 0)
        (nhds ((0 : ℂ) ^ 2 * L.weierstrassPExcept 0 0 + 1)) := (hp.mul hE).add_const 1
    have e : (0 : ℂ) ^ 2 * L.weierstrassPExcept 0 0 + 1 = 1 := by simp
    rw [e] at ht0
    refine (ht0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := by simpa using hz
    rw [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.expand_X, mul_add, mul_one_div,
      div_self (pow_ne_zero 2 hz')]
  have h2 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP (z + w)) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 0) := by
    have hadd : Filter.Tendsto (fun z : ℂ => z + w) (nhds 0) (nhds w) := by
      have h0 : Filter.Tendsto (fun z : ℂ => z + w) (nhds 0) (nhds (0 + w)) :=
        (continuous_id.add continuous_const).tendsto 0
      rw [zero_add] at h0
      exact h0
    have hcw : Filter.Tendsto (fun z : ℂ => L.weierstrassP (z + w)) (nhds 0) (nhds (L.weierstrassP w)) :=
      hB.continuousAt.tendsto.comp hadd
    have ht0 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP (z + w)) (nhds 0)
        (nhds ((0 : ℂ) ^ 2 * L.weierstrassP w)) := hp.mul hcw
    have e : (0 : ℂ) ^ 2 * L.weierstrassP w = 0 := by simp
    rw [e] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassP z - z ^ 2 * L.weierstrassP (z + w))
      (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (1 - 0)) := h1.sub h2
  have h4 : Filter.Eventually (fun z : ℂ => z ^ 2 * L.weierstrassP z - z ^ 2 * L.weierstrassP (z + w) ≠ 0)
      (nhdsWithin (0 : ℂ) {0}ᶜ) := h3.eventually_ne (by norm_num)
  exact h (h4.mono (fun z hz heq => hz (by rw [heq, sub_self])))

/-- LC26: the same along any family tending to the origin (for instance toward a cusp). -/
theorem period_of_cusp {α : Type*} (l : Filter α) (L : PeriodPair) (w : ℂ) (Φ : α → ℂ)
    (hΦ : Filter.Tendsto Φ l (nhds 0))
    (h : Filter.Frequently (fun t => Φ t ≠ 0 ∧ L.weierstrassP (Φ t + w) = L.weierstrassP (Φ t)) l) :
    w ∈ L.lattice := by
  apply period_of_frequently L w
  rw [frequently_nhdsWithin_iff]
  exact hΦ.frequently (p := fun z : ℂ => L.weierstrassP (z + w) = L.weierstrassP z ∧ z ∈ ({0}ᶜ : Set ℂ))
    (h.mono (fun t ht => ⟨ht.2, Set.mem_compl_singleton_iff.mpr ht.1⟩))

/-- LC26: CUSP FORM OF THE LATTICE COMPARISON. F tends to 0 along l (a primitive vanishing at the cusp), G = F + s
(the move law of the primitive under a loop with symbol s), and the x-coordinate ℘(c·F) takes the same value
at G as at F at points with F ≠ 0 arbitrarily far along l. Then c·s is a lattice point. -/
theorem lattice_of_cusp_invariance {α : Type*} (l : Filter α) (L : PeriodPair) (s c : ℂ) (hc : c ≠ 0)
    (F G : α → ℂ) (hF : Filter.Tendsto F l (nhds 0)) (hG : ∀ t, G t = F t + s)
    (h : Filter.Frequently (fun t => F t ≠ 0 ∧ L.weierstrassP (c * G t) = L.weierstrassP (c * F t)) l) :
    c * s ∈ L.lattice := by
  apply period_of_cusp l L (c * s) (fun t => c * F t)
  · have h0 : Filter.Tendsto (fun t => c * F t) l (nhds (c * 0)) := hF.const_mul c
    rw [mul_zero] at h0
    exact h0
  · refine h.mono (fun t ht => ⟨mul_ne_zero hc ht.1, ?_⟩)
    show L.weierstrassP (c * F t + c * s) = L.weierstrassP (c * F t)
    rw [← mul_add, ← hG t]
    exact ht.2

/-- LC26: POINT FORM OF THE LATTICE COMPARISON. If the points of the curve with parameters z and z + w coincide
(same ℘ and same ℘', both parameters off the lattice), then w is a lattice point. -/
theorem lattice_of_point_pair (L : PeriodPair) (z w : ℂ) (hz : z ∉ L.lattice) (hzw : z + w ∉ L.lattice)
    (e : L.weierstrassP (z + w) = L.weierstrassP z)
    (d : L.derivWeierstrassP (z + w) = L.derivWeierstrassP z) : w ∈ L.lattice := by
  have h := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.cubic_inj hzw hz e d
  rwa [add_sub_cancel_left] at h

/-- LC27: THE PRIMITIVE OF A NEWFORM IS NOT EVENTUALLY ZERO AT THE CUSP. If the library's primitive of 2πi·f
vanished on a half-plane Im z ≥ A, the identity theorem on the upper half-plane would make it vanish everywhere,
so its derivative 2πi·f would vanish, against f ≠ 0. -/
theorem primitive_frequently_ne_zero (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) :
    Filter.Frequently (fun t : UpperHalfPlane =>
      OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t ≠ 0)
      UpperHalfPlane.atImInfty := by
  intro hev
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  have hP := hgl.primitive
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hev
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ
      (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) ∘ UpperHalfPlane.ofComplex)
      {w : ℂ | 0 < w.im} := by
    intro w hw
    have h := hP.deriv ⟨w, hw⟩
    exact h.differentiableAt.differentiableWithinAt
  have hana := hdiff.analyticOnNhd hU
  have hconn : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨z0, hz0im⟩ : ∃ z0 : ℂ, z0.im = max A 0 + 1 := ⟨⟨0, max A 0 + 1⟩, rfl⟩
  have hmA : A ≤ max A 0 := le_max_left A 0
  have hm0 : (0 : ℝ) ≤ max A 0 := le_max_right A 0
  have hz0 : z0 ∈ {w : ℂ | 0 < w.im} := by
    show 0 < z0.im
    rw [hz0im]; linarith
  have hloc : (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) ∘
      UpperHalfPlane.ofComplex) =ᶠ[nhds z0] 0 := by
    have hopen : IsOpen {w : ℂ | max A 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hmem : z0 ∈ {w : ℂ | max A 0 < w.im} := by
      show max A 0 < z0.im
      rw [hz0im]; linarith
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw' : max A 0 < w.im := hw
    have hw0 : 0 < w.im := by linarith
    have hz := hA ⟨w, hw0⟩ (by show A ≤ w.im; linarith)
    show OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ)
      (UpperHalfPlane.ofComplex w) = 0
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw0]
    exact not_not.mp hz
  have hzero := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz0 hloc
  apply OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.ne_zero f
  funext z
  have hd := hP.deriv z
  have hzU : (z : ℂ) ∈ {w : ℂ | 0 < w.im} := z.im_pos
  have hG0 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) ∘
      UpperHalfPlane.ofComplex) =ᶠ[nhds (z : ℂ)] 0 := by
    filter_upwards [hU.mem_nhds hzU] with w hw using hzero hw
  have hd0 : HasDerivAt (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) ∘
      UpperHalfPlane.ofComplex) 0 (z : ℂ) := by
    have hc : HasDerivAt (0 : ℂ → ℂ) (0 : ℂ) (z : ℂ) := hasDerivAt_const (z : ℂ) (0 : ℂ)
    exact hc.congr_of_eventuallyEq hG0
  have heq := hd.unique hd0
  have hτ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  show (f : UpperHalfPlane → ℂ) z = 0
  exact (mul_eq_zero.mp heq).resolve_left hτ

/-- LC27: LATTICE COMPARISON FROM ONE SENTENCE. Let F be the library's primitive of the newform (F' = 2πi·f,
F → 0 at i∞). If the x-coordinate ℘(c·F) of a lattice L is unchanged by one loop δ of Γ0(N), then c·symbol(δ)
is a lattice point of L. Uses: the move law F(δ·t) = F(t) + symbol(δ), the cusp limit, the pole of ℘ at 0, and
that F is not eventually zero at the cusp. -/
theorem lattice_of_x_invariance (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (hc : c ≠ 0) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h : ∀ t : UpperHalfPlane,
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  exact lattice_of_cusp_invariance UpperHalfPlane.atImInfty L _ (c : ℂ) (Rat.cast_ne_zero.mpr hc)
    (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ))
    (fun t => OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t))
    hgl.primitive.infinity (fun t => hgl.period hinv hδ t)
    ((primitive_frequently_ne_zero f).mono (fun t ht => ⟨ht, h t⟩))

/-- LC27: the same from invariance at points with F ≠ 0 arbitrarily high (no use of non-vanishing). -/
theorem lattice_of_x_invariance_high (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (hc : c ≠ 0) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h : Filter.Frequently (fun t : UpperHalfPlane =>
      OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t ≠ 0 ∧
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t))
      UpperHalfPlane.atImInfty) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  exact lattice_of_cusp_invariance UpperHalfPlane.atImInfty L _ (c : ℂ) (Rat.cast_ne_zero.mpr hc)
    (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ))
    (fun t => OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t))
    hgl.primitive.infinity (fun t => hgl.period hinv hδ t) h

/-- LC28: ONE POINT IS ENOUGH. If the curve point with parameter c·F(t0) is unchanged by the loop δ at a single t0
(same ℘ and same ℘', both parameters off the lattice), then c·symbol(δ) is a lattice point. -/
theorem lattice_of_point_invariance (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level) (t0 : UpperHalfPlane)
    (h0 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 ∉ L.lattice)
    (h1 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0) ∉ L.lattice)
    (e : L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0))
    (d : L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0)) =
      L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0)) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  have hp := hgl.period hinv hδ t0
  have h := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.cubic_inj h1 h0 e d
  rw [hp] at h
  have e2 : (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 +
      OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) -
      (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 =
      (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) := by ring
  rwa [e2] at h

/-- LC28: THE x-COORDINATE ALONE AT TWO POINTS. ℘ x = ℘ y only says x ≡ ±y. If the x-coordinate ℘(c·F) is unchanged
by δ at two points t0, t1 whose parameters differ by more than a half-lattice point (2c(F t0 − F t1) ∉ lattice),
the minus sign cannot hold at both, so c·symbol(δ) is a lattice point. -/
theorem lattice_of_two_x (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level) (t0 t1 : UpperHalfPlane)
    (a0 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 ∉ L.lattice)
    (b0 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0) ∉ L.lattice)
    (a1 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1 ∉ L.lattice)
    (b1 : (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t1) ∉ L.lattice)
    (hsep : 2 * (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 -
      OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1) ∉ L.lattice)
    (e0 : L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t0)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0))
    (e1 : L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t1)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1)) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  have p0 := hgl.period hinv hδ t0
  have p1 := hgl.period hinv hδ t1
  rcases (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.X_eq_iff b0 a0).mp e0 with h | h
  · rw [p0] at h
    have e2 : (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 +
        OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) -
        (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 =
        (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) := by ring
    rwa [e2] at h
  · rcases (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.X_eq_iff b1 a1).mp e1 with h' | h'
    · rw [p1] at h'
      have e2 : (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1 +
          OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) -
          (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1 =
          (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) := by ring
      rwa [e2] at h'
    · exfalso
      apply hsep
      rw [p0] at h
      rw [p1] at h'
      have hsub := L.lattice.sub_mem h h'
      have e2 : (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 +
          OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) +
          (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 -
          ((c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1 +
          OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) +
          (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1) =
          2 * (c : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t0 -
          OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t1) := by ring
      rwa [e2] at hsub

/-- LC28: A REAL LATTICE POINT IS ENOUGH. If 2c·r is a (real) lattice point of a lattice whose real points are
ℤ·a, with c a nonzero rational, then r is a rational multiple of a. -/
theorem re_rat_of_real_point (L : PeriodPair) (a : ℝ)
    (hcyc : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * a)
    (r : ℝ) (c : ℚ) (hc : c ≠ 0) (h : ((2 * (c : ℝ) * r : ℝ) : ℂ) ∈ L.lattice) :
    ∃ q : ℚ, r = (q : ℝ) * a := by
  obtain ⟨n, hn⟩ := (hcyc _).mp h
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have h3 : r = (n : ℝ) / (2 * (c : ℝ)) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hc')]
    linear_combination hn
  exact ⟨n / (2 * c), by push_cast; exact h3⟩

/-- LC28: A PERIOD OF ℘' LIES IN THE LATTICE: z³℘'(z) → −2 at the pole, z³℘'(z + w) → 0 off the lattice. -/
theorem period_of_frequently_deriv (L : PeriodPair) (w : ℂ)
    (h : Filter.Frequently (fun z : ℂ => L.derivWeierstrassP (z + w) = L.derivWeierstrassP z)
      (nhdsWithin (0 : ℂ) {0}ᶜ)) :
    w ∈ L.lattice := by
  by_contra hw
  have hA : AnalyticAt ℂ (L.derivWeierstrassPExcept 0) 0 := PeriodPair.analyticAt_derivWeierstrassPExcept _ 0
  have hB : AnalyticAt ℂ L.derivWeierstrassP w := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ana_Y hw
  have hp : Filter.Tendsto (fun z : ℂ => z ^ 3) (nhds 0) (nhds ((0 : ℂ) ^ 3)) := (continuous_pow 3).tendsto 0
  have hE : Filter.Tendsto (L.derivWeierstrassPExcept 0) (nhds 0) (nhds (L.derivWeierstrassPExcept 0 0)) :=
    hA.continuousAt.tendsto
  have h1 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP z) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (-2)) := by
    have ht0 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) (nhds 0)
        (nhds ((0 : ℂ) ^ 3 * L.derivWeierstrassPExcept 0 0 - 2)) := (hp.mul hE).sub_const 2
    have e : (0 : ℂ) ^ 3 * L.derivWeierstrassPExcept 0 0 - 2 = -2 := by simp
    rw [e] at ht0
    refine (ht0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := by simpa using hz
    rw [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.expand_Y, mul_sub, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 3 hz')]
  have h2 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP (z + w)) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 0) := by
    have hadd : Filter.Tendsto (fun z : ℂ => z + w) (nhds 0) (nhds w) := by
      have h0 : Filter.Tendsto (fun z : ℂ => z + w) (nhds 0) (nhds (0 + w)) :=
        (continuous_id.add continuous_const).tendsto 0
      rw [zero_add] at h0
      exact h0
    have hcw : Filter.Tendsto (fun z : ℂ => L.derivWeierstrassP (z + w)) (nhds 0) (nhds (L.derivWeierstrassP w)) :=
      hB.continuousAt.tendsto.comp hadd
    have ht0 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP (z + w)) (nhds 0)
        (nhds ((0 : ℂ) ^ 3 * L.derivWeierstrassP w)) := hp.mul hcw
    have e : (0 : ℂ) ^ 3 * L.derivWeierstrassP w = 0 := by simp
    rw [e] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun z : ℂ => z ^ 3 * L.derivWeierstrassP z - z ^ 3 * L.derivWeierstrassP (z + w))
      (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (-2 - 0)) := h1.sub h2
  have h4 : Filter.Eventually (fun z : ℂ => z ^ 3 * L.derivWeierstrassP z - z ^ 3 * L.derivWeierstrassP (z + w) ≠ 0)
      (nhdsWithin (0 : ℂ) {0}ᶜ) := h3.eventually_ne (by norm_num)
  exact h (h4.mono (fun z hz heq => hz (by rw [heq, sub_self])))

/-- LC28: LATTICE COMPARISON FROM THE y-COORDINATE ALONE. If ℘'(c·F) is unchanged by one Γ0 loop δ on the upper
half-plane, then c·symbol(δ) is a lattice point. -/
theorem lattice_of_y_invariance (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (hc : c ≠ 0) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h : ∀ t : UpperHalfPlane,
      L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t)) =
      L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice := by
  have hgl : OAI.NumberTheory.Transcendence.MixedTate.Modular.Global (2 : ℤ) (f : UpperHalfPlane → ℂ) :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f
  apply period_of_frequently_deriv L
  rw [frequently_nhdsWithin_iff]
  have hF : Filter.Tendsto (fun t : UpperHalfPlane =>
      (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)
      UpperHalfPlane.atImInfty (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : UpperHalfPlane =>
        (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)
        UpperHalfPlane.atImInfty (nhds ((c : ℂ) * 0)) := hgl.primitive.infinity.const_mul (c : ℂ)
    rw [mul_zero] at h0
    exact h0
  refine hF.frequently (p := fun z : ℂ =>
    L.derivWeierstrassP (z + (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) =
      L.derivWeierstrassP z ∧ z ∈ ({0}ᶜ : Set ℂ)) ?_
  refine (primitive_frequently_ne_zero f).mono (fun t ht =>
    ⟨?_, Set.mem_compl_singleton_iff.mpr (mul_ne_zero (Rat.cast_ne_zero.mpr hc) ht)⟩)
  show L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t +
      (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ)) =
    L.derivWeierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t)
  rw [← mul_add, ← hgl.period hinv hδ t]
  exact h t

/-- LC28: x-invariance only NEAR THE CUSP is enough (eventually along Im t → ∞). -/
theorem lattice_of_x_invariance_eventually (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform)
    (hinv : OAI.NumberTheory.Transcendence.MixedTate.Modular.InvAt (2 : ℤ) (CongruenceSubgroup.Gamma0 f.level)
      (f : UpperHalfPlane → ℂ))
    (L : PeriodPair) (c : ℚ) (hc : c ≠ 0) (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h : Filter.Eventually (fun t : UpperHalfPlane =>
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) (δ • t)) =
      L.weierstrassP ((c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.ePrimitive (f : UpperHalfPlane → ℂ) t))
      UpperHalfPlane.atImInfty) :
    (c : ℂ) * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ (f : UpperHalfPlane → ℂ) ∈ L.lattice :=
  lattice_of_x_invariance_high f hinv L c hc δ hδ ((primitive_frequently_ne_zero f).and_eventually h)

/-- LC29: GALOIS-FIXED FORM. If the ratio z / a (a a nonzero real) is fixed by every field automorphism of ℂ,
written without division as g(z)·a = z·g(a), then Re z is a rational multiple of a. -/
theorem re_rat_of_galois_fixed (z : ℂ) (a : ℝ) (ha : a ≠ 0)
    (h : ∀ g : ℂ ≃+* ℂ, g z * (a : ℂ) = z * g (a : ℂ)) : ∃ q : ℚ, z.re = (q : ℝ) * a := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  obtain ⟨q, hq⟩ := OAI.NumberTheory.ShaFiniteness.exists_rat_of_fixed (z := z / (a : ℂ)) (fun g => by
    have hga : g (a : ℂ) ≠ 0 := by
      intro h0
      rw [map_eq_zero_iff g g.injective] at h0
      exact haC h0
    rw [map_div₀, div_eq_div_iff hga haC]
    exact h g)
  have h1 : z = (q : ℂ) * (a : ℂ) := by rw [hq, div_mul_cancel₀ _ haC]
  have e : z = (((q : ℝ) * a : ℝ) : ℂ) := by
    rw [h1]; simp
  exact ⟨q, by rw [e, Complex.ofReal_re]⟩

/-- LC30: THE SCALING LAW IS TRUE FOR EVERY AUTOMORPHISM THAT FIXES THE REALS (the identity and complex
conjugation). If g fixes every real number and g(x) = l·x for one nonzero real x, then l = 1, so g(a) = l·a for
every real a. -/
theorem scale_of_fixes_reals (g : ℂ ≃+* ℂ) (hg : ∀ r : ℝ, g (r : ℂ) = (r : ℂ)) (x : ℝ) (hx : x ≠ 0) (l : ℂ)
    (h : g (x : ℂ) = l * (x : ℂ)) (a : ℝ) : g (a : ℂ) = l * (a : ℂ) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [hg x] at h
  have h2 : l * (x : ℂ) = 1 * (x : ℂ) := by rw [one_mul]; exact h.symm
  have hl : l = 1 := mul_right_cancel₀ hxC h2
  rw [hg a, hl, one_mul]

/-- LC30: INTEGER RELATION. Two nonzero reals with one nontrivial integer linear relation m·x = n·a have a rational
ratio. -/
theorem re_rat_of_int_relation (x a : ℝ) (ha : a ≠ 0) (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0)
    (h : (m : ℝ) * x = (n : ℝ) * a) : ∃ q : ℚ, x = (q : ℝ) * a := by
  have hm : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    have hn0 : (n : ℝ) = 0 := by
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact h1
      · exact absurd h1 ha
    have hmZ : m = 0 := by exact_mod_cast h0
    have hnZ : n = 0 := by exact_mod_cast hn0
    rcases hmn with h2 | h2
    · exact h2 hmZ
    · exact h2 hnZ
  have h3 : x = (n : ℝ) / (m : ℝ) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff hm]
    linear_combination h
  exact ⟨(n : ℚ) / (m : ℚ), by push_cast; exact h3⟩

/-- LC30: COMMON MEASURE. Two reals that are integer multiples of one common unit c (the second nonzero) have a
rational ratio. -/
theorem re_rat_of_common_measure (x a : ℝ) (ha : a ≠ 0) (c : ℝ) (m n : ℤ) (hx : x = (m : ℝ) * c)
    (han : a = (n : ℝ) * c) : ∃ q : ℚ, x = (q : ℝ) * a := by
  have hn : (n : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at han
    exact ha han
  have h3 : x = (m : ℝ) / (n : ℝ) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    rw [hx, han]
    ring
  exact ⟨(m : ℚ) / (n : ℚ), by push_cast; exact h3⟩

/-- LC30: a positive integer multiple of x that is an integer multiple of a gives a rational ratio. -/
theorem re_rat_of_nat_multiple (x a : ℝ) (n : ℕ) (hn : 0 < n) (k : ℤ) (h : (n : ℝ) * x = (k : ℝ) * a) :
    ∃ q : ℚ, x = (q : ℝ) * a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h3 : x = (k : ℝ) / (n : ℝ) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff hn']
    linear_combination h
  exact ⟨(k : ℚ) / (n : ℚ), by push_cast; exact h3⟩

end FullBSDQ.LC

#print axioms FullBSDQ.LC.scale_of_fixes_reals
#print axioms FullBSDQ.LC.re_rat_of_int_relation
#print axioms FullBSDQ.LC.re_rat_of_common_measure
#print axioms FullBSDQ.LC.re_rat_of_nat_multiple

