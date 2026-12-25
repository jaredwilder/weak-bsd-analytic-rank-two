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

end FullBSDQ.LC

#print axioms FullBSDQ.LC.branch_length

