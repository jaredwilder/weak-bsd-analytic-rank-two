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

end FullBSDQ.LC

#print axioms FullBSDQ.LC.torus_real

