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

end FullBSDQ.LC

#print axioms FullBSDQ.LC.conj_pair_exists

