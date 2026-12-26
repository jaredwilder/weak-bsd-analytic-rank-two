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

end FullBSDQ.LC

#print axioms FullBSDQ.LC.real_periods_cyclic

