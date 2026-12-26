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

end FullBSDQ.LC

#print axioms FullBSDQ.LC.ratio_of_lattice

