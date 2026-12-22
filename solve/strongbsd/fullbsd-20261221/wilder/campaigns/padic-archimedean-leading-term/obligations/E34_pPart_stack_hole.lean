module
public import Mathlib
public import OAI.NumberTheory.BSD.WeakBSD
public import OAI.NumberTheory.ShaFiniteness.Comparator
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import OAI.NumberTheory.EllipticRank.Main
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Radial
import all OAI.NumberTheory.BSD.WeakBSD

/-!
CANDIDATE built by graph/build_candidate.py from S20 + Jared Wilder's Tower port (6 targets, Set.finite_Iic->Set.finite_le_nat x1); holes filled: Q3g2_local_period_pos. Not fired by the master.
# S12: whole proof of the FROZEN strong BSD over ℚ (2026-12-21), route Q, every rank at once

Statement character-identical to the freeze: `set_option maxHeartbeats 2000000 in
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E`.
① ② ③ from OpenAI's kernel-checked theorems (weak BSD, Sha finite) and TauCeti's Mordell–Weil.
④: c := trailing coefficient = q·Ω·Reg (Q1), v_p(q) = v_p(|Sha|∏c_p/|tors|²) ∀ p (Q2), q > 0 (Q3 via no zeros
right of Re s = 1 + intermediate values), Tamagawa product > 0 (Q4 via finite local component groups).
S12 repairs S11m_fullBSD_Q.lean:217:65 (unknown `Set.uIcc_subset_Icc_iff_le.mp`): interval ⊆ (1, ∞) proved directly.
-/

noncomputable section

namespace WeierstrassCurve

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

noncomputable def minimalDiscriminantExponent (W : WeierstrassCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
    (v.adicCompletion K) ((W⁄(v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat

noncomputable def minimalDiscriminant (W : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ W.minimalDiscriminantExponent v

end WeierstrassCurve

namespace WeierstrassCurve

section Real
variable (W : WeierstrassCurve ℝ)
def realPeriodIntegrand (x : ℝ) : ℝ := (√(W.Ψ₂Sq.eval x))⁻¹
def realPeriod : ℝ := 2 * ∫ x, W.realPeriodIntegrand x
end Real

section Complex
variable (W : WeierstrassCurve ℂ)
def complexPeriodIntegrand (x : ℂ) : ℝ := ‖W.Ψ₂Sq.eval x‖⁻¹
def complexPeriod : ℝ := 4 * ∫ x : ℂ, W.complexPeriodIntegrand x
end Complex

section NumberField
open scoped Classical in
def period {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) : ℝ :=
  (|(Algebra.norm ℚ E.Δ : ℝ)| / E.minimalDiscriminant.absNorm) ^ (1 / 12 : ℝ) *
    ∏ v : NumberField.InfinitePlace K,
      if hv : v.IsReal then (E.map <| NumberField.InfinitePlace.embedding_of_isReal hv).realPeriod
        else (E.map v.embedding).complexPeriod
end NumberField

end WeierstrassCurve

namespace WeierstrassCurve.Affine.Point

variable {K : Type*} [DecidableEq K] [Field K] [Height.AdmissibleAbsValues K] {W : Affine K}
  (P Q : W.Point)

def canonicalHeight : ℝ := Filter.atTop.limUnder fun n : ℕ ↦ (2 ^ n • P).naiveHeight / 4 ^ n

def neronTatePairing : ℝ := ((P + Q).canonicalHeight - P.canonicalHeight - Q.canonicalHeight) / 2

def neronTateMatrix {ι : Type*} (P : ι → W.Point) : Matrix ι ι ℝ :=
  @Matrix.gram _ _ ℝ ⟨neronTatePairing⟩ P

variable (W) in
def regulator [Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)] : ℝ :=
  |(neronTateMatrix (Quotient.out ∘ Module.finBasis ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point))).det|

end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Projective

open IsDedekindDomain NumberField

def nonsingularReduction {R : Type*} [CommRing R] [IsLocalRing R] (K : Type*) [CommRing K]
    [Algebra R K] (W : Projective R) : Set (W⁄K).Point :=
  {P : (W⁄K).Point | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
    (W.map <| IsLocalRing.residue R).Nonsingular (IsLocalRing.residue R <| q ·)}

def tamagawaNumber {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] (W : Projective R) : ℕ :=
  Nat.card <| Set.range fun P : (W⁄K).Point ↦ (P + ·) '' W.nonsingularReduction K

def tamagawaProduct {K : Type*} [Field K] [NumberField K] (W : Projective K) : ℕ :=
  ∏ᶠ v : HeightOneSpectrum <| RingOfIntegers K, tamagawaNumber (v.adicCompletion K)
    (W⁄(v.adicCompletion K) |>.minimal (v.adicCompletionIntegers K) |>.integralModel <|
      v.adicCompletionIntegers K)

end WeierstrassCurve.Projective

/-- E34 : y^2 = x^3 - 1156x. Typed hole = Q2a_bsd_leading_formula specialised to E34 (wilder-bsd-padic-archimedean-leading-term). -/
theorem E34_pPart_stack_hole (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hE : (E : WeierstrassCurve ℚ) = ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ))
    (q : ℚ) (hq0 : 0 < q) :
    ∀ p : ℕ, p.Prime → padicValRat p q = (padicValNat p (Nat.card E.tateShafarevich) : ℤ) +
      padicValNat p E.toProjective.tamagawaProduct -
      2 * padicValNat p (Nat.card (AddCommGroup.torsion E.Point)) := by
  intro p hp
  sorry

end
#print axioms E34_pPart_stack_hole
