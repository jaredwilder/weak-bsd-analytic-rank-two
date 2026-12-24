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

/- Tower port pack, generated by graph/tower_port.py from Jared Wilder's vaulted Tower (kernel-checked
   2026-12-11, standard axioms). Targets: abs_LFunction_le_sq, minimalDiscriminant_ne_bot, disc_factor_pos, realPeriod_pos, realPeriodIntegrand_integrable, regulator_ne_zero. Closure: 42 declarations. -/
open WeierstrassCurve HasseWeil
namespace FullBSDTower

instance mordellWeilProved {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)
    [E.IsElliptic] : Module.Finite ℤ E.Point :=
  Module.Finite.iff_addGroup_fg.mpr Affine.fg_point_of_numberField
namespace NumberField
variable {K : Type*} [Field K] [_root_.NumberField K] [DecidableEq K] (E : Affine K)
end NumberField
theorem residueField_finite (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    Finite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) := by
  have hhom : ∃ q : ℕ, ∃ _ : Fact q.Prime,
      Nonempty (Valued.integer (P.adicCompletion ℚ) ≃ₜ ℤ_[q]) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv P : ℕ), ⟨(Rat.HeightOneSpectrum.primesEquiv P).2⟩,
      ⟨(Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv P).toHomeomorph⟩⟩
  obtain ⟨q, hq, ⟨φ⟩⟩ := hhom
  have hcpt : CompactSpace (Valued.integer (P.adicCompletion ℚ)) := φ.symm.compactSpace
  exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mp
    hcpt).2.2

theorem residueField_card_isPrimePow
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    IsPrimePow (Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))) := by
  haveI := residueField_finite P
  haveI := Fintype.ofFinite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card _

theorem localEulerFactor_isMultiplicative (W : WeierstrassCurve ℚ)
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    (W.baseChange (P.adicCompletion ℚ)).localEulerFactor (P.adicCompletionIntegers ℚ)
      |>.IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
  · exact residueField_card_isPrimePow P
  · unfold WeierstrassCurve.localPowerSeries
    rw [PowerSeries.constantCoeff_invOfUnit]
    simp

theorem LFunction_isMultiplicative (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  -- the ℚ-algebra structure on a field is unique, so Tower's toRatAlgebra factors are the pin's factors
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    (fun P => by convert localEulerFactor_isMultiplicative W P using 4; all_goals exact Subsingleton.elim _ _)

theorem LFunction_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 :=
  (LFunction_isMultiplicative W).map_one

theorem coeff_one_inv (φ : PowerSeries ℤ) :
    PowerSeries.coeff 1 (PowerSeries.invOfUnit φ 1) = - PowerSeries.coeff 1 φ := by
  rw [PowerSeries.coeff_invOfUnit]
  simp [Finset.Nat.antidiagonal_succ, PowerSeries.constantCoeff_invOfUnit]

/-- OM24: a minimal model has good reduction as soon as SOME integral model of it (a variable change j)
has a unit discriminant: minimality says no integral model beats the minimal valuation, and every integral
valuation is at most 1, so the minimal valuation of the discriminant is exactly 1. -/
theorem good_of_unit_model {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [hW : W.IsMinimal R]
    (j : WeierstrassCurve.VariableChange K) (hj : WeierstrassCurve.IsIntegral R (j • W))
    (hv : ((WeierstrassCurve.valuation_Δ_aux R (j • W)) : WithZero (Multiplicative ℤ)) = 1) :
    W.HasGoodReduction R := by
  have hM := hW.val_Δ_maximal
  have hle : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W) ≤
      WeierstrassCurve.valuation_Δ_aux R (j • W) := by
    show ((WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W)) :
      WithZero (Multiplicative ℤ)) ≤ _
    rw [hv]; exact (WeierstrassCurve.valuation_Δ_aux R _).2
  have hge := hM.2 hj hle
  have hge' : (1 : WithZero (Multiplicative ℤ)) ≤ WeierstrassCurve.valuation_Δ_aux R W := by
    have h := (show ((WeierstrassCurve.valuation_Δ_aux R (j • W)) : WithZero (Multiplicative ℤ)) ≤
      WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W) from hge)
    rwa [hv, one_smul] at h
  have hW1 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W
  have hle1 := (WeierstrassCurve.valuation_Δ_aux R W).2
  rw [hW1] at hle1 hge'
  exact { toIsMinimal := hW, goodReduction := le_antisymm hle1 hge' }

theorem abs_local_ap_le (W : WeierstrassCurve ℚ)
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    |((PowerSeries.coeff 1 ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
        (P.adicCompletionIntegers ℚ)) : ℤ) : ℝ)| ≤
      (Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) : ℝ) := by
  have hK : Finite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) := residueField_finite P
  have hq2 : 2 ≤ Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) :=
    (residueField_card_isPrimePow P).two_le
  unfold WeierstrassCurve.localPowerSeries
  rw [coeff_one_inv]
  unfold WeierstrassCurve.localPolynomial
  generalize hq : Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) = q at hq2 ⊢
  have hp2 : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  split_ifs with hgood hsplit hmult
  · have hX2 : PowerSeries.coeff 1 ((q : PowerSeries ℤ) * PowerSeries.X ^ 2) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
    have hX2' : PowerSeries.coeff 1 ((((q : ℕ) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 2) = 0 := by
      rw [← map_intCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
    simp [hX2, hX2']
    let W' := (((W.baseChange (P.adicCompletion ℚ)).minimal
      (P.adicCompletionIntegers ℚ)).reduction (P.adicCompletionIntegers ℚ)).toAffine
    have hfin : Finite W'.Point := by
      refine Finite.of_injective
        (β := Option (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) ×
          IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)))
        (fun Q => match Q with
          | .zero => none
          | .some (x := x) (y := y) _ => some (x, y)) ?_
      intro a b h
      cases a <;> cases b <;> simp_all
    have hpos : 1 ≤ Nat.card W'.Point :=
      Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨0⟩, hfin⟩)
    have hpos' : (1 : ℝ) ≤ (Nat.card W'.Point : ℝ) := by exact_mod_cast hpos
    simp only [PowerSeries.coeff_mul_X_pow', show ¬ (2 ≤ 1) by omega, if_false,
      Int.cast_zero, neg_zero, zero_add]
    rw [abs_le]
    constructor
    · have hle : Nat.card W'.Point ≤ 2 * q + 1 := by
        classical
        have hinj : Nat.card W'.Point ≤ 1 + Nat.card
            {xy : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) ×
              IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) //
              W'.Equation xy.1 xy.2} := by
          rw [add_comm, ← Finite.card_option]
          exact Nat.card_le_card_of_injective
            (fun Q => match Q with
              | .zero => none
              | .some (x := x) (y := y) h => some ⟨(x, y), h.1⟩)
            (by intro a b h; cases a <;> cases b <;> simp_all)
        have haff : Nat.card
            {xy : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) ×
              IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) //
              W'.Equation xy.1 xy.2} ≤ 2 * q := by
          haveI := Fintype.ofFinite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))
          have hfib : ∀ x : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ),
              (Finset.univ.filter (fun y => W'.Equation x y)).card ≤ 2 := by
            intro x
            let f : Polynomial (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) :=
              Polynomial.X ^ 2 + Polynomial.C (W'.a₁ * x + W'.a₃) * Polynomial.X -
                Polynomial.C (x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆)
            have hc2 : f.coeff 2 = 1 := by
              simp only [f]
              rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
                Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
              norm_num
            have hf0 : f ≠ 0 := by
              intro h; rw [h, Polynomial.coeff_zero] at hc2; exact zero_ne_one hc2
            have hdeg : f.natDegree ≤ 2 := by
              simp only [f]; compute_degree
            calc (Finset.univ.filter (fun y => W'.Equation x y)).card
                ≤ f.roots.toFinset.card := by
                  apply Finset.card_le_card
                  intro y hy
                  rw [Finset.mem_filter] at hy
                  rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def]
                  have he := (WeierstrassCurve.Affine.equation_iff x y).mp hy.2
                  simp only [f, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
                    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
                  linear_combination he
              _ ≤ f.roots.card := Multiset.toFinset_card_le _
              _ ≤ f.natDegree := Polynomial.card_roots' f
              _ ≤ 2 := hdeg
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
            Fintype.sum_prod_type]
          calc ∑ x, ∑ y, (if W'.Equation x y then 1 else 0)
              ≤ ∑ _x : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ), 2 :=
                Finset.sum_le_sum fun x _ => by
                  rw [← Finset.card_filter]; exact hfib x
            _ = 2 * q := by
              rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hq,
                smul_eq_mul, mul_comm]
        omega
      have hle' : (Nat.card W'.Point : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast hle
      linarith
    · linarith
  · simp <;> first | linarith | omega
  · simp <;> first | linarith | omega
  · simp <;> first | linarith | omega

theorem prime_power_growth (a : ℤ) (p : ℕ) (hp : 2 ≤ p) (ha : |(a : ℝ)| ≤ p) (c : ℕ → ℤ)
    (h0 : c 0 = 1) (h1 : c 1 = a)
    (hrec : ∀ j, ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ c (j + 2) = a * c (j + 1) - ε * p * c j) :
    ∀ j, |(c j : ℝ)| ≤ (2 : ℝ) ^ j * (p : ℝ) ^ j := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
    rcases j with _ | _ | j
    · simp [h0]
    · rw [h1]
      have : (2 : ℝ) ^ (0 + 1) * (p : ℝ) ^ (0 + 1) = 2 * p := by ring
      rw [this]; linarith
    · obtain ⟨ε, hε, hA⟩ := hrec j
      have hB := ihj (j + 1) (by omega)
      have hC := ihj j (by omega)
      rw [hA]
      push_cast
      have hε' : |(ε : ℝ)| ≤ 1 := by rcases hε with h | h <;> simp [h]
      set X : ℝ := (2 : ℝ) ^ j * (p : ℝ) ^ j with hX
      have hX0 : 0 ≤ X := by positivity
      have hB' : |(c (j + 1) : ℝ)| ≤ 2 * p * X := by
        calc _ ≤ (2 : ℝ) ^ (j + 1) * (p : ℝ) ^ (j + 1) := hB
          _ = 2 * p * X := by rw [hX]; ring
      calc |(a : ℝ) * (c (j + 1) : ℝ) - (ε : ℝ) * (p : ℝ) * (c j : ℝ)|
          ≤ |(a : ℝ)| * |(c (j + 1) : ℝ)| + |(ε : ℝ)| * p * |(c j : ℝ)| := by
            refine (abs_sub _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        _ ≤ p * (2 * p * X) + 1 * p * X := by gcongr
        _ ≤ 4 * p ^ 2 * X := by
            nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ p) hX0)
              (by linarith : (0:ℝ) ≤ 2 * p - 1)]
        _ = (2 : ℝ) ^ (j + 1 + 1) * (p : ℝ) ^ (j + 1 + 1) := by rw [hX]; ring

theorem two_pow_mul_le_sq (p k : ℕ) (hp : 2 ≤ p) :
    (2 : ℝ) ^ k * (p : ℝ) ^ k ≤ ((p : ℝ) ^ k) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h2p : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := by gcongr
  nlinarith [pow_pos (show (0:ℝ) < p by linarith) k]

theorem residueField_card_eq
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv P : ℕ) := by
  haveI : Fact (Rat.HeightOneSpectrum.primesEquiv P : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv P).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv P).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

theorem residueField_card_symm (p : Nat.Primes) :
    Nat.card (IsLocalRing.ResidueField (((Rat.HeightOneSpectrum.primesEquiv
      (R := _root_.NumberField.RingOfIntegers ℚ)).symm p).adicCompletionIntegers ℚ)) = p := by
  rw [residueField_card_eq]; simp

theorem conv_prime_pow (F G : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (hG1 : G 1 = 1)
    (hG : ∀ n, p ∣ n → G n = 0) (k : ℕ) : (F * G) (p ^ k) = F (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (p ^ k, 1)]
  · simp [hG1]
  · rintro ⟨d, e⟩ hx hne
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have he : e ∣ p ^ k := Dvd.intro_left d hx.1
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp he
    rcases j with _ | j
    · exfalso; apply hne
      simp only [pow_zero, mul_one] at hx
      simp [hx.1]
    · rw [hG _ (dvd_pow_self p (Nat.succ_ne_zero j)), mul_zero]
  · intro h; exfalso; apply h
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one _, pow_ne_zero _ hp.ne_zero⟩

theorem prod_vanish {ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → ArithmeticFunction ℤ)
    {p : ℕ} (hp : p.Prime) (h1 : ∀ i ∈ t, f i 1 = 1) (h0 : ∀ i ∈ t, ∀ n, p ∣ n → f i n = 0) :
    (∏ i ∈ t, f i) 1 = 1 ∧ ∀ n, p ∣ n → (∏ i ∈ t, f i) n = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun n hn => ?_⟩
    simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
    rw [if_neg]
    rintro rfl
    exact hp.one_lt.ne' (Nat.dvd_one.mp hn)
  | insert i t hi ih =>
    obtain ⟨ih1, ih0⟩ := ih (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi]
    refine ⟨?_, fun n hn => ?_⟩
    · rw [ArithmeticFunction.mul_apply]
      simp [ih1, h1 i (Finset.mem_insert_self i t)]
    · rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Nat.mem_divisorsAntidiagonal] at hx
      rcases (Nat.Prime.dvd_mul hp).mp (hx.1 ▸ hn) with hd | hd
      · rw [h0 i (Finset.mem_insert_self i t) _ hd, zero_mul]
      · rw [ih0 _ hd, mul_zero]

theorem ofPowerSeries_vanish {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (f : PowerSeries ℤ) (n : ℕ) (hn : p ∣ n) : ArithmeticFunction.ofPowerSeries q f n = 0 := by
  rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt]
  by_cases h : ∃ m, q ^ m = n
  · obtain ⟨m, rfl⟩ := h
    exfalso
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hn)).symm
  · rw [Function.extend_apply' _ _ _ h]
    rfl

/-- **The p^k-th coefficient of the L-function is the k-th coefficient of the local series at
the prime over p.** -/
theorem LFunction_prime_pow (W : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    W.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((W.baseChange (((Rat.HeightOneSpectrum.primesEquiv
          (R := _root_.NumberField.RingOfIntegers ℚ)).symm p).adicCompletion ℚ)).localPowerSeries
        (((Rat.HeightOneSpectrum.primesEquiv
          (R := _root_.NumberField.RingOfIntegers ℚ)).symm p).adicCompletionIntegers ℚ)) := by
  classical
  set P := (Rat.HeightOneSpectrum.primesEquiv (R := _root_.NumberField.RingOfIntegers ℚ)).symm p
    with hPdef
  let q : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ) → ℕ :=
    fun P => Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))
  let f : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ) → PowerSeries ℤ :=
    fun P => (W.baseChange (P.adicCompletion ℚ)).localPowerSeries (P.adicCompletionIntegers ℚ)
  have hqi : ∀ i, q i = (Rat.HeightOneSpectrum.primesEquiv i : ℕ) := fun i => residueField_card_eq i
  haveI : Northcott q := ⟨fun b => by
    have hs : {a | q a ≤ b} = (Rat.HeightOneSpectrum.primesEquiv) ⁻¹'
        (Subtype.val ⁻¹' (Set.Iic b) : Set Nat.Primes) := by
      ext a; rw [Set.mem_setOf_eq, hqi a]; exact Iff.rfl
    rw [hs]
    exact Set.Finite.preimage (Equiv.injective _).injOn
      (Set.Finite.preimage Subtype.val_injective.injOn (Set.finite_le_nat b))⟩
  have hconst : ∀ i, (f i).constantCoeff = 1 := fun i => by
    simp only [f]
    unfold WeierstrassCurve.localPowerSeries
    rw [PowerSeries.constantCoeff_invOfUnit]
    simp
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f hconst ((p : ℕ) ^ k)
  obtain ⟨s, hs, hPs⟩ := (hev.and (Filter.eventually_ge_atTop {P})).exists
  have hL : W.LFunction ((p : ℕ) ^ k) = ArithmeticFunction.eulerProduct
      (fun i => ArithmeticFunction.ofPowerSeries (q i) (f i)) ((p : ℕ) ^ k) := by
    unfold WeierstrassCurve.LFunction
    congr! with x
    all_goals first
    | rfl
    | exact Subsingleton.elim _ _
    | (unfold WeierstrassCurve.localEulerFactor; congr! <;> exact Subsingleton.elim _ _)
  rw [hL, ← hs, ← Finset.mul_prod_erase s _ (Finset.singleton_subset_iff.mp hPs)]
  obtain ⟨hG1, hG0⟩ := prod_vanish (s.erase P)
    (fun i => ArithmeticFunction.ofPowerSeries (q i) (f i)) p.2
    (fun i _ => by simp [ArithmeticFunction.ofPowerSeries_apply_one, hconst])
    (fun i hi n hn => by
      rw [hqi i]
      refine ofPowerSeries_vanish (Rat.HeightOneSpectrum.primesEquiv i).2 p.2 ?_ (f i) n hn
      intro h
      apply (Finset.mem_erase.mp hi).1
      rw [hPdef, Equiv.eq_symm_apply]
      exact Subtype.ext h)
  rw [conv_prime_pow _ _ p.2 hG1 hG0]
  show ArithmeticFunction.ofPowerSeries (q P) (f P) ((p : ℕ) ^ k) = _
  have hP : (Rat.HeightOneSpectrum.primesEquiv P : ℕ) = p := by simp [hPdef]
  rw [hqi P, hP]
  exact ArithmeticFunction.ofPowerSeries_apply_pow p.2.one_lt _ k

theorem invOfUnit_recurrence (φ : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff φ = 1)
    (h3 : ∀ n, 3 ≤ n → PowerSeries.coeff n φ = 0) (k : ℕ) :
    PowerSeries.coeff (k + 2) (PowerSeries.invOfUnit φ 1) =
      - PowerSeries.coeff 1 φ * PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit φ 1)
      - PowerSeries.coeff 2 φ * PowerSeries.coeff k (PowerSeries.invOfUnit φ 1) := by
  have h := congrArg (PowerSeries.coeff (k + 2)) (PowerSeries.mul_invOfUnit φ 1 (by simp [h0]))
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at h
  rw [Finset.sum_eq_zero (fun i _ => by rw [h3 (i + 1 + 1 + 1) (by omega), zero_mul])] at h
  have hc0 : PowerSeries.coeff 0 φ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  have e1 : k + 2 - (0 + 1 + 1) = k := by omega
  have e2 : k + 2 - (0 + 1) = k + 1 := by omega
  have e3 : k + 2 - 0 = k + 2 := by omega
  simp only [e1, e2, e3, zero_add, hc0, one_mul] at h
  linear_combination h

theorem local_recurrence (W : WeierstrassCurve ℚ)
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) (k : ℕ) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
      PowerSeries.coeff (k + 2) ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
          (P.adicCompletionIntegers ℚ)) =
        PowerSeries.coeff 1 ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
          (P.adicCompletionIntegers ℚ)) *
        PowerSeries.coeff (k + 1) ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
          (P.adicCompletionIntegers ℚ)) -
        ε * (Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) : ℤ) *
        PowerSeries.coeff k ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
          (P.adicCompletionIntegers ℚ)) := by
  unfold WeierstrassCurve.localPowerSeries
  have hpoly0 : PowerSeries.constantCoeff
      ((W.baseChange (P.adicCompletion ℚ)).localPolynomial (P.adicCompletionIntegers ℚ) :
        PowerSeries ℤ) = 1 := by
    unfold WeierstrassCurve.localPolynomial
    split_ifs <;> simp
  have hpoly3 : ∀ n, 3 ≤ n → PowerSeries.coeff n
      ((W.baseChange (P.adicCompletion ℚ)).localPolynomial (P.adicCompletionIntegers ℚ) :
        PowerSeries ℤ) = 0 := by
    intro n hn
    have n0 : n ≠ 0 := by omega
    have n1 : n ≠ 1 := by omega
    have n2 : n ≠ 2 := by omega
    rw [Polynomial.coeff_coe]
    unfold WeierstrassCurve.localPolynomial
    split_ifs
    · rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      simp [n0, n1, n2, n1.symm, n2.symm]
    all_goals simp [Polynomial.coeff_one, Polynomial.coeff_X, n0, n1, n2, n1.symm, n2.symm]
  rw [invOfUnit_recurrence _ hpoly0 hpoly3 k, coeff_one_inv]
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe]
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · refine ⟨1, Or.inr rfl, ?_⟩
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · refine ⟨0, Or.inl rfl, ?_⟩
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · refine ⟨0, Or.inl rfl, ?_⟩
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · refine ⟨0, Or.inl rfl, ?_⟩
    simp [Polynomial.coeff_one]

theorem abs_LFunction_prime_pow_le (W : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    |(W.LFunction ((p : ℕ) ^ k) : ℝ)| ≤ (2 : ℝ) ^ k * (p : ℝ) ^ k := by
  set P := (Rat.HeightOneSpectrum.primesEquiv (R := _root_.NumberField.RingOfIntegers ℚ)).symm p
    with hPdef
  set c : ℕ → ℤ := fun j => PowerSeries.coeff j
    ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries (P.adicCompletionIntegers ℚ)) with hcdef
  have hc : ∀ j, W.LFunction ((p : ℕ) ^ j) = c j := fun j => LFunction_prime_pow W p j
  rw [hc]
  have hcard := residueField_card_symm p
  refine prime_power_growth (c 1) p p.2.two_le ?_ c ?_ rfl ?_ k
  · have h := abs_local_ap_le W P
    rw [hcard] at h
    exact h
  · simp only [hcdef]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold WeierstrassCurve.localPowerSeries
    rw [PowerSeries.constantCoeff_invOfUnit]
    simp
  · intro j
    obtain ⟨ε, hε, h⟩ := local_recurrence W P j
    rw [hcard] at h
    exact ⟨ε, hε, h⟩

theorem abs_LFunction_le_sq (W : WeierstrassCurve ℚ) (n : ℕ) :
    |(W.LFunction n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => simp [LFunction_one]
  | prime_pow_mul a p k hp hk ha ih =>
    rw [(LFunction_isMultiplicative W).map_mul_of_coprime
      (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk))]
    push_cast
    rw [abs_mul, mul_pow]
    have h1 := abs_LFunction_prime_pow_le W ⟨p, hp⟩ k
    have h2 := two_pow_mul_le_sq p k hp.two_le
    exact mul_le_mul (h1.trans h2) ih (abs_nonneg _) (by positivity)

/-- Tower's Mordell–Weil naive height: the log-height of the x-coordinate (Mathlib's naiveHeight_eq_logHeight₁). -/
noncomputable def _root_.WeierstrassCurve.Affine.Point.mwNaiveHeight {W : WeierstrassCurve.Affine ℚ}
    (P : W.Point) : ℝ := Height.logHeight₁ (P.xRep 0)

section Heights
open Filter Topology
variable (E : Affine ℚ) [E.IsElliptic]
theorem naiveHeight_eq_mw (P : E.Point) : P.naiveHeight = P.mwNaiveHeight :=
  Affine.Point.naiveHeight_eq_logHeight₁

theorem naiveHeight_zero : (0 : E.Point).naiveHeight = 0 := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  simp [Affine.Point.xRep]

theorem naive_parallelogram : ∃ C, ∀ P Q : E.Point,
    |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := Affine.approx_parallelogram_law E
  exact ⟨C, fun P Q => by simpa only [naiveHeight_eq_mw] using hC P Q⟩

theorem dup_bound : ∃ C, 0 ≤ C ∧ ∀ P : E.Point, |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := naive_parallelogram E
  refine ⟨C, (abs_nonneg _).trans (hC 0 0), fun P => ?_⟩
  have h := hC P P
  rw [sub_self, naiveHeight_zero, ← two_nsmul] at h
  have e : (2 • P).naiveHeight + 0 - 2 * (P.naiveHeight + P.naiveHeight) =
      (2 • P).naiveHeight - 4 * P.naiveHeight := by ring
  rwa [e] at h

theorem tate_step (C : ℝ) (hC : ∀ P : E.Point, |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ C)
    (P : E.Point) (n : ℕ) :
    dist ((2 ^ n • P).naiveHeight / 4 ^ n) ((2 ^ (n + 1) • P).naiveHeight / 4 ^ (n + 1)) ≤
      C / 4 * (1 / 4) ^ n := by
  have hX := hC (2 ^ n • P)
  rw [pow_succ', mul_smul, Real.dist_eq]
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have e : (2 ^ n • P).naiveHeight / 4 ^ n - (2 • 2 ^ n • P).naiveHeight / 4 ^ (n + 1) =
      -((2 • 2 ^ n • P).naiveHeight - 4 * (2 ^ n • P).naiveHeight) / (4 * 4 ^ n) := by
    rw [pow_succ]; field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * 4 ^ n)]
  calc |(2 • 2 ^ n • P).naiveHeight - 4 * (2 ^ n • P).naiveHeight| / (4 * 4 ^ n)
      ≤ C / (4 * 4 ^ n) := by gcongr
    _ = C / 4 * (1 / 4) ^ n := by rw [one_div_pow]; field_simp

/-- **Tate's limit**: h(2ⁿP)/4ⁿ converges to `canonicalHeight P`, which is within C/3 of h(P). -/
theorem canonical_spec : ∃ C, ∀ P : E.Point,
    Tendsto (fun n : ℕ => (2 ^ n • P).naiveHeight / 4 ^ n) atTop (𝓝 P.canonicalHeight) ∧
      |P.canonicalHeight - P.naiveHeight| ≤ C / 3 := by
  obtain ⟨C, hC0, hC⟩ := dup_bound E
  refine ⟨C, fun P => ?_⟩
  have hstep := tate_step E C hC P
  have hcauchy : CauchySeq (fun n : ℕ => (2 ^ n • P).naiveHeight / 4 ^ n) :=
    cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num) hstep
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcan : P.canonicalHeight = L := by
    unfold Affine.Point.canonicalHeight
    exact hL.limUnder_eq
  refine ⟨hcan ▸ hL, ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (C / 4) (by norm_num) hstep hL
  rw [hcan]
  simp only [pow_zero, one_smul, div_one, Real.dist_eq] at hd
  rw [abs_sub_comm]
  calc |P.naiveHeight - L| ≤ C / 4 / (1 - 1 / 4) := hd
    _ = C / 3 := by norm_num; ring

theorem canonical_parallelogram (P Q : E.Point) :
    (P + Q).canonicalHeight + (P - Q).canonicalHeight =
      2 * P.canonicalHeight + 2 * Q.canonicalHeight := by
  obtain ⟨C, hC⟩ := canonical_spec E
  obtain ⟨D, hD⟩ := naive_parallelogram E
  let a : E.Point → ℕ → ℝ := fun R n => (2 ^ n • R).naiveHeight / 4 ^ n
  have hlim : Tendsto (fun n => a (P + Q) n + a (P - Q) n - 2 * (a P n + a Q n)) atTop
      (𝓝 ((P + Q).canonicalHeight + (P - Q).canonicalHeight -
        2 * (P.canonicalHeight + Q.canonicalHeight))) :=
    (((hC (P + Q)).1.add (hC (P - Q)).1).sub (((hC P).1.add (hC Q).1).const_mul 2))
  have hzero : Tendsto (fun n => a (P + Q) n + a (P - Q) n - 2 * (a P n + a Q n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => D * (1 / 4) ^ n) (fun n => ?_) ?_
    · have h := hD (2 ^ n • P) (2 ^ n • Q)
      have e : a (P + Q) n + a (P - Q) n - 2 * (a P n + a Q n) =
          ((2 ^ n • P + 2 ^ n • Q).naiveHeight + (2 ^ n • P - 2 ^ n • Q).naiveHeight -
            2 * ((2 ^ n • P).naiveHeight + (2 ^ n • Q).naiveHeight)) / 4 ^ n := by
        simp only [a, nsmul_add, nsmul_sub]; ring
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n), one_div_pow,
        mul_one_div]
      gcongr
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 4)
        (by norm_num)).const_mul D
  have := tendsto_nhds_unique hlim hzero
  linarith

theorem canonicalHeight_zero : (0 : E.Point).canonicalHeight = 0 := by
  have h := canonical_parallelogram E 0 0
  simp only [add_zero, sub_zero] at h
  linarith

theorem canonicalHeight_nsmul (P : E.Point) (n : ℕ) :
    (n • P).canonicalHeight = (n : ℝ) ^ 2 * P.canonicalHeight := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [canonicalHeight_zero]
    · simp
    · have h := canonical_parallelogram E ((n + 1) • P) P
      rw [← succ_nsmul, show (n + 1) • P - P = n • P by rw [succ_nsmul, add_sub_cancel_right],
        ih (n + 1) (by omega)] at h
      rw [ih n (by omega)] at h
      push_cast at h ⊢
      linarith

/-- ĥ(P) = 0 ⇒ P is torsion (Northcott). -/
theorem canonical_three (x y z : E.Point) :
    (x + y + z).canonicalHeight + x.canonicalHeight + y.canonicalHeight + z.canonicalHeight =
      (x + y).canonicalHeight + (x + z).canonicalHeight + (y + z).canonicalHeight := by
  have h0 := canonical_parallelogram E (x + y) z
  have h1 := canonical_parallelogram E (x + z) y
  have h2 := canonical_parallelogram E (y + z) x
  have h3 := canonical_parallelogram E x (y - z)
  have h4 := canonical_parallelogram E y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at h1
  rw [show y + z + x = x + y + z by abel] at h2
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at h3
  linarith

/-- The Néron–Tate pairing is additive in its first argument. -/
theorem neronTate_add_left (x x' y : E.Point) :
    (x + x').neronTatePairing y = x.neronTatePairing y + x'.neronTatePairing y := by
  unfold Affine.Point.neronTatePairing
  have h := canonical_three E x x' y
  linarith

theorem neronTate_comm (x y : E.Point) : x.neronTatePairing y = y.neronTatePairing x := by
  unfold Affine.Point.neronTatePairing
  rw [add_comm x y]; ring

theorem neronTate_self (x : E.Point) : x.neronTatePairing x = x.canonicalHeight := by
  unfold Affine.Point.neronTatePairing
  rw [← two_nsmul, canonicalHeight_nsmul]
  push_cast; ring

open Matrix
theorem neronTate_sum_left {ι : Type*} [Fintype ι] (y : E.Point) (x : ι → E.Point) (v : ι → ℤ) :
    (∑ i, v i • x i).neronTatePairing y = ∑ i, (v i : ℝ) * (x i).neronTatePairing y := by
  let L : E.Point →+ ℝ :=
    AddMonoidHom.mk' (fun z => z.neronTatePairing y) (fun a c => neronTate_add_left E a c y)
  have hL : ∀ z, z.neronTatePairing y = L z := fun _ => rfl
  simp only [hL, map_sum, map_zsmul, zsmul_eq_mul]

/-- ĥ(Σ vᵢPᵢ) = vᵀ G v for integer v, G the Néron–Tate Gram matrix. -/
theorem canonical_lincomb {ι : Type*} [Fintype ι] (P : ι → E.Point) (v : ι → ℤ) :
    (∑ i, v i • P i).canonicalHeight =
      (fun i => (v i : ℝ)) ⬝ᵥ (Affine.Point.neronTateMatrix P *ᵥ fun i => (v i : ℝ)) := by
  rw [← neronTate_self, neronTate_sum_left]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neronTate_comm, neronTate_sum_left]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neronTate_comm, mul_comm]
  rfl

theorem quad_shift {n : Type*} [Fintype n] (G : Matrix n n ℝ) (hG : Gᵀ = G) (w : n → ℝ)
    (hw : G *ᵥ w = 0) (e : n → ℝ) (t : ℝ) :
    (e + t • w) ⬝ᵥ (G *ᵥ (e + t • w)) = e ⬝ᵥ (G *ᵥ e) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw, smul_zero, add_zero, add_dotProduct,
    smul_dotProduct]
  have h0 : w ⬝ᵥ (G *ᵥ e) = 0 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hG, hw, zero_dotProduct]
  rw [h0, smul_zero, add_zero]

theorem quad_bound {n : Type*} [Fintype n] (G : Matrix n n ℝ) (e : n → ℝ) (he : ∀ i, |e i| ≤ 1) :
    |e ⬝ᵥ (G *ᵥ e)| ≤ ∑ i, ∑ j, |G i j| := by
  simp only [dotProduct, Matrix.mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have hrow : |∑ j, G i j * e j| ≤ ∑ j, |G i j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (he j))
  calc |e i| * |∑ j, G i j * e j| ≤ 1 * ∑ j, |G i j| :=
        mul_le_mul (he i) hrow (abs_nonneg _) zero_le_one
    _ = ∑ j, |G i j| := one_mul _

/-- **The regulator of every elliptic curve over ℚ is nonzero.** If the Néron–Tate Gram matrix of a
basis of E(ℚ)/torsion had a null vector w, the lattice points Σ round(t·wᵢ)Pᵢ would have bounded
canonical height for every t, hence (Northcott) finitely many of them, contradicting that they are
distinct for t spaced by 2/|w_{i₀}|. -/
theorem regulator_ne_zero : Affine.Point.regulator E ≠ 0 := by
  classical
  obtain ⟨C, hC⟩ := canonical_spec E
  unfold Affine.Point.regulator
  rw [ne_eq, abs_eq_zero]
  intro hdet
  set b := Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) with hb
  set P : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → E.Point :=
    Quotient.out ∘ b with hP
  set G := Affine.Point.neronTateMatrix P with hGdef
  obtain ⟨w, hw0, hGw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hGsym : Gᵀ = G := by
    ext i j
    show (P j).neronTatePairing (P i) = (P i).neronTatePairing (P j)
    exact neronTate_comm E _ _
  obtain ⟨i0, hi0⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hw0 (funext h)
  have hwpos : 0 < |w i0| := abs_pos.mpr hi0
  set c : ℝ := 2 / |w i0| with hc
  have hcpos : 0 < c := by positivity
  let v : ℕ → Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → ℤ :=
    fun k i => round (((k : ℝ) * c) * w i)
  let f : ℕ → E.Point := fun k => ∑ i, v k i • P i
  set B := ∑ i, ∑ j, |G i j| with hB
  have hbound : ∀ k, (f k).mwNaiveHeight ≤ B + C / 3 := by
    intro k
    have hq := canonical_lincomb E P (v k)
    set e : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → ℝ :=
      fun i => (v k i : ℝ) - ((k : ℝ) * c) * w i with he_def
    have hv : (fun i => (v k i : ℝ)) = e + ((k : ℝ) * c) • w := by
      ext i; simp [he_def]
    rw [hv, quad_shift G hGsym w hGw e _] at hq
    have he : ∀ i, |e i| ≤ 1 := fun i => by
      have := abs_sub_round (((k : ℝ) * c) * w i)
      simp only [he_def]
      rw [abs_sub_comm]
      linarith
    have h1 := quad_bound G e he
    have h2 := (abs_le.mp (hC (f k)).2).1
    have h3 : (f k).canonicalHeight ≤ B := by
      show (∑ i, v k i • P i).canonicalHeight ≤ B
      rw [hq]
      exact (le_abs_self _).trans h1
    rw [← naiveHeight_eq_mw]
    linarith
  have hfin := Affine.finite_naiveHeight_le E (B + C / 3)
  have hfin' : {Q : E.Point | Q.mwNaiveHeight ≤ B + C / 3}.Finite := by
    convert hfin using 2 with Q
    simp only [Set.mem_setOf_eq, naiveHeight_eq_mw]
  haveI := hfin'.to_subtype
  obtain ⟨k, k', hkk, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨f k, hbound k⟩ : {Q : E.Point | Q.mwNaiveHeight ≤ B + C / 3}))
  have hfk : f k = f k' := congrArg Subtype.val heq
  have hmk : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i := fun i =>
    Submodule.Quotient.mk_out _
  have hsum : ∑ i, (v k i - v k' i) • b i = 0 := by
    have h := congrArg (Submodule.torsion ℤ E.Point).mkQ (sub_eq_zero.mpr hfk)
    simp only [f, map_sub, map_zero, map_sum, map_zsmul, hmk] at h
    rw [← h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
  have hv0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum i0
  have hround : round (((k : ℝ) * c) * w i0) = round (((k' : ℝ) * c) * w i0) :=
    sub_eq_zero.mp hv0
  have r1 := abs_sub_round (((k : ℝ) * c) * w i0)
  have r2 := abs_sub_round (((k' : ℝ) * c) * w i0)
  rw [hround] at r1
  have hdist : |((k : ℝ) - k') * (c * w i0)| ≤ 1 := by
    have e : ((k : ℝ) - k') * (c * w i0) =
        (((k : ℝ) * c) * w i0 - round (((k' : ℝ) * c) * w i0)) -
          (((k' : ℝ) * c) * w i0 - round (((k' : ℝ) * c) * w i0)) := by ring
    rw [e]
    calc _ ≤ |((k : ℝ) * c) * w i0 - round (((k' : ℝ) * c) * w i0)| +
          |((k' : ℝ) * c) * w i0 - round (((k' : ℝ) * c) * w i0)| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add r1 r2
      _ = 1 := by norm_num
  have hcw : |c * w i0| = 2 := by
    rw [abs_mul, abs_of_pos hcpos, hc]; field_simp
  have hkk' : (1 : ℝ) ≤ |(k : ℝ) - k'| := by
    rcases Nat.lt_or_gt_of_ne hkk with h | h
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [abs_mul, hcw] at hdist
  linarith


/-!
# Rank one: ⟨z, z⟩ = n² · Reg (Gemini ASK-3 node 4, cheapest node of `M8b1_rank_one_gross_zagier`)

Obligation Master, /kbk process set 3 round 5 (2026-12-21).  PASTE BLOCK for the spine: put it directly after
`regulator_ne_zero` (same section, same variable `E`).  It uses only Jared Wilder's Tower lemmas already in the
spine (`canonicalHeight_nsmul`, `canonicalHeight_neg`, `canonicalHeight_nonneg`, `neronTate_self`) and Mathlib
names checked at d13f23b7 (v3 after K8: paste EXACTLY ONE copy of the three ported lemmas - delete any other port; naiveHeight_nonneg via Height.logHeight_nonneg; zsmul_add for the Z-action on points) (`Module.Basis.sum_repr`, `Submodule.mem_torsion_iff`, `Submodule.Quotient.mk_out`,
`Matrix.det_unique`, `Int.eq_nat_or_neg`, `natCast_zsmul`, `neg_zsmul`, `Int.natAbs_sq`).
In Gross–Zagier this is the step that cancels Reg∞ identically: ĥ(y_K) / Reg = [E(ℚ)/tors : ℤ y_K]².
-/

/-- Ported verbatim from Jared Wilder's Tower (tower/Tower.lean): not in the spine's port closure. -/
theorem naiveHeight_nonneg (P : E.Point) : 0 ≤ P.naiveHeight := by
  rw [Affine.Point.naiveHeight_eq_logHeight]
  exact Height.logHeight_nonneg _

theorem canonicalHeight_nonneg (P : E.Point) : 0 ≤ P.canonicalHeight := by
  obtain ⟨C, hC⟩ := canonical_spec E
  exact ge_of_tendsto (hC P).1 (Filter.Eventually.of_forall fun n => div_nonneg (naiveHeight_nonneg E _) (by positivity))

theorem canonicalHeight_neg (P : E.Point) : (-P).canonicalHeight = P.canonicalHeight := by
  have h := canonical_parallelogram E 0 P
  rw [zero_add, zero_sub, canonicalHeight_zero] at h
  linarith

/-- The canonical height is quadratic under integer multiples. -/
theorem canonicalHeight_zsmul (P : E.Point) (m : ℤ) :
    (m • P).canonicalHeight = (m : ℝ) ^ 2 * P.canonicalHeight := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [natCast_zsmul, canonicalHeight_nsmul]
    push_cast
    ring
  · rw [neg_zsmul, natCast_zsmul, canonicalHeight_neg, canonicalHeight_nsmul]
    push_cast
    ring

/-- Adding a torsion point does not change the canonical height. -/
theorem canonicalHeight_add_torsion (P t : E.Point) (ht : t ∈ Submodule.torsion ℤ E.Point) :
    (P + t).canonicalHeight = P.canonicalHeight := by
  obtain ⟨a, hat⟩ := (Submodule.mem_torsion_iff t).mp ht
  have hat' : (a : ℤ) • t = 0 := hat
  have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have h := canonicalHeight_zsmul E (P + t) (a : ℤ)
  rw [zsmul_add, hat', add_zero, canonicalHeight_zsmul] at h
  have hpos : ((a : ℤ) : ℝ) ^ 2 ≠ 0 := by positivity
  exact (mul_left_cancel₀ hpos h).symm

/-- `E(ℚ)/tors` has the same ℤ-rank as `E(ℚ)`: the torsion submodule has rank zero. -/
theorem finrank_quotient_torsion :
    Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = Module.finrank ℤ E.Point := by
  have h := Submodule.finrank_quotient_add_finrank (Submodule.torsion ℤ E.Point)
  have h0 : Module.finrank ℤ (Submodule.torsion ℤ E.Point) = 0 := by
    rw [Module.finrank_eq_zero_iff]
    intro x
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x.1).mp x.2
    exact ⟨a, nonZeroDivisors.coe_ne_zero a, Subtype.ext ha⟩
  omega

/-- Any rank: the Gram determinant of `r` points independent modulo torsion is a nonzero square
times the regulator. (A) change of basis to a basis of `E(ℚ)/tors`, (B) the height Gram matrix is PSD. -/
theorem gram_index_sq_any_rank {r : ℕ}
    (hr : Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = r) (P : Fin r → E.Point)
    (hPind : ∀ v : Fin r → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) :
    ∃ n : ℕ, 0 < n ∧ (Affine.Point.neronTateMatrix P).det = (n : ℝ) ^ 2 * Affine.Point.regulator E := by
  -- (A) P = M·Pb modulo torsion; the pairing is ℤ-bilinear and kills torsion, so det Gram(P) = det(M)²·det Gram(Pb)
  obtain ⟨d, hd, hG⟩ : ∃ d : ℤ, d ≠ 0 ∧ (Affine.Point.neronTateMatrix P).det =
      (d : ℝ) ^ 2 * (Affine.Point.neronTateMatrix (Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))).det := by
    classical
    set b := Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) with hb
    set Pb := (Quotient.out ∘ b : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → E.Point)
      with hPbdef
    have hmk : ∀ j, (Submodule.torsion ℤ E.Point).mkQ (Pb j) = b j := fun j =>
      Submodule.Quotient.mk_out _
    let σ := finCongr hr
    let Q : Fin r → E.Point := fun j => Pb (σ.symm j)
    let M : Matrix (Fin r) (Fin r) ℤ := fun i j =>
      b.repr ((Submodule.torsion ℤ E.Point).mkQ (P i)) (σ.symm j)
    -- each P i is Σ_j M i j • Q j in E(ℚ)/tors
    have hP : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = ∑ j, M i j • b (σ.symm j) := by
      intro i
      conv_lhs => rw [← b.sum_repr ((Submodule.torsion ℤ E.Point).mkQ (P i))]
      exact (Equiv.sum_comp σ.symm (fun k => b.repr ((Submodule.torsion ℤ E.Point).mkQ (P i)) k • b k)).symm
    have hdec : ∀ i, P i - ∑ j, M i j • Q j ∈ Submodule.torsion ℤ E.Point := by
      intro i
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      simp only [map_sub, map_sum, map_zsmul, hP, Q, hmk, sub_self]
    -- the pairing does not see torsion
    have hpt : ∀ x t y : E.Point, t ∈ Submodule.torsion ℤ E.Point →
        (x + t).neronTatePairing y = x.neronTatePairing y := by
      intro x t y ht
      unfold Affine.Point.neronTatePairing
      rw [add_right_comm, canonicalHeight_add_torsion E _ _ ht, canonicalHeight_add_torsion E _ _ ht]
    have hrow : ∀ i y, (P i).neronTatePairing y = ∑ j, (M i j : ℝ) * (Q j).neronTatePairing y := by
      intro i y
      have h := hpt (∑ j, M i j • Q j) (P i - ∑ j, M i j • Q j) y (hdec i)
      rw [show (∑ j, M i j • Q j) + (P i - ∑ j, M i j • Q j) = P i by abel] at h
      rw [h, neronTate_sum_left]
    have hGQe : ∀ j j', Affine.Point.neronTateMatrix Q j j' = (Q j).neronTatePairing (Q j') :=
      fun _ _ => rfl
    have hGram : Affine.Point.neronTateMatrix P =
        M.map (Int.cast : ℤ → ℝ) * Affine.Point.neronTateMatrix Q * (M.map (Int.cast : ℤ → ℝ))ᵀ := by
      ext i i'
      show (P i).neronTatePairing (P i') = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hGQe]
      rw [hrow]
      simp_rw [neronTate_comm E (Q _) (P i'), hrow i']
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
      rw [neronTate_comm E (Q j') (Q j)]
      ring
    have hGQdet : (Affine.Point.neronTateMatrix Q).det = (Affine.Point.neronTateMatrix Pb).det := by
      rw [show Affine.Point.neronTateMatrix Q = (Affine.Point.neronTateMatrix Pb).submatrix σ.symm σ.symm
        from rfl, Matrix.det_submatrix_equiv_self]
    -- det M ≠ 0: a left null vector of M would put Σ vᵢ Pᵢ in torsion
    have hMdet : M.det ≠ 0 := by
      intro h0
      obtain ⟨v, hv0, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
      apply hv0
      apply hPind v
      have hmem : ∑ i, v i • P i ∈ Submodule.torsion ℤ E.Point := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
        simp only [map_sum, map_zsmul, hP, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_smul]
        have hj := congrFun hvM j
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
        rw [hj, zero_smul]
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hmem
      exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a, nonZeroDivisors.coe_ne_zero a, ha⟩
    refine ⟨M.det, hMdet, ?_⟩
    rw [hGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hGQdet, ← Int.cast_det]
    ring
  -- (B) ĥ(Σ xᵢ Pbᵢ) ≥ 0 on ℤʳ, ℚʳ by scaling, ℝʳ by density: the Gram matrix is PSD
  have hnn : 0 ≤ (Affine.Point.neronTateMatrix (Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))).det := by
    classical
    set Pb := (Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) with hPb
    set G := Affine.Point.neronTateMatrix Pb with hGdef
    have hGsym : Gᵀ = G := by
      ext i j
      show (Pb j).neronTatePairing (Pb i) = (Pb i).neronTatePairing (Pb j)
      exact neronTate_comm E _ _
    have hH : G.IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hGsym
    -- ĥ ≥ 0 on integer combinations; rounding K·x for large K pushes it to every real x
    have hq : ∀ x, 0 ≤ x ⬝ᵥ (G *ᵥ x) := by
      intro x
      by_contra hneg
      push_neg at hneg
      set q := x ⬝ᵥ (G *ᵥ x) with hqdef
      set A := ∑ i, |(G *ᵥ x) i| with hAdef
      set B := ∑ i, ∑ j, |G i j| with hBdef
      have hqneg : 0 < -q := by linarith
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
      obtain ⟨k, hk⟩ := exists_nat_gt ((2 * A + B) / (-q))
      set K : ℝ := (k : ℝ) + 1 with hKdef
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hK1 : 1 ≤ K := by linarith
      have hKq : 2 * A + B < K * (-q) := by
        have h1 := (div_lt_iff₀ hqneg).mp hk
        nlinarith
      let v : _ → ℤ := fun i => round (K * x i)
      set e : _ → ℝ := fun i => (v i : ℝ) - K * x i with hedef
      have he : ∀ i, |e i| ≤ 1 := fun i => by
        have := abs_sub_round (K * x i)
        simp only [hedef]
        rw [abs_sub_comm]
        linarith
      have hv : (fun i => (v i : ℝ)) = K • x + e := by
        ext i; simp [hedef]
      have hnn := canonicalHeight_nonneg E (∑ i, v i • Pb i)
      rw [canonical_lincomb E Pb v, hv] at hnn
      have hsym : x ⬝ᵥ (G *ᵥ e) = e ⬝ᵥ (G *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGsym, dotProduct_comm]
      have hexp : (K • x + e) ⬝ᵥ (G *ᵥ (K • x + e)) =
          K ^ 2 * q + 2 * K * (e ⬝ᵥ (G *ᵥ x)) + e ⬝ᵥ (G *ᵥ e) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, hqdef]
        ring
      rw [hexp] at hnn
      have hs : |e ⬝ᵥ (G *ᵥ x)| ≤ A := by
        simp only [dotProduct, hAdef]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (he i)
      have ht := quad_bound G e he
      have hs' := (abs_le.mp hs).2
      have ht' := (abs_le.mp ht).2
      have hK0 : 0 < K := by linarith
      have h2 : 2 * K * (e ⬝ᵥ (G *ᵥ x)) ≤ 2 * K * A := by nlinarith
      have h3 : B ≤ K * B := by nlinarith
      have h4 : K * (K * q + 2 * A + B) < 0 := by nlinarith
      nlinarith
    exact Matrix.PosSemidef.det_nonneg
      (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x => by simpa using hq x))
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  rw [hG, Affine.Point.regulator, abs_of_nonneg hnn]
  congr 1
  first
    | (rw [Nat.cast_natAbs, Int.cast_abs, sq_abs])
    | simp [sq_abs]
    | norm_num [sq_abs]

/-- Rank one: every non-torsion point has ⟨z, z⟩ = n² · Reg with n = [E(ℚ)/tors : ℤ z] > 0. -/
theorem pairing_eq_index_sq_mul_reg
    (h1 : Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = 1)
    (z : E.Point) (hz : z ∉ Submodule.torsion ℤ E.Point) :
    ∃ n : ℕ, 0 < n ∧ z.neronTatePairing z = (n : ℝ) ^ 2 * Affine.Point.regulator E := by
  classical
  set b := Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) with hb
  have hsub : ∀ i j : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)), i = j :=
    fun i j => Fin.ext (by have := i.isLt; have := j.isLt; omega)
  let i0 : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) := ⟨0, by omega⟩
  haveI : Unique (Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))) :=
    ⟨⟨i0⟩, fun i => hsub i _⟩
  set P0 : E.Point := Quotient.out (b i0) with hP0
  -- Reg = ĥ(P₀): the Gram matrix is 1 × 1
  have hReg : Affine.Point.regulator E = P0.canonicalHeight := by
    unfold Affine.Point.regulator
    rw [Matrix.det_unique, hsub default i0]
    change |P0.neronTatePairing P0| = _
    rw [neronTate_self, abs_of_nonneg (canonicalHeight_nonneg E _)]
  -- [z] = m • b i₀
  have hrep := b.sum_repr (Submodule.Quotient.mk z)
  rw [Finset.univ_unique, Finset.sum_singleton, hsub default i0] at hrep
  set m : ℤ := b.repr (Submodule.Quotient.mk z) i0 with hm
  have hmk : (Submodule.Quotient.mk P0 : E.Point ⧸ Submodule.torsion ℤ E.Point) = b i0 :=
    Submodule.Quotient.mk_out _
  have hmem : z - m • P0 ∈ Submodule.torsion ℤ E.Point := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hmk, hrep,
      sub_self]
  have hm0 : m ≠ 0 := by
    intro h0
    apply hz
    rw [← Submodule.Quotient.mk_eq_zero, ← hrep, h0, zero_smul]
  have hcan : z.canonicalHeight = (m : ℝ) ^ 2 * P0.canonicalHeight := by
    have hz' : z = m • P0 + (z - m • P0) := by abel
    rw [hz', canonicalHeight_add_torsion E _ _ hmem, canonicalHeight_zsmul]
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm0, ?_⟩
  have hsq : ((m.natAbs : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [neronTate_self, hcan, hReg, hsq]

end Heights
theorem minimalDiscriminant_ne_bot (W : WeierstrassCurve ℚ) : W.minimalDiscriminant ≠ ⊥ := by
  unfold WeierstrassCurve.minimalDiscriminant
  refine finprod_induction (fun I : Ideal (_root_.NumberField.RingOfIntegers ℚ) => I ≠ ⊥) ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [Ne, ← Ideal.zero_eq_bot] at *
    exact mul_ne_zero hx hy
  · intro v
    rw [Ne, ← Ideal.zero_eq_bot]
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot)

theorem disc_factor_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 < (|(Algebra.norm ℚ W.Δ : ℝ)| / W.minimalDiscriminant.absNorm) ^ (1 / 12 : ℝ) := by
  apply Real.rpow_pos_of_pos
  apply div_pos
  · rw [Algebra.norm_self, MonoidHom.id_apply]
    exact abs_pos.mpr (by exact_mod_cast W.isUnit_Δ.ne_zero)
  · exact_mod_cast Nat.pos_of_ne_zero
      (fun h => minimalDiscriminant_ne_bot W (Ideal.absNorm_eq_zero_iff.mp h))

theorem psi2Sq_pos_eventually (W : WeierstrassCurve ℝ) :
    ∃ R, ∀ x, R < x → 0 < W.Ψ₂Sq.eval x := by
  refine ⟨1 + |W.b₂| + 2 * |W.b₄| + |W.b₆|, fun x hx => ?_⟩
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hx1 : 1 < x := by linarith [abs_nonneg W.b₂, abs_nonneg W.b₄, abs_nonneg W.b₆]
  have h2 : -(|W.b₂| * x ^ 2) ≤ W.b₂ * x ^ 2 := by
    have := neg_abs_le W.b₂; nlinarith [sq_nonneg x]
  have h4 : -(2 * |W.b₄| * x) ≤ 2 * W.b₄ * x := by
    have := neg_abs_le W.b₄; nlinarith
  have h6 : -|W.b₆| ≤ W.b₆ := neg_abs_le _
  have hx2 : 0 < x ^ 2 := by positivity
  nlinarith [abs_nonneg W.b₂, abs_nonneg W.b₄, abs_nonneg W.b₆, mul_pos hx2 (by linarith : (0:ℝ) < x - 1)]

/-- The real period is positive once its integrand is integrable. -/
theorem realPeriod_pos (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand) :
    0 < W.realPeriod := by
  unfold WeierstrassCurve.realPeriod
  have hnn : 0 ≤ W.realPeriodIntegrand := fun x => by
    unfold WeierstrassCurve.realPeriodIntegrand; positivity
  have hpos : 0 < ∫ x, W.realPeriodIntegrand x := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn hint]
    obtain ⟨R, hR⟩ := psi2Sq_pos_eventually W
    have hsub : Set.Ioi R ⊆ Function.support W.realPeriodIntegrand := fun x hx => by
      unfold WeierstrassCurve.realPeriodIntegrand
      exact (inv_pos.mpr (Real.sqrt_pos.mpr (hR x hx))).ne'
    exact lt_of_lt_of_le (by simp) (MeasureTheory.measure_mono hsub)
  linarith

theorem rpow_neg_half_of_neg {y : ℝ} (hy : y < 0) : y ^ (-(1 / 2) : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hy]
  have : (-(1 / 2) : ℝ) * Real.pi = -(Real.pi / 2) := by ring
  rw [this, Real.cos_neg, Real.cos_pi_div_two, mul_zero]



theorem abs_rpow_neg_half_le (x a : ℝ) :
    |x - a| ^ (-(1 / 2) : ℝ) ≤ (x - a) ^ (-(1 / 2) : ℝ) + (a - x) ^ (-(1 / 2) : ℝ) := by
  rcases lt_trichotomy x a with h | h | h
  · rw [abs_of_neg (by linarith), neg_sub, rpow_neg_half_of_neg (y := x - a) (by linarith),
      zero_add]
  · subst h; simp [Real.zero_rpow (by norm_num : (-(1 / 2) : ℝ) ≠ 0)]
  · rw [abs_of_pos (by linarith), rpow_neg_half_of_neg (y := a - x) (by linarith), add_zero]


theorem intervalIntegrable_sub_rpow (a u v : ℝ) :
    IntervalIntegrable (fun x : ℝ => (x - a) ^ (-(1 / 2) : ℝ)) MeasureTheory.volume u v := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (r := (-(1 / 2) : ℝ)) (by norm_num)
    (a := u - a) (b := v - a)).comp_sub_right a
  simpa using h


theorem inv_sqrt_eq_rpow {v : ℝ} (hv : 0 ≤ v) : (√v)⁻¹ = v ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hv]


theorem three_prod_bound (d1 d2 d3 δ : ℝ) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (hδ : 0 < δ)
    (h12 : δ ≤ d1 + d2) (h13 : δ ≤ d1 + d3) (h23 : δ ≤ d2 + d3) :
    (δ / 2) ^ 2 * min (δ / 2) (min (min d1 d2) d3) ≤ d1 * d2 * d3 := by
  set m := min (δ / 2) (min (min d1 d2) d3) with hm
  have hm0 : m ≤ δ / 2 := min_le_left _ _
  have hm1 : m ≤ d1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm2 : m ≤ d2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm3 : m ≤ d3 := (min_le_right _ _).trans (min_le_right _ _)
  have hq : 0 ≤ (δ / 2) ^ 2 := by positivity
  by_cases c1 : d1 < δ / 2
  · have e2 : δ / 2 ≤ d2 := by linarith
    have e3 : δ / 2 ≤ d3 := by linarith
    calc (δ / 2) ^ 2 * m ≤ (δ / 2) ^ 2 * d1 := mul_le_mul_of_nonneg_left hm1 hq
      _ = d1 * ((δ / 2) * (δ / 2)) := by ring
      _ ≤ d1 * (d2 * d3) := mul_le_mul_of_nonneg_left
          (mul_le_mul e2 e3 (by positivity) h2) h1
      _ = d1 * d2 * d3 := by ring
  by_cases c2 : d2 < δ / 2
  · have e1 : δ / 2 ≤ d1 := by linarith
    have e3 : δ / 2 ≤ d3 := by linarith
    calc (δ / 2) ^ 2 * m ≤ (δ / 2) ^ 2 * d2 := mul_le_mul_of_nonneg_left hm2 hq
      _ = d2 * ((δ / 2) * (δ / 2)) := by ring
      _ ≤ d2 * (d1 * d3) := mul_le_mul_of_nonneg_left
          (mul_le_mul e1 e3 (by positivity) h1) h2
      _ = d1 * d2 * d3 := by ring
  by_cases c3 : d3 < δ / 2
  · have e1 : δ / 2 ≤ d1 := by linarith
    have e2 : δ / 2 ≤ d2 := by linarith
    calc (δ / 2) ^ 2 * m ≤ (δ / 2) ^ 2 * d3 := mul_le_mul_of_nonneg_left hm3 hq
      _ = d3 * ((δ / 2) * (δ / 2)) := by ring
      _ ≤ d3 * (d1 * d2) := mul_le_mul_of_nonneg_left
          (mul_le_mul e1 e2 (by positivity) h1) h3
      _ = d1 * d2 * d3 := by ring
  push_neg at c1 c2 c3
  calc (δ / 2) ^ 2 * m ≤ (δ / 2) ^ 2 * (δ / 2) := mul_le_mul_of_nonneg_left hm0 hq
    _ = (δ / 2) * (δ / 2) * (δ / 2) := by ring
    _ ≤ d1 * d2 * d3 := mul_le_mul (mul_le_mul c1 c2 (by positivity) h1) c3 (by positivity)
        (mul_nonneg h1 h2)


theorem intervalIntegrable_rsub_rpow (a u v : ℝ) :
    IntervalIntegrable (fun x : ℝ => (a - x) ^ (-(1 / 2) : ℝ)) MeasureTheory.volume u v := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (r := (-(1 / 2) : ℝ)) (by norm_num)
    (a := a - u) (b := a - v)).comp_sub_left a
  simpa using h


theorem rpow_neg_half_nonneg (y : ℝ) : 0 ≤ y ^ (-(1 / 2) : ℝ) := by
  rcases lt_or_ge y 0 with h | h
  · rw [rpow_neg_half_of_neg h]
  · exact Real.rpow_nonneg h _


/-- Over ℂ the 2-division cubic of a curve with Δ ≠ 0 factors with three distinct roots. -/
theorem psi2Sq_three_roots (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    ∃ x y z : ℂ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ t : ℝ,
      ((W.Ψ₂Sq.eval t : ℝ) : ℂ) = 4 * ((t : ℂ) - x) * ((t : ℂ) - y) * ((t : ℂ) - z) := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hsplit : (W.twoTorsionPolynomial.toPoly.map Complex.ofRealHom).Splits :=
    IsAlgClosed.splits _
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := Complex.ofRealHom) ha).mp hsplit
  have hd : W.twoTorsionPolynomial.discr ≠ 0 := by
    rw [WeierstrassCurve.twoTorsionPolynomial_discr]; exact mul_ne_zero (by norm_num) hΔ
  obtain ⟨hxy, hxz, hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp hd
  refine ⟨x, y, z, hxy, hxz, hyz, fun t => ?_⟩
  have hp := Cubic.eq_prod_three_roots ha h3
  have he := congrArg (Polynomial.eval (t : ℂ)) hp
  rw [Cubic.map_toPoly, Polynomial.eval_map, show (t : ℂ) = Complex.ofRealHom t from rfl,
    Polynomial.eval₂_at_apply] at he
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X] at he
  rw [WeierstrassCurve.Ψ₂Sq_eq]
  have h4 : Complex.ofRealHom W.twoTorsionPolynomial.a = 4 := by
    simp [WeierstrassCurve.twoTorsionPolynomial]
  rw [h4] at he
  exact he


theorem psi2Sq_tails (W : WeierstrassCurve ℝ) :
    ∃ R, 1 < R ∧ (∀ t, R < t → t ^ 3 ≤ W.Ψ₂Sq.eval t) ∧ (∀ t, t < -R → W.Ψ₂Sq.eval t < 0) := by
  set S := |W.b₂| + 2 * |W.b₄| + |W.b₆| with hS
  have hS0 : 0 ≤ S := by positivity
  have key : ∀ u : ℝ, 1 + S < u →
      |W.b₂| * u ^ 2 + 2 * |W.b₄| * u + |W.b₆| ≤ S * u ^ 2 ∧ S * u ^ 2 ≤ u ^ 3 := by
    intro u hu
    have hu1 : 1 ≤ u := by linarith
    have hu2 : u ≤ u ^ 2 := by nlinarith
    have hu3 : 1 ≤ u ^ 2 := by nlinarith
    have a4 : 2 * |W.b₄| * u ≤ 2 * |W.b₄| * u ^ 2 :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    have a6 : |W.b₆| ≤ |W.b₆| * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hu3 (abs_nonneg W.b₆); linarith
    refine ⟨by rw [hS]; nlinarith, ?_⟩
    have : S ≤ u := by linarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg u)
    nlinarith
  refine ⟨2 + S, by linarith, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have ht0 : 0 < t := by linarith
    obtain ⟨k1, k2⟩ := key t (by linarith)
    have b2 : -(|W.b₂| * t ^ 2) ≤ W.b₂ * t ^ 2 :=
      by have := mul_le_mul_of_nonneg_right (neg_abs_le W.b₂) (sq_nonneg t); linarith
    have b4 : -(2 * |W.b₄| * t) ≤ 2 * W.b₄ * t :=
      by have := mul_le_mul_of_nonneg_right (neg_abs_le W.b₄) ht0.le; linarith
    have b6 : -|W.b₆| ≤ W.b₆ := neg_abs_le _
    nlinarith
  · simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hs0 : 0 < -t := by linarith
    obtain ⟨k1, k2⟩ := key (-t) (by linarith)
    have b2 : W.b₂ * t ^ 2 ≤ |W.b₂| * (-t) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (le_abs_self W.b₂) (sq_nonneg t); nlinarith
    have b4 : 2 * W.b₄ * t ≤ 2 * |W.b₄| * (-t) := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le W.b₄) hs0.le; linarith
    have b6 : W.b₆ ≤ |W.b₆| := le_abs_self _
    have hcube : t ^ 3 = -((-t) ^ 3) := by ring
    have hpos : 0 < (-t) ^ 3 := by positivity
    nlinarith


/-- **The real-period integrand 1/√F is integrable on ℝ** for every real curve with Δ ≠ 0. -/
theorem realPeriodIntegrand_integrable (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    MeasureTheory.Integrable W.realPeriodIntegrand := by
  open MeasureTheory in
  obtain ⟨x, y, z, hxy, hxz, hyz, hfac⟩ := psi2Sq_three_roots W hΔ
  obtain ⟨R, hR1, hright, hleft⟩ := psi2Sq_tails W
  have hmeas : Measurable W.realPeriodIntegrand := by
    unfold WeierstrassCurve.realPeriodIntegrand
    exact (Real.continuous_sqrt.comp (Polynomial.continuous _)).measurable.inv
  set δ := min (min ‖x - y‖ ‖x - z‖) ‖y - z‖ with hδdef
  have hδ : 0 < δ := lt_min (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxz))) (norm_pos_iff.mpr (sub_ne_zero.mpr hyz))
  let g : ℝ → ℝ := fun t => δ⁻¹ * ((√(δ / 2))⁻¹ +
    (((t - x.re) ^ (-(1 / 2) : ℝ) + (x.re - t) ^ (-(1 / 2) : ℝ)) +
     ((t - y.re) ^ (-(1 / 2) : ℝ) + (y.re - t) ^ (-(1 / 2) : ℝ)) +
     ((t - z.re) ^ (-(1 / 2) : ℝ) + (z.re - t) ^ (-(1 / 2) : ℝ))))
  -- pointwise bound away from the three real parts
  have hbound : ∀ t, t ≠ x.re → t ≠ y.re → t ≠ z.re → W.realPeriodIntegrand t ≤ g t := by
    intro t htx hty htz
    have hg0 : 0 ≤ g t := by
      simp only [g]
      exact mul_nonneg (inv_nonneg.mpr hδ.le) (add_nonneg (by positivity)
        (add_nonneg (add_nonneg (add_nonneg (rpow_neg_half_nonneg _) (rpow_neg_half_nonneg _))
          (add_nonneg (rpow_neg_half_nonneg _) (rpow_neg_half_nonneg _)))
          (add_nonneg (rpow_neg_half_nonneg _) (rpow_neg_half_nonneg _))))
    unfold WeierstrassCurve.realPeriodIntegrand
    by_cases hF : W.Ψ₂Sq.eval t ≤ 0
    · rw [Real.sqrt_eq_zero'.mpr hF, inv_zero]; exact hg0
    push_neg at hF
    set d1 := ‖(t : ℂ) - x‖
    set d2 := ‖(t : ℂ) - y‖
    set d3 := ‖(t : ℂ) - z‖
    have hFeq : W.Ψ₂Sq.eval t = 4 * (d1 * d2 * d3) := by
      have h := congrArg (‖·‖) (hfac t)
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat] at h
      rw [abs_of_pos hF] at h
      rw [h]; ring
    have tri : ∀ u v : ℂ, ‖u - v‖ ≤ ‖(t : ℂ) - u‖ + ‖(t : ℂ) - v‖ := fun u v => by
      have := norm_sub_le ((t : ℂ) - v) ((t : ℂ) - u)
      rw [show (t : ℂ) - v - ((t : ℂ) - u) = u - v by ring] at this
      linarith [norm_sub_rev (t : ℂ) u]
    have h12 : δ ≤ d1 + d2 := (min_le_left _ _).trans ((min_le_left _ _).trans (tri x y))
    have h13 : δ ≤ d1 + d3 := (min_le_left _ _).trans ((min_le_right _ _).trans (tri x z))
    have h23 : δ ≤ d2 + d3 := (min_le_right _ _).trans (tri y z)
    have hprod := three_prod_bound d1 d2 d3 δ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hδ
      h12 h13 h23
    set μ := min (δ / 2) (min (min d1 d2) d3) with hμ
    have hpos3 : 0 < d1 * d2 * d3 := by nlinarith
    have hn1 : 0 ≤ d1 := norm_nonneg _
    have hn2 : 0 ≤ d2 := norm_nonneg _
    have hn3 : 0 ≤ d3 := norm_nonneg _
    have hd1 : 0 < d1 := by
      by_contra hc; push_neg at hc
      have : d1 = 0 := le_antisymm hc hn1
      rw [this] at hpos3; simp at hpos3
    have hd2 : 0 < d2 := by
      by_contra hc; push_neg at hc
      have : d2 = 0 := le_antisymm hc hn2
      rw [this] at hpos3; simp at hpos3
    have hd3 : 0 < d3 := by
      by_contra hc; push_neg at hc
      have : d3 = 0 := le_antisymm hc hn3
      rw [this] at hpos3; simp at hpos3
    have hμpos : 0 < μ := lt_min (by linarith) (lt_min (lt_min hd1 hd2) hd3)
    -- √F ≥ δ √μ
    have hsq : δ * √μ ≤ √(W.Ψ₂Sq.eval t) := by
      rw [hFeq]
      have : (δ * √μ) ^ 2 ≤ 4 * (d1 * d2 * d3) := by
        rw [mul_pow, Real.sq_sqrt hμpos.le]
        nlinarith
      calc δ * √μ = √((δ * √μ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(4 * (d1 * d2 * d3)) := Real.sqrt_le_sqrt this
    have step1 : (√(W.Ψ₂Sq.eval t))⁻¹ ≤ δ⁻¹ * (√μ)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hsq
    -- (√μ)⁻¹ ≤ sum of the four candidates
    have hre : ∀ (r : ℂ), 0 < |t - r.re| → (√‖(t : ℂ) - r‖)⁻¹ ≤
        (t - r.re) ^ (-(1 / 2) : ℝ) + (r.re - t) ^ (-(1 / 2) : ℝ) := by
      intro r hr
      have hle : |t - r.re| ≤ ‖(t : ℂ) - r‖ := by
        have := Complex.abs_re_le_norm ((t : ℂ) - r)
        simpa using this
      calc (√‖(t : ℂ) - r‖)⁻¹ ≤ (√|t - r.re|)⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt hle)
        _ = |t - r.re| ^ (-(1 / 2) : ℝ) := inv_sqrt_eq_rpow (abs_nonneg _)
        _ ≤ _ := abs_rpow_neg_half_le t r.re
    have e1 := hre x (abs_pos.mpr (sub_ne_zero.mpr htx))
    have e2 := hre y (abs_pos.mpr (sub_ne_zero.mpr hty))
    have e3 := hre z (abs_pos.mpr (sub_ne_zero.mpr htz))
    have n1 := rpow_neg_half_nonneg (t - x.re)
    have n1' := rpow_neg_half_nonneg (x.re - t)
    have n2 := rpow_neg_half_nonneg (t - y.re)
    have n2' := rpow_neg_half_nonneg (y.re - t)
    have n3 := rpow_neg_half_nonneg (t - z.re)
    have n3' := rpow_neg_half_nonneg (z.re - t)
    have n0 : 0 ≤ (√(δ / 2))⁻¹ := by positivity
    have hμsum : (√μ)⁻¹ ≤ (√(δ / 2))⁻¹ +
        (((t - x.re) ^ (-(1 / 2) : ℝ) + (x.re - t) ^ (-(1 / 2) : ℝ)) +
         ((t - y.re) ^ (-(1 / 2) : ℝ) + (y.re - t) ^ (-(1 / 2) : ℝ)) +
         ((t - z.re) ^ (-(1 / 2) : ℝ) + (z.re - t) ^ (-(1 / 2) : ℝ))) := by
      rcases min_choice (δ / 2) (min (min d1 d2) d3) with h | h <;> rw [hμ, h]
      · linarith
      rcases min_choice (min d1 d2) d3 with h' | h' <;> rw [h']
      · rcases min_choice d1 d2 with h'' | h'' <;> rw [h''] <;> linarith
      · linarith
    calc (√(W.Ψ₂Sq.eval t))⁻¹ ≤ δ⁻¹ * (√μ)⁻¹ := step1
      _ ≤ g t := mul_le_mul_of_nonneg_left hμsum (by positivity)
  -- the three pieces
  have hmid : IntegrableOn W.realPeriodIntegrand (Set.Icc (-R) R) := by
    have hgi : IntervalIntegrable g volume (-R) R := by
      simp only [g]
      refine (IntervalIntegrable.const_mul ?_ _)
      refine ((intervalIntegrable_const).add ?_)
      refine (((IntervalIntegrable.add ?_ ?_).add (IntervalIntegrable.add ?_ ?_)).add
        (IntervalIntegrable.add ?_ ?_))
      all_goals first
        | exact intervalIntegrable_sub_rpow _ _ _
        | exact intervalIntegrable_rsub_rpow _ _ _
    have hgi' := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hgi
    refine hgi'.mono' hmeas.aestronglyMeasurable ?_
    have hnot : ∀ᵐ t ∂volume, t ∉ ({x.re, y.re, z.re} : Set ℝ) :=
      Set.Countable.ae_notMem (Set.toFinite _).countable volume
    refine ae_restrict_of_ae ?_
    filter_upwards [hnot] with t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold WeierstrassCurve.realPeriodIntegrand; positivity)]
    exact hbound t ht.1 ht.2.1 ht.2.2
  have hrt : IntegrableOn W.realPeriodIntegrand (Set.Ioi R) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2) : ℝ)) (by norm_num) (by linarith)).mono'
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by simp only [Set.mem_Ioi] at ht; linarith
    have hF := hright t ht
    unfold WeierstrassCurve.realPeriodIntegrand
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (√(W.Ψ₂Sq.eval t))⁻¹ ≤ (√(t ^ 3))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hF)
      _ = t ^ (-(3 / 2) : ℝ) := by
          rw [inv_sqrt_eq_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
          norm_num
  have hlt : IntegrableOn W.realPeriodIntegrand (Set.Iio (-R)) := by
    refine (integrableOn_zero).congr_fun (fun t ht => ?_) measurableSet_Iio
    unfold WeierstrassCurve.realPeriodIntegrand
    rw [Real.sqrt_eq_zero'.mpr (hleft t ht).le, inv_zero]
  have hall : Set.univ = Set.Iio (-R) ∪ Set.Icc (-R) R ∪ Set.Ioi R := by
    ext t
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : t < -R
    · exact Or.inl (Or.inl h1)
    by_cases h2 : t ≤ R
    · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
    · exact Or.inr (by linarith)
  rw [← integrableOn_univ, hall]
  exact (hlt.union hmid).union hrt


end FullBSDTower

open WeierstrassCurve HasseWeil


/-- the set of translates of a subgroup is the set of its cosets: finite when the index is -/
theorem finite_translates_of_addSubgroup {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    [Finite (G ⧸ H)] : (Set.range fun P : G => (P + ·) '' (H : Set G)).Finite := by
  apply (Set.finite_range fun q : G ⧸ H => (fun P : G => (P + ·) '' (H : Set G)) q.out).subset
  rintro _ ⟨P, rfl⟩
  obtain ⟨h, hh⟩ := QuotientAddGroup.mk_out_eq_add (s := H) P
  refine ⟨(P : G ⧸ H), ?_⟩
  show (fun x => (Quotient.out (P : G ⧸ H)) + x) '' (H : Set G) = (fun x => P + x) '' (H : Set G)
  rw [hh]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(h : G) + y, H.add_mem h.2 hy, by simp only [add_assoc]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-(h : G) + y, H.add_mem (H.neg_mem h.2) hy, by simp only [add_assoc, add_neg_cancel_left]⟩

/-- route 2: E₀ a subgroup of finite index -/
theorem finite_translates_of_set {G : Type*} [AddCommGroup G] (S : Set G)
    (h : ∃ H : AddSubgroup G, (H : Set G) = S ∧ Finite (G ⧸ H)) :
    Finite (Set.range fun P : G => (P + ·) '' S) := by
  obtain ⟨H, rfl, hf⟩ := h
  exact (finite_translates_of_addSubgroup H).to_subtype

namespace WeierstrassCurve.Projective

/-- E₀ is closed under negation: −[q] = [W.neg q], and negation commutes with reduction (`map_negY`) -/
theorem E0_neg_mem' {R : Type*} [CommRing R] [IsLocalRing R] (K : Type*) [Field K] [Algebra R K]
    (W : WeierstrassCurve.Projective R) {P : (W⁄K).Point}
    (hP : P ∈ W.nonsingularReduction K) : -P ∈ W.nonsingularReduction K := by
  obtain ⟨q, hq, hns⟩ := hP
  refine ⟨W.neg q, ?_, ?_⟩
  · rw [WeierstrassCurve.Projective.Point.neg_point, hq, WeierstrassCurve.Projective.negMap_eq]
    congr 1; funext i; fin_cases i <;>
      simp [WeierstrassCurve.Projective.neg] <;>
      exact WeierstrassCurve.Projective.map_negY (W' := W) (f := algebraMap R K) (P := q)
  · have h := WeierstrassCurve.Projective.nonsingular_neg hns
    convert h using 1
    funext i; fin_cases i <;>
      simp [WeierstrassCurve.Projective.neg] <;>
      exact (WeierstrassCurve.Projective.map_negY (W' := W) (f := IsLocalRing.residue R) (P := q)).symm

end WeierstrassCurve.Projective

namespace FullBSDQ.Frontier

/-- Leibniz at a double zero: if `f` vanishes to order ≥ 2 at `s₀`, then `(f * g)''(s₀) = f''(s₀) · g(s₀)`. -/
theorem deriv2_mul_of_double_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {s₀ : ℂ} (h0 : f s₀ = 0) (h1 : deriv f s₀ = 0) :
    deriv (deriv (f * g)) s₀ = deriv (deriv f) s₀ * g s₀ := by
  have hd : deriv (f * g) = fun s => deriv f s * g s + f s * deriv g s := by
    funext s
    exact deriv_mul (hf s) (hg s)
  have hf' : Differentiable ℂ (deriv f) := hf.deriv
  have hg' : Differentiable ℂ (deriv g) := hg.deriv
  have H : HasDerivAt (fun s => deriv f s * g s + f s * deriv g s)
      ((deriv (deriv f) s₀ * g s₀ + deriv f s₀ * deriv g s₀) +
        (deriv f s₀ * deriv g s₀ + f s₀ * deriv (deriv g) s₀)) s₀ :=
    ((hf' s₀).hasDerivAt.mul (hg s₀).hasDerivAt).add ((hf s₀).hasDerivAt.mul (hg' s₀).hasDerivAt)
  rw [hd]
  refine H.deriv.trans ?_
  simp [h0, h1]

/-- Rank-2 rationality from ONE twisted identity.  `L` = L(E, s) (double zero at 1), `LD` = L(E^D, s)
    (nonzero at 1).  If `L''(E_K, 1) = (L·LD)''(1)` is a rational multiple of `Ω · Reg · L(E^D, 1)`, then the
    leading coefficient `L''(E,1)/2!` is a rational multiple of `Ω · Reg`: exactly the shape of `M8b2`. -/
theorem M8b2_of_twisted_identity (L LD : ℂ → ℂ) (hL : Differentiable ℂ L) (hLD : Differentiable ℂ LD)
    (h0 : L 1 = 0) (h1 : deriv L 1 = 0) (hD : LD 1 ≠ 0) (Ω Reg : ℝ)
    (hGZ : ∃ c : ℚ, deriv (deriv (L * LD)) 1 = (c : ℂ) * (Ω : ℂ) * (Reg : ℂ) * LD 1) :
    ∃ q : ℚ, deriv (deriv L) 1 / 2 = (q : ℂ) * (Ω : ℂ) * (Reg : ℂ) := by
  obtain ⟨c, hc⟩ := hGZ
  rw [deriv2_mul_of_double_zero hL hLD h0 h1] at hc
  have hL2 : deriv (deriv L) 1 = (c : ℂ) * (Ω : ℂ) * (Reg : ℂ) := mul_right_cancel₀ hD hc
  refine ⟨c / 2, ?_⟩
  rw [hL2]
  push_cast
  ring

/-- Control: the decoupling on an explicit double zero, `f = (s-1)^2`, `g = s + 1`:
    `(f g)''(1) = 2 · 2 = 4 = f''(1) · g(1)`. -/
example : deriv (deriv ((fun s : ℂ => (s - 1) ^ 2) * fun s => s + 1)) 1 =
    deriv (deriv fun s : ℂ => (s - 1) ^ 2) 1 * ((fun s : ℂ => s + 1) 1) :=
  deriv2_mul_of_double_zero (by fun_prop) (by fun_prop) (by norm_num) (by
    have : deriv (fun s : ℂ => (s - 1) ^ 2) = fun s => 2 * (s - 1) := by
      funext s
      have := ((hasDerivAt_id s).sub (hasDerivAt_const s (1 : ℂ))).pow 2
      simpa using this.deriv
    rw [this]; norm_num)

end FullBSDQ.Frontier

section Q4aPaste
open scoped Classical
namespace Q4aProof

/-! ### Section 1: Elementary Weierstrass algebra (characteristic-free) -/

section Alg
variable {R : Type*} [CommRing R]

/-- Explicit homogeneous Weierstrass polynomial `Y²Z + a₁XYZ + a₃YZ² - (X³ + a₂X²Z + a₄XZ² + a₆Z³)`. -/
def wPoly (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) : R :=
  p 1 ^ 2 * p 2 + W.a₁ * p 0 * p 1 * p 2 + W.a₃ * p 1 * p 2 ^ 2 -
    (p 0 ^ 3 + W.a₂ * p 0 ^ 2 * p 2 + W.a₄ * p 0 * p 2 ^ 2 + W.a₆ * p 2 ^ 3)

/-- Explicit partial derivatives `(∂_X, ∂_Y, ∂_Z)` of `wPoly`. -/
def wGrad (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) : Fin 3 → R :=
  ![W.a₁ * p 1 * p 2 - (3 * p 0 ^ 2 + 2 * W.a₂ * p 0 * p 2 + W.a₄ * p 2 ^ 2),
    2 * p 1 * p 2 + W.a₁ * p 0 * p 2 + W.a₃ * p 2 ^ 2,
    p 1 ^ 2 + W.a₁ * p 0 * p 1 + 2 * W.a₃ * p 1 * p 2 -
      (W.a₂ * p 0 ^ 2 + 2 * W.a₄ * p 0 * p 2 + 3 * W.a₆ * p 2 ^ 2)]

def dot3 (u v : Fin 3 → R) : R := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def cross3 (u v : Fin 3 → R) : Fin 3 → R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def negVec (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) : Fin 3 → R :=
  ![p 0, -p 1 - W.a₁ * p 0 - W.a₃ * p 2, p 2]

/-- Shift `X' = X - r Z`, `Y' = Y - t Z`, `Z' = Z`. -/
def shiftW (W : WeierstrassCurve.Projective R) (r t : R) : WeierstrassCurve.Projective R where
  a₁ := W.a₁
  a₂ := W.a₂ + 3 * r
  a₃ := W.a₃ + W.a₁ * r + 2 * t
  a₄ := W.a₄ - W.a₁ * t + 2 * W.a₂ * r + 3 * r ^ 2
  a₆ := W.a₆ + W.a₄ * r + W.a₂ * r ^ 2 + r ^ 3 - W.a₃ * t - W.a₁ * r * t - t ^ 2

def shiftVec (r t : R) (p : Fin 3 → R) : Fin 3 → R :=
  ![p 0 - r * p 2, p 1 - t * p 2, p 2]

lemma wPoly_map {S : Type*} [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) :
    wPoly (W.map f) (fun i => f (p i)) = f (wPoly W p) := by
  simp [wPoly]

lemma wGrad_map {S : Type*} [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) (i : Fin 3) :
    wGrad (W.map f) (fun j => f (p j)) i = f (wGrad W p i) := by
  fin_cases i <;> simp [wGrad, map_ofNat] <;> ring

lemma wPoly_smul (W : WeierstrassCurve.Projective R) (c : R) (p : Fin 3 → R) :
    wPoly W (fun i => c * p i) = c ^ 3 * wPoly W p := by
  simp [wPoly]; ring

lemma wPoly_negVec (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) :
    wPoly W (negVec W p) = wPoly W p := by
  simp [wPoly, negVec]; ring

lemma negVec_negVec (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) :
    negVec W (negVec W p) = p := by
  ext i; fin_cases i <;> simp [negVec] <;> ring

lemma wPoly_shiftVec (W : WeierstrassCurve.Projective R) (r t : R) (p : Fin 3 → R) :
    wPoly (shiftW W r t) (shiftVec r t p) = wPoly W p := by
  simp [wPoly, shiftW, shiftVec]; ring

lemma shiftVec_inv (r t : R) (p : Fin 3 → R) :
    shiftVec (-r) (-t) (shiftVec r t p) = p := by
  ext i; fin_cases i <;> simp [shiftVec] <;> ring

lemma wGrad_shiftVec_dot (W : WeierstrassCurve.Projective R) (r t : R) (p v : Fin 3 → R) :
    dot3 (wGrad (shiftW W r t) (shiftVec r t p)) (shiftVec r t v) = dot3 (wGrad W p) v := by
  simp [dot3, wGrad, shiftW, shiftVec]; ring

lemma wGrad_negVec_ne_zero {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    (p : Fin 3 → k) (h : wGrad W p ≠ 0) : wGrad W (negVec W p) ≠ 0 := by
  intro h0
  apply h
  have h0' : ∀ i : Fin 3, wGrad W (negVec W p) i = 0 := fun i => congrFun h0 i
  have e0 := h0' 0; have e1 := h0' 1; have e2 := h0' 2
  simp [wGrad, negVec] at e0 e1 e2
  ext i; fin_cases i <;> simp [wGrad]
  · -- ∂X(p) = ∂X(p') + a₁·∂Y(p) and ∂Y(p) = -∂Y(p')
    first
      | linear_combination e0 - W.a₁ * e1
      | linear_combination -e0 + W.a₁ * e1
      | linear_combination e0 + W.a₁ * e1
      | linear_combination -e0 - W.a₁ * e1
  · linear_combination -e1
  · -- ∂Z(p) = ∂Z(p') + a₃·∂Y(p)
    first
      | linear_combination e2 - W.a₃ * e1
      | linear_combination -e2 + W.a₃ * e1
      | linear_combination e2 + W.a₃ * e1
      | linear_combination -e2 - W.a₃ * e1

lemma wGrad_shiftVec_ne_zero {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    (r t : k) (p : Fin 3 → k) (h : wGrad W p ≠ 0) :
    wGrad (shiftW W r t) (shiftVec r t p) ≠ 0 := by
  intro h0
  apply h
  ext i
  have : dot3 (wGrad W p) (Pi.single i 1) = 0 := by
    rw [← wGrad_shiftVec_dot W r t p (Pi.single i 1), h0]
    simp [dot3]
  fin_cases i <;> simpa [dot3] using this

lemma euler_wPoly (W : WeierstrassCurve.Projective R) (p : Fin 3 → R) :
    dot3 (wGrad W p) p = 3 * wPoly W p := by
  simp [dot3, wGrad, wPoly]; ring

lemma taylor_wPoly (W : WeierstrassCurve.Projective R) (u d : R) (p v : Fin 3 → R) :
    ∃ Q : R, wPoly W (fun i => u * p i + d * v i) =
      u ^ 3 * wPoly W p + u ^ 2 * d * dot3 (wGrad W p) v + d ^ 2 * Q := by
  refine ⟨u * (v 1 ^ 2 * p 2 + 2 * p 1 * v 1 * v 2 + W.a₁ * (v 0 * v 1 * p 2 + v 0 * p 1 * v 2 + p 0 * v 1 * v 2) +
    W.a₃ * (2 * v 1 * p 2 * v 2 + p 1 * v 2 ^ 2) -
    (3 * p 0 * v 0 ^ 2 + W.a₂ * (v 0 ^ 2 * p 2 + 2 * p 0 * v 0 * v 2) +
     W.a₄ * (2 * v 0 * p 2 * v 2 + p 0 * v 2 ^ 2) + 3 * W.a₆ * p 2 * v 2 ^ 2)) +
    d * wPoly W v, ?_⟩
  simp [wPoly, dot3, wGrad]; ring

lemma dot3_cross3_left (u v : Fin 3 → R) : dot3 (cross3 u v) u = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_cross3_right (u v : Fin 3 → R) : dot3 (cross3 u v) v = 0 := by
  simp [dot3, cross3]; ring

/-- Two vectors orthogonal to two linearly independent vectors in `k³` are proportional. -/
-- (v2: dead lemma eq_smul_of_dot3_eq_zero removed - 9 kernel errors, no caller; the _ne variant is self-contained)

lemma eq_smul_of_dot3_eq_zero_ne {k : Type*} [Field k] {p v ℓ n : Fin 3 → k}
    (hind : cross3 p v ≠ 0)
    (hℓp : dot3 ℓ p = 0) (hℓv : dot3 ℓ v = 0) (hℓ : ℓ ≠ 0)
    (hnp : dot3 n p = 0) (hnv : dot3 n v = 0) (hn : n ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ i, ℓ i = c * n i := by
  have elim : ∀ w : Fin 3 → k, dot3 w p = 0 → dot3 w v = 0 →
      ∀ i j : Fin 3, w i * cross3 p v j = w j * cross3 p v i := by
    intro w hwp hwv i j
    simp only [dot3] at hwp hwv
    have c0 : cross3 p v 0 = p 1 * v 2 - p 2 * v 1 := rfl
    have c1 : cross3 p v 1 = p 2 * v 0 - p 0 * v 2 := rfl
    have c2 : cross3 p v 2 = p 0 * v 1 - p 1 * v 0 := rfl
    -- w ⊥ p, v forces w ∥ p × v: each 2x2 minor is a combination of w·p and w·v
    match i, j with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 => rw [c0, c1]; linear_combination (p 2) * hwv - (v 2) * hwp
    | 1, 0 => rw [c0, c1]; linear_combination (v 2) * hwp - (p 2) * hwv
    | 0, 2 => rw [c0, c2]; linear_combination (v 1) * hwp - (p 1) * hwv
    | 2, 0 => rw [c0, c2]; linear_combination (p 1) * hwv - (v 1) * hwp
    | 1, 2 => rw [c1, c2]; linear_combination (p 0) * hwv - (v 0) * hwp
    | 2, 1 => rw [c1, c2]; linear_combination (v 0) * hwp - (p 0) * hwv
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, cross3 p v i₀ ≠ 0 := by
    by_contra h; push_neg at h; exact hind (funext h)
  have hℓe := fun j => elim ℓ hℓp hℓv j i₀
  have hne := fun j => elim n hnp hnv j i₀
  have hℓi₀ : ℓ i₀ ≠ 0 := by
    intro hz; apply hℓ; ext j
    exact (mul_eq_zero.mp (by rw [hℓe j, hz, zero_mul])).resolve_right hi₀
  have hni₀ : n i₀ ≠ 0 := by
    intro hz; apply hn; ext j
    exact (mul_eq_zero.mp (by rw [hne j, hz, zero_mul])).resolve_right hi₀
  refine ⟨ℓ i₀ / n i₀, div_ne_zero hℓi₀ hni₀, fun j => ?_⟩
  have h1 := hℓe j; have h2 := hne j
  -- (v2) cancel cross3 p v i₀ on the cross-multiplied identity, then divide (v1's field_simp lost the goal)
  have key : ℓ j * n i₀ = ℓ i₀ * n j := by
    apply mul_right_cancel₀ hi₀
    linear_combination n i₀ * h1 - ℓ i₀ * h2
  rw [div_mul_eq_mul_div, eq_div_iff hni₀]
  exact key

/-- Key characteristic-free Bézout lemma: on a Weierstrass cubic over ANY field `k`,
    no nonzero line can pass through a singular point `s` AND either (a) two distinct
    nonsingular points `p, q`, or (b) be tangent at a nonsingular point `p`. -/
lemma nonsingular_of_line_on_cubic {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    {ℓ p q r : Fin 3 → k} (hℓ : ℓ ≠ 0)
    (hpW : wPoly W p = 0) (hpG : wGrad W p ≠ 0)
    (hqW : wPoly W q = 0) (hqG : wGrad W q ≠ 0)
    (hrW : wPoly W r = 0) (hr0 : r ≠ 0)
    (hℓp : dot3 ℓ p = 0) (hℓq : dot3 ℓ q = 0) (hℓr : dot3 ℓ r = 0)
    (hcase : cross3 p q ≠ 0 ∨ ∃ c : k, c ≠ 0 ∧ ∀ i, ℓ i = c * wGrad W p i) :
    wGrad W r ≠ 0 := by
  intro hrG
  -- `r 2 ≠ 0`, because at `Z = 0` the curve equation gives `X = 0` and `wGrad_Z(0, Y, 0) = Y² ≠ 0`.
  have hr2 : r 2 ≠ 0 := by
    intro hz
    have hx : r 0 = 0 := by
      have : -(r 0 ^ 3) = 0 := by simpa [wPoly, hz] using hrW
      exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (neg_eq_zero.mp this)
    have hy : r 1 ≠ 0 := by
      intro hy0; apply hr0; ext i; fin_cases i <;> assumption
    have hgz : wGrad W r 2 = 0 := congrFun hrG 2
    simp [wGrad, hx, hz] at hgz
    exact hy hgz
  -- Translate `r` to `(0, 0, 1)` via `shiftW` so `a₃' = a₄' = a₆' = 0`.
  let a := r 0 / r 2; let b := r 1 / r 2
  let W' := shiftW W a b
  let p' := shiftVec a b p; let q' := shiftVec a b q; let r' := shiftVec a b r
  let ℓ' : Fin 3 → k := ![ℓ 0, ℓ 1, ℓ 0 * a + ℓ 1 * b + ℓ 2]
  have hℓ' : ℓ' ≠ 0 := by
    intro h0; apply hℓ; ext i
    have e0 : ℓ 0 = 0 := congrFun h0 0
    have e1 : ℓ 1 = 0 := congrFun h0 1
    have e2 : ℓ 0 * a + ℓ 1 * b + ℓ 2 = 0 := congrFun h0 2
    fin_cases i <;> simp [e0, e1] at e2 ⊢ <;> exact e2
  have hdot_shift : ∀ v : Fin 3 → k, dot3 ℓ' (shiftVec a b v) = dot3 ℓ v := by
    intro v; simp [dot3, ℓ', shiftVec]; ring
  have hr'_eq : ∀ i : Fin 3, r' i = r 2 * (![0, 0, 1] : Fin 3 → k) i := by
    intro i; fin_cases i <;> simp [r', shiftVec, a, b] <;> field_simp [hr2] <;> ring
  have hW'_r : wPoly W' ![0, 0, 1] = 0 := by
    have : r 2 ^ 3 * wPoly W' ![0, 0, 1] = 0 := by
      rw [← wPoly_smul, show (fun i => r 2 * ![0, 0, 1] i) = r' from (funext hr'_eq).symm,
          wPoly_shiftVec, hrW]
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hr2)
  have hG'_r : wGrad W' ![0, 0, 1] = 0 := by
    have h0' : wGrad W' r' = 0 := by
      ext i
      have hd : dot3 (wGrad W' r') (shiftVec a b (shiftVec (-a) (-b) (Pi.single i 1))) = 0 := by
        rw [wGrad_shiftVec_dot, hrG]; simp [dot3]
      rw [show shiftVec a b (shiftVec (-a) (-b) (Pi.single i 1)) = Pi.single i 1 by
        simpa using shiftVec_inv (-a) (-b) (Pi.single i 1)] at hd
      fin_cases i <;> simpa [dot3] using hd
    ext i
    have hi := congrFun h0' i
    have hsc : wGrad W' r' i = r 2 ^ 2 * wGrad W' ![0, 0, 1] i := by
      rw [show r' = fun j => r 2 * ![0, 0, 1] j from funext hr'_eq]
      fin_cases i <;> simp [wGrad] <;> ring
    rw [hsc] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero 2 hr2)
  have ha6 : W'.a₆ = 0 := by
    have := hW'_r; simp [wPoly] at this; exact this
  have ha4 : W'.a₄ = 0 := by
    have := congrFun hG'_r 0; simp [wGrad] at this; exact this
  have ha3 : W'.a₃ = 0 := by
    have := congrFun hG'_r 1; simp [wGrad] at this; exact this
  have hℓ'2 : ℓ' 2 = 0 := by
    have := hdot_shift r; rw [hℓr] at this
    rw [show shiftVec a b r = fun i => r 2 * ![0, 0, 1] i from funext hr'_eq] at this
    simp [dot3] at this
    first
      | exact this.resolve_right hr2
      | exact (mul_eq_zero.mp this).resolve_left hr2
      | exact this.resolve_left hr2
  have hp'W : wPoly W' p' = 0 := by rw [wPoly_shiftVec, hpW]
  have hq'W : wPoly W' q' = 0 := by rw [wPoly_shiftVec, hqW]
  have hp'G : wGrad W' p' ≠ 0 := wGrad_shiftVec_ne_zero W a b p hpG
  have hq'G : wGrad W' q' ≠ 0 := wGrad_shiftVec_ne_zero W a b q hqG
  have hℓ'p : dot3 ℓ' p' = 0 := by rw [hdot_shift, hℓp]
  have hℓ'q : dot3 ℓ' q' = 0 := by rw [hdot_shift, hℓq]
  -- Now `ℓ' = ![ℓ' 0, ℓ' 1, 0] ≠ 0`, and `a₃ = a₄ = a₆ = 0`.
  have hcubic : ∀ v : Fin 3 → k, wPoly W' v = 0 → dot3 ℓ' v = 0 →
      (v 0 = 0 ∧ v 1 = 0) ∨
      (ℓ' 1 ≠ 0 ∧ v 0 ≠ 0 ∧
        let lam := -(ℓ' 0 / ℓ' 1)
        v 1 = lam * v 0 ∧ v 0 = (lam ^ 2 + W'.a₁ * lam - W'.a₂) * v 2) ∨
      (ℓ' 1 = 0 ∧ v 0 = 0 ∧ v 2 = 0) := by
    intro v hvW hvℓ
    by_cases h1 : ℓ' 1 = 0
    · have h0 : ℓ' 0 ≠ 0 := by
        intro h00; apply hℓ'; ext i; fin_cases i <;> assumption
      have hv0 : v 0 = 0 := by
        simp [dot3, h1, hℓ'2] at hvℓ
        first
          | exact hvℓ.resolve_left h0
          | exact (mul_eq_zero.mp hvℓ).resolve_left h0
      have hvW' : v 1 ^ 2 * v 2 = 0 := by
        simpa [wPoly, hv0, ha3, ha4, ha6] using hvW
      rcases mul_eq_zero.mp hvW' with hy2 | hz
      · left; exact ⟨hv0, pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hy2⟩
      · right; right; exact ⟨h1, hv0, hz⟩
    · let lam := -(ℓ' 0 / ℓ' 1)
      have hv1 : v 1 = lam * v 0 := by
        simp [dot3, hℓ'2] at hvℓ
        apply mul_left_cancel₀ h1
        have hl : ℓ' 1 * (lam * v 0) = -(ℓ' 0 * v 0) := by
          dsimp only [lam]
          field_simp
          first | done | ring
        rw [hl]; linear_combination hvℓ
      by_cases hv0 : v 0 = 0
      · left; exact ⟨hv0, by simp [hv1, hv0]⟩
      · right; left; refine ⟨h1, hv0, hv1, ?_⟩
        have hfac : v 0 ^ 2 * ((lam ^ 2 + W'.a₁ * lam - W'.a₂) * v 2 - v 0) = 0 := by
          have := hvW; simp only [wPoly, hv1, ha3, ha4, ha6] at this; linear_combination this
        have := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hv0)
        linear_combination -this
  have hnot_sing : ∀ v : Fin 3 → k, wGrad W' v ≠ 0 → ¬(v 0 = 0 ∧ v 1 = 0) := by
    intro v hv ⟨h0, h1⟩; apply hv; ext i
    fin_cases i <;> simp [wGrad, h0, h1, ha3, ha4, ha6]
  have hp_c := (hcubic p' hp'W hℓ'p).resolve_left (hnot_sing p' hp'G)
  have hq_c := (hcubic q' hq'W hℓ'q).resolve_left (hnot_sing q' hq'G)
  rcases hcase with hcross | ⟨c, hc, hℓG⟩
  · -- Case (a): `p, q` linearly independent ⇒ `p', q'` linearly independent, contradiction!
    have hcross' : cross3 p' q' ≠ 0 := by
      intro h0; apply hcross
      have hlin : ∀ i, cross3 p q i = 0 := by
        have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
        simp [cross3, p', q', shiftVec] at e0 e1 e2
        intro i; fin_cases i <;> simp [cross3]
        · linear_combination e0
        · linear_combination e1
        · linear_combination e2 - a * e0 - b * e1
      exact funext hlin
    apply hcross'
    rcases hp_c with ⟨h1, hp0, hp1, hpx⟩ | ⟨h1, hp0, hp2⟩ <;>
    rcases hq_c with ⟨_, hq0, hq1, hqx⟩ | ⟨h1', hq0, hq2⟩
    · have hp2 : p' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hpx; exact hp0 hpx
      have hq2 : q' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hqx; exact hq0 hqx
      ext i; fin_cases i <;> simp [cross3, hp1, hq1, hpx, hqx] <;> ring
    · first | exact absurd h1' h1 | exact absurd h1 h1' | simp_all
    · first | exact absurd h1 ‹ℓ' 1 ≠ 0› | exact absurd ‹ℓ' 1 = 0› h1 | simp_all
    · ext i; fin_cases i <;> simp [cross3, hp0, hq0, hp2, hq2]
  · -- Case (b): `ℓ = c • wGrad W p` ⇒ `dot3 (wGrad W' p') ![0, 0, 1] = 0`, contradicting `x³ ≠ 0`!
    have hgz0 : wGrad W' p' 2 = 0 := by
      have h1 : dot3 ℓ' ![0, 0, 1] = 0 := by simp [dot3, hℓ'2]
      have h2 : dot3 ℓ' ![0, 0, 1] = dot3 ℓ (shiftVec (-a) (-b) ![0, 0, 1]) := by
        have := hdot_shift (shiftVec (-a) (-b) ![0, 0, 1]); rwa [(show shiftVec a b (shiftVec (-a) (-b) ![0, 0, 1]) = ![0, 0, 1] by simpa using shiftVec_inv (-a) (-b) ![0, 0, 1])] at this
      rw [h2] at h1
      have h3 : dot3 (wGrad W p) (shiftVec (-a) (-b) ![0, 0, 1]) = 0 := by
        have : c * dot3 (wGrad W p) (shiftVec (-a) (-b) ![0, 0, 1]) = 0 := by
          have h1c := h1
          simp only [dot3, hℓG] at h1c ⊢
          linear_combination h1c
        exact (mul_eq_zero.mp this).resolve_left hc
      rw [← wGrad_shiftVec_dot W a b p (shiftVec (-a) (-b) ![0, 0, 1]), (show shiftVec a b (shiftVec (-a) (-b) ![0, 0, 1]) = ![0, 0, 1] by simpa using shiftVec_inv (-a) (-b) ![0, 0, 1])] at h3
      simpa [dot3] using h3
    rcases hp_c with ⟨_, hp0, hp1, hpx⟩ | ⟨_, hp0, hp2⟩
    · have : wGrad W' p' 2 = p' 0 ^ 3 / p' 2 := by
        have hp2 : p' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hpx; exact hp0 hpx
        rw [eq_div_iff hp2]
        simp [wGrad, hp1, ha3, ha4, ha6]
        first
          | linear_combination (-(p' 0 ^ 2)) * hpx
          | linear_combination (p' 0 ^ 2) * hpx
          | linear_combination (-(p' 0 ^ 2) * p' 2) * hpx
          | linear_combination (p' 0 ^ 2 * p' 2) * hpx
      have hp2 : p' 2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hpx; exact hp0 hpx
      rw [this] at hgz0
      exact div_ne_zero (pow_ne_zero 3 hp0) hp2 hgz0
    · simp [wGrad, hp0, hp2, ha3, ha4, ha6] at hgz0
      have hp1 : p' 1 ≠ 0 := by
        intro h1; apply hp'G; ext i; fin_cases i <;> simp [wGrad, hp0, h1, hp2, ha3, ha4, ha6]
      exact hp1 hgz0

#print axioms Q4aProof.nonsingular_of_line_on_cubic

open scoped WeierstrassCurve.Projective in
/-- Reduction of the addition formula along any ring map, whenever equivalence of the images
reflects equivalence (the chord and doubling cases). Generic in `R`, `S`, `W`, `f`. -/
lemma add_map_of_reflect {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve.Projective R)
    (f : R →+* S) (P Q : Fin 3 → R) (h : (f ∘ P) ≈ (f ∘ Q) → P ≈ Q) :
    f ∘ W.add P Q = (W.map f).add (f ∘ P) (f ∘ Q) := by
  by_cases hK : P ≈ Q
  · have hk : (f ∘ P) ≈ (f ∘ Q) := by
      obtain ⟨u, hu⟩ := hK
      refine ⟨Units.map f.toMonoidHom u, ?_⟩
      rw [← hu]; funext i; simp [Units.smul_def]
    rw [WeierstrassCurve.Projective.add_of_equiv hK, WeierstrassCurve.Projective.add_of_equiv hk,
      WeierstrassCurve.Projective.map_dblXYZ]
  · have hk : ¬ (f ∘ P) ≈ (f ∘ Q) := fun h' => hK (h h')
    rw [WeierstrassCurve.Projective.add_of_not_equiv hK, WeierstrassCurve.Projective.add_of_not_equiv hk,
      WeierstrassCurve.Projective.map_addXYZ]

open scoped WeierstrassCurve.Projective in
/-- The sum representative chosen by equivalence after a ring map `f`: it maps to the sum over the target. -/
lemma add_map_by_equiv {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve.Projective R)
    (f : R →+* S) (P Q : Fin 3 → R) :
    f ∘ (if (f ∘ P) ≈ (f ∘ Q) then W.dblXYZ P else W.addXYZ P Q) = (W.map f).add (f ∘ P) (f ∘ Q) := by
  by_cases h : (f ∘ P) ≈ (f ∘ Q)
  · rw [if_pos h, WeierstrassCurve.Projective.add_of_equiv h, WeierstrassCurve.Projective.map_dblXYZ]
  · rw [if_neg h, WeierstrassCurve.Projective.add_of_not_equiv h, WeierstrassCurve.Projective.map_addXYZ]

open scoped WeierstrassCurve.Projective in
/-- The same representative pushed along a second ring map `g`, when `g` sees the same equivalence as `f`. -/
lemma add_map_by_equiv_second {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (W : WeierstrassCurve.Projective R) (f : R →+* S) (g : R →+* T) (P Q : Fin 3 → R)
    (h1 : (f ∘ P) ≈ (f ∘ Q) → (g ∘ P) ≈ (g ∘ Q)) (h2 : ¬ (f ∘ P) ≈ (f ∘ Q) → ¬ (g ∘ P) ≈ (g ∘ Q)) :
    g ∘ (if (f ∘ P) ≈ (f ∘ Q) then W.dblXYZ P else W.addXYZ P Q) = (W.map g).add (g ∘ P) (g ∘ Q) := by
  by_cases h : (f ∘ P) ≈ (f ∘ Q)
  · rw [if_pos h, WeierstrassCurve.Projective.add_of_equiv (h1 h), WeierstrassCurve.Projective.map_dblXYZ]
  · rw [if_neg h, WeierstrassCurve.Projective.add_of_not_equiv (h2 h), WeierstrassCurve.Projective.map_addXYZ]

open scoped WeierstrassCurve.Projective in
/-- Equivalence over the fraction field descends to equivalence over the ring for primitive representatives,
and is then carried by ANY ring map (the residue map included). The scaling unit `u` is the image of
`P j · (Q j)⁻¹`, and `u⁻¹` of `Q i · (P i)⁻¹`; injectivity makes their product 1 in the ring. -/
lemma equiv_map_of_field_equiv {R K T : Type*} [CommRing R] [Field K] [CommRing T]
    (f : R →+* K) (hf : Function.Injective f) (g : R →+* T) (P Q : Fin 3 → R)
    (hP : ∃ i, IsUnit (P i)) (hQ : ∃ j, IsUnit (Q j))
    (h : (f ∘ P) ≈ (f ∘ Q)) : (g ∘ P) ≈ (g ∘ Q) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨i, hi⟩ := hP
  obtain ⟨j, hj⟩ := hQ
  have hk : ∀ k, (u : K) * f (Q k) = f (P k) := fun k => by
    have := congrFun hu k
    simpa [Units.smul_def] using this
  have hfa : f (P j * ↑(hj.unit⁻¹)) = u := by
    have hQj : f (Q j) * f ↑(hj.unit⁻¹) = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
    rw [map_mul, ← hk j, mul_assoc, hQj, mul_one]
  have hfb : f (Q i * ↑(hi.unit⁻¹)) = ((u⁻¹ : Kˣ) : K) := by
    have hPi : f (P i) * f ↑(hi.unit⁻¹) = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
    have hQi : f (Q i) = ((u⁻¹ : Kˣ) : K) * f (P i) := by
      rw [← hk i, ← mul_assoc, Units.inv_mul, one_mul]
    rw [map_mul, hQi, mul_assoc, hPi, mul_one]
  have hab : (P j * ↑(hj.unit⁻¹)) * (Q i * ↑(hi.unit⁻¹)) = 1 :=
    hf (by rw [map_mul, hfa, hfb, map_one, Units.mul_inv])
  have hPQ : ∀ k, P k = (P j * ↑(hj.unit⁻¹)) * Q k := fun k => hf (by rw [map_mul, hfa, hk k])
  refine ⟨Units.map g.toMonoidHom ⟨P j * ↑(hj.unit⁻¹), Q i * ↑(hi.unit⁻¹), hab,
    by rw [mul_comm]; exact hab⟩, ?_⟩
  funext k
  simp [Units.smul_def, hPQ k, map_mul]

/-- A representative whose reduction is a nonsingular point has a unit coordinate (it is primitive). -/
lemma exists_isUnit_of_nonsingular_residue {R : Type*} [CommRing R] [IsLocalRing R]
    (W : WeierstrassCurve.Projective (IsLocalRing.ResidueField R)) (q : Fin 3 → R)
    (h : W.Nonsingular (fun x => IsLocalRing.residue R (q x))) : ∃ i, IsUnit (q i) := by
  by_contra hall
  push_neg at hall
  have hz : (fun x => IsLocalRing.residue R (q x)) = 0 := by
    funext k
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (hall k))
  rw [hz] at h
  simp [WeierstrassCurve.Projective.nonsingular_iff] at h

open scoped WeierstrassCurve.Projective in
/-- Over a field target: when the images are inequivalent the sum is the chord point `addXYZ`, so any
factorisation `addXYZ P Q = d • w` with `f d ≠ 0` gives the sum's class as the class of `f ∘ w`. -/
lemma add_eq_smul_of_not_equiv {R K : Type*} [CommRing R] [Field K] (W : WeierstrassCurve.Projective R)
    (f : R →+* K) (hf : Function.Injective f) (P Q w : Fin 3 → R) (d : R) (hd : d ≠ 0)
    (hPQ : ¬ (f ∘ P) ≈ (f ∘ Q)) (hdw : W.addXYZ P Q = d • w) :
    (W.map f).add (f ∘ P) (f ∘ Q) ≈ (f ∘ w) := by
  have hfd : f d ≠ 0 := (map_ne_zero_iff f hf).mpr hd
  refine ⟨Units.mk0 (f d) hfd, ?_⟩
  rw [WeierstrassCurve.Projective.add_of_not_equiv hPQ, WeierstrassCurve.Projective.map_addXYZ, hdw]
  funext i
  simp [Units.smul_def, map_mul]

/-- Over a discrete valuation ring every nonzero vector is a nonzero scalar times a PRIMITIVE vector:
factor each nonzero coordinate as unit · ϖⁿ and divide by the smallest power. -/
lemma exists_primitive_factor {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (z : Fin 3 → R) (hz : z ≠ 0) :
    ∃ (d : R) (w : Fin 3 → R), d ≠ 0 ∧ (∃ i, IsUnit (w i)) ∧ z = d • w := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hfac : ∀ i, z i ≠ 0 → ∃ (n : ℕ) (u : Rˣ), z i = ↑u * ϖ ^ n := fun i hi =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hϖ
  let S := Finset.univ.filter (fun i => z i ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hz
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let n : Fin 3 → ℕ := fun i => if hi : z i ≠ 0 then Classical.choose (hfac i hi) else 0
  let u : Fin 3 → Rˣ := fun i =>
    if hi : z i ≠ 0 then Classical.choose (Classical.choose_spec (hfac i hi)) else 1
  have hnu : ∀ i, z i ≠ 0 → z i = ↑(u i) * ϖ ^ n i := fun i hi => by
    simp only [n, u, dif_pos hi]
    exact Classical.choose_spec (Classical.choose_spec (hfac i hi))
  obtain ⟨i0, hi0S, hmin⟩ := S.exists_min_image n hS
  have hi0 : z i0 ≠ 0 := (Finset.mem_filter.mp hi0S).2
  refine ⟨ϖ ^ n i0, fun i => if z i = 0 then 0 else ↑(u i) * ϖ ^ (n i - n i0),
    pow_ne_zero _ hϖ.ne_zero, ⟨i0, ?_⟩, ?_⟩
  · simp only [if_neg hi0, Nat.sub_self, pow_zero, mul_one]
    exact (u i0).isUnit
  · funext i
    by_cases hi : z i = 0
    · simp [hi]
    · have hle : n i0 ≤ n i := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      simp only [Pi.smul_apply, smul_eq_mul, if_neg hi]
      rw [hnu i hi, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle]

open scoped WeierstrassCurve.Projective in
/-- The chord point of two nonsingular, inequivalent points (after a map to a field) is not the zero
vector: their sum over the field is nonsingular, and the zero vector never is. -/
lemma addXYZ_ne_zero_of_map {R K : Type*} [CommRing R] [Field K] (W : WeierstrassCurve.Projective R)
    (f : R →+* K) (P Q : Fin 3 → R) (hP : (W.map f).Nonsingular (f ∘ P))
    (hQ : (W.map f).Nonsingular (f ∘ Q)) (hPQ : ¬ (f ∘ P) ≈ (f ∘ Q)) : W.addXYZ P Q ≠ 0 := by
  intro h0
  have hn := WeierstrassCurve.Projective.nonsingular_add hP hQ
  rw [WeierstrassCurve.Projective.add_of_not_equiv hPQ, WeierstrassCurve.Projective.map_addXYZ, h0] at hn
  have hz : (f ∘ (0 : Fin 3 → R)) = 0 := by funext i; simp
  rw [hz] at hn
  simp [WeierstrassCurve.Projective.nonsingular_iff] at hn

/-- `Nonsingular` in Mathlib's sense is exactly `wPoly = 0` and a nonzero gradient `wGrad`. -/
lemma nonsingular_iff_wGrad {F : Type*} [CommRing F] (W : WeierstrassCurve.Projective F) (P : Fin 3 → F) :
    W.Nonsingular P ↔ wPoly W P = 0 ∧ wGrad W P ≠ 0 := by
  rw [WeierstrassCurve.Projective.nonsingular_iff, WeierstrassCurve.Projective.equation_iff]
  have hg : wGrad W P ≠ 0 ↔ (wGrad W P 0 ≠ 0 ∨ wGrad W P 1 ≠ 0 ∨ wGrad W P 2 ≠ 0) := by
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      exact h (funext fun i => by
        fin_cases i
        · exact hc.1
        · exact hc.2.1
        · exact hc.2.2)
    · rintro (h | h | h) h0 <;> simp [h0] at h
  rw [hg]
  first
    | rfl
    | (simp only [wPoly, wGrad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rfl)
    | simp [wPoly, wGrad]

open scoped WeierstrassCurve.Projective in
/-- A point on the integral cubic reduces onto the reduced cubic. -/
lemma wPoly_map_eq_zero {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve.Projective R)
    (g : R →+* S) (w : Fin 3 → R) (hw : wPoly W w = 0) : wPoly (W.map g) (fun i => g (w i)) = 0 := by
  rw [wPoly_map, hw, map_zero]

open scoped WeierstrassCurve.Projective in
/-- The primitive representative `w` of a nonzero chord sum `addXYZ P Q = d • w` lies on the cubic. -/
lemma wPoly_of_addXYZ_eq_smul {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    (W : WeierstrassCurve.Projective R) (f : R →+* K) (hf : Function.Injective f)
    (P Q w : Fin 3 → R) (d : R) (hd : d ≠ 0)
    (hP : (W.map f).Nonsingular (f ∘ P)) (hQ : (W.map f).Nonsingular (f ∘ Q))
    (hPQ : ¬ (f ∘ P) ≈ (f ∘ Q)) (hdw : W.addXYZ P Q = d • w) : wPoly W w = 0 := by
  have hn := WeierstrassCurve.Projective.nonsingular_add hP hQ
  rw [WeierstrassCurve.Projective.add_of_not_equiv hPQ, WeierstrassCurve.Projective.map_addXYZ, hdw] at hn
  have h1 := ((nonsingular_iff_wGrad _ _).mp hn).1
  have h2 : wPoly (W.map f) (fun i => f ((fun j => d * w j) i)) = 0 := h1
  rw [wPoly_map, wPoly_smul] at h2
  have h3 : d ^ 3 * wPoly W w = 0 := (map_eq_zero_iff f hf).mp h2
  exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hd)

/-- The third point of the chord lies on the chord: a polynomial identity with no curve equation
(checked by sympy, `rs24/chord_identity.py`: the expansion is identically zero). -/
lemma dot3_cross3_negVec_addXYZ {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R)
    (P Q : Fin 3 → R) : dot3 (cross3 P Q) (negVec W (W.addXYZ P Q)) = 0 := by
  first
    | (simp only [dot3, cross3, negVec, WeierstrassCurve.Projective.addXYZ, WeierstrassCurve.Projective.addY,
        WeierstrassCurve.Projective.negY, WeierstrassCurve.Projective.addX, WeierstrassCurve.Projective.negAddY,
        WeierstrassCurve.Projective.addZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; ring)
    | (simp [dot3, cross3, negVec, WeierstrassCurve.Projective.addXYZ, WeierstrassCurve.Projective.addY,
        WeierstrassCurve.Projective.negY, WeierstrassCurve.Projective.addX, WeierstrassCurve.Projective.negAddY,
        WeierstrassCurve.Projective.addZ]; ring)

/-- Over a domain, the primitive representative `w` of `addXYZ P Q = d • w` has its negation on the chord. -/
lemma dot3_chord_primitive {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve.Projective R)
    (P Q w : Fin 3 → R) (d : R) (hd : d ≠ 0) (hdw : W.addXYZ P Q = d • w) :
    dot3 (cross3 P Q) (negVec W w) = 0 := by
  have h := dot3_cross3_negVec_addXYZ W P Q
  rw [hdw] at h
  have h2 : dot3 (cross3 P Q) (negVec W (d • w)) = d * dot3 (cross3 P Q) (negVec W w) := by
    simp only [dot3, negVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [h2] at h
  exact (mul_eq_zero.mp h).resolve_left hd

open scoped WeierstrassCurve.Projective in
/-- Third point on the tangent from the integral chord: the primitive chord through `q1, q2` carries `-w`;
if its reduction is a multiple of the tangent at the reduction of `q1`, then `-w̄` lies on that tangent. -/
lemma third_on_tangent_of_chord {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (W : WeierstrassCurve.Projective R) (q1 q2 w : Fin 3 → R)
    (hchord : dot3 (cross3 q1 q2) (negVec W w) = 0) (hcz : cross3 q1 q2 ≠ 0)
    (htangent : ∀ (ℓ0 : Fin 3 → R) (e : R), e ≠ 0 → (∃ i, IsUnit (ℓ0 i)) → cross3 q1 q2 = e • ℓ0 →
      ∃ c : IsLocalRing.ResidueField R, ∀ i, IsLocalRing.residue R (ℓ0 i) =
        c * wGrad (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (q1 x)) i) :
    dot3 (wGrad (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (q1 x)))
      (negVec (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (w x))) = 0 := by
  classical
  obtain ⟨e, ℓ0, he0, ⟨j, hj⟩, hce⟩ := exists_primitive_factor _ hcz
  have hℓw : dot3 ℓ0 (negVec W w) = 0 := by
    have h := hchord
    rw [hce] at h
    have h' : dot3 (e • ℓ0) (negVec W w) = e * dot3 ℓ0 (negVec W w) := by
      simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring
    rw [h'] at h
    exact (mul_eq_zero.mp h).resolve_left he0
  have hred : dot3 (fun i => IsLocalRing.residue R (ℓ0 i))
      (negVec (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (w x))) = 0 := by
    have h := congrArg (IsLocalRing.residue R) hℓw
    rw [map_zero] at h
    rw [← h]
    first | (simp [dot3, negVec]) | (simp [dot3, negVec]; ring)
  obtain ⟨c, hc⟩ := htangent ℓ0 e he0 ⟨j, hj⟩ hce
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h := hc j
    rw [zero_mul] at h
    exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h) hj
  have hfun : (fun i => IsLocalRing.residue R (ℓ0 i)) = fun i =>
      c * wGrad (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (q1 x)) i := funext hc
  rw [hfun] at hred
  have h2 : dot3 (fun i => c * wGrad (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (q1 x)) i)
      (negVec (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (w x))) =
      c * dot3 (wGrad (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (q1 x)))
      (negVec (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (w x))) := by
    simp only [dot3]; ring
  rw [h2] at hred
  exact (mul_eq_zero.mp hred).resolve_left hc0

open scoped WeierstrassCurve.Projective in
/-- Over a field, two nonzero vectors with vanishing cross product are projectively equivalent. -/
lemma equiv_of_cross3_eq_zero {K : Type*} [Field K] {p q : Fin 3 → K} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : cross3 p q = 0) : p ≈ q := by
  have h0 : p 1 * q 2 - p 2 * q 1 = 0 := by simpa [cross3] using congrFun h 0
  have h1 : p 2 * q 0 - p 0 * q 2 = 0 := by simpa [cross3] using congrFun h 1
  have h2 : p 0 * q 1 - p 1 * q 0 = 0 := by simpa [cross3] using congrFun h 2
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hq (funext hc)
  have key : ∀ j, p j * q i = p i * q j := by
    intro j
    fin_cases i <;> fin_cases j <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
      first | ring | linear_combination h0 | linear_combination (-1 : K) * h0 | linear_combination h1 |
        linear_combination (-1 : K) * h1 | linear_combination h2 | linear_combination (-1 : K) * h2
  have hpi : p i ≠ 0 := by
    intro hpi0
    apply hp
    funext j
    have hj := key j
    rw [hpi0, zero_mul] at hj
    simpa [hi] using hj
  refine ⟨Units.mk0 (p i / q i) (div_ne_zero hpi hi), ?_⟩
  show Units.mk0 (p i / q i) (div_ne_zero hpi hi) • q = p
  funext j
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  field_simp
  first | linear_combination key j | linear_combination (-1 : K) * key j

open scoped WeierstrassCurve.Projective in
/-- The integral chord through two points that stay inequivalent over the fraction field is nonzero. -/
lemma cross3_ne_zero_of_map {R K : Type*} [CommRing R] [Field K] (W : WeierstrassCurve.Projective R)
    (f : R →+* K) (P Q : Fin 3 → R) (hP : (W.map f).Nonsingular (f ∘ P))
    (hQ : (W.map f).Nonsingular (f ∘ Q)) (hPQ : ¬ (f ∘ P) ≈ (f ∘ Q)) : cross3 P Q ≠ 0 := by
  intro hc
  apply hPQ
  have hP0 : f ∘ P ≠ 0 := by
    intro h0
    rw [h0] at hP
    simp [WeierstrassCurve.Projective.nonsingular_iff] at hP
  have hQ0 : f ∘ Q ≠ 0 := by
    intro h0
    rw [h0] at hQ
    simp [WeierstrassCurve.Projective.nonsingular_iff] at hQ
  apply equiv_of_cross3_eq_zero hP0 hQ0
  have hmap : cross3 (f ∘ P) (f ∘ Q) = f ∘ cross3 P Q := by
    funext i
    fin_cases i <;> simp [cross3]
  rw [hmap, hc]
  funext i
  simp

open scoped WeierstrassCurve.Projective in
/-- Tangent case: the chord scale `d` of `addXYZ q1 q2 = d • w` (w primitive) lies in the maximal ideal,
because over the residue field the chord sum of two equivalent points is the zero vector. -/
lemma residue_d_eq_zero_of_tangent {R : Type*} [CommRing R] [IsLocalRing R]
    (W : WeierstrassCurve.Projective R) (q1 q2 w : Fin 3 → R) (d : R) (hw : ∃ i, IsUnit (w i))
    (hdw : W.addXYZ q1 q2 = d • w)
    (htan : ((IsLocalRing.residue R) ∘ q1) ≈ ((IsLocalRing.residue R) ∘ q2)) :
    IsLocalRing.residue R d = 0 := by
  obtain ⟨u, hu⟩ := htan
  have hu0 : u • ((IsLocalRing.residue R) ∘ q2) = (IsLocalRing.residue R) ∘ q1 := hu
  have hu' : (u : IsLocalRing.ResidueField R) • ((IsLocalRing.residue R) ∘ q2) =
      (IsLocalRing.residue R) ∘ q1 := by rw [← Units.smul_def]; exact hu0
  have h1 : (W.map (IsLocalRing.residue R)).addXYZ ((IsLocalRing.residue R) ∘ q1)
      ((IsLocalRing.residue R) ∘ q2) = (IsLocalRing.residue R) ∘ W.addXYZ q1 q2 := by
    rw [WeierstrassCurve.Projective.map_addXYZ]
  rw [hdw, ← hu'] at h1
  have h2 : (W.map (IsLocalRing.residue R)).addXYZ ((u : IsLocalRing.ResidueField R) • ((IsLocalRing.residue R) ∘ q2))
      ((IsLocalRing.residue R) ∘ q2) = 0 := by
    have h := WeierstrassCurve.Projective.addXYZ_smul (W' := W.map (IsLocalRing.residue R))
      ((IsLocalRing.residue R) ∘ q2) ((IsLocalRing.residue R) ∘ q2) (u : IsLocalRing.ResidueField R) 1
    rw [one_smul, WeierstrassCurve.Projective.addXYZ_self] at h
    rw [h]
    funext i
    fin_cases i <;> simp
  rw [h2] at h1
  obtain ⟨i, hi⟩ := hw
  have h3 := congrFun h1 i
  simp only [Pi.zero_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul] at h3
  have hwi : IsLocalRing.residue R (w i) ≠ 0 := by
    intro h
    exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h) hi
  exact (mul_eq_zero.mp h3.symm).resolve_right hwi


/-- Taylor at a point of the cubic: if `u • p + d • δ` is also on the cubic and `d ≠ 0` (domain), then
`u² ⟨∇p, δ⟩` is divisible by `d`. In the tangent case `d ∈ 𝔪`, so `∇p̄ ⊥ δ̄`. -/
lemma taylor_tangent_dvd {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve.Projective R)
    (u d : R) (p δ : Fin 3 → R) (hd : d ≠ 0) (hp : wPoly W p = 0)
    (hq : wPoly W (fun i => u * p i + d * δ i) = 0) :
    ∃ Q : R, u ^ 2 * dot3 (wGrad W p) δ = -(d * Q) := by
  obtain ⟨Q, hQ⟩ := taylor_wPoly W u d p δ
  refine ⟨Q, ?_⟩
  rw [hq, hp, mul_zero, zero_add] at hQ
  have h : d * (u ^ 2 * dot3 (wGrad W p) δ + d * Q) = 0 := by linear_combination -hQ
  have h2 := (mul_eq_zero.mp h).resolve_left hd
  linear_combination h2

open scoped WeierstrassCurve.Projective in
/-- Tangent case of VII.2.1 over the residue field: two smooth points `p ≈ q`, and a point `s` on the
cubic whose negation lies on the tangent at `p`; then `s` is smooth. -/
lemma nonsingular_third_of_tangent {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    {p q s : Fin 3 → k} (hp : W.Nonsingular p) (hq : W.Nonsingular q) (hpq : p ≈ q)
    (hsW : wPoly W s = 0) (hs0 : s ≠ 0)
    (hst : dot3 (wGrad W p) (negVec W s) = 0) : W.Nonsingular s := by
  rw [nonsingular_iff_wGrad] at hp hq ⊢
  refine ⟨hsW, ?_⟩
  have hn0 : negVec W s ≠ 0 := by
    intro h
    apply hs0
    have h0 : s 0 = 0 := by simpa [negVec] using congrFun h 0
    have h2 : s 2 = 0 := by simpa [negVec] using congrFun h 2
    have h1 : s 1 = 0 := by simpa [negVec, h0, h2] using congrFun h 1
    funext i
    fin_cases i <;> first | assumption | simp [h0, h1, h2] | simp_all
  have he : dot3 (wGrad W p) p = 0 := by rw [euler_wPoly, hp.1, mul_zero]
  have hqt : dot3 (wGrad W p) q = 0 := by
    obtain ⟨u, hu⟩ := hpq
    have h1 : dot3 (wGrad W p) (u • q) = (u : k) * dot3 (wGrad W p) q := by
      simp only [dot3, Pi.smul_apply, Units.smul_def, smul_eq_mul]; ring
    have hu' : u • q = p := hu
    rw [hu', he] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left u.ne_zero
  have h := nonsingular_of_line_on_cubic W hp.2 hp.1 hp.2 hq.1 hq.2
    (by rw [wPoly_negVec]; exact hsW) hn0 he hqt hst
    (Or.inr ⟨1, one_ne_zero, fun i => (one_mul _).symm⟩)
  have h' := wGrad_negVec_ne_zero W _ h
  rwa [negVec_negVec] at h'

/-- The reduced chord is the tangent: a nonzero line through a smooth point `p` that also kills a direction
`δ` independent of `p` with `∇p ⊥ δ` is a multiple of the tangent `∇p`. -/
lemma tangent_of_direction {k : Type*} [Field k] (W : WeierstrassCurve.Projective k) {p ℓ δ : Fin 3 → k}
    (hp : W.Nonsingular p) (hℓ : ℓ ≠ 0) (hℓp : dot3 ℓ p = 0) (hind : cross3 p δ ≠ 0)
    (hℓδ : dot3 ℓ δ = 0) (hgδ : dot3 (wGrad W p) δ = 0) :
    ∃ c : k, ∀ i, ℓ i = c * wGrad W p i := by
  rw [nonsingular_iff_wGrad] at hp
  obtain ⟨c, _, hc⟩ := eq_smul_of_dot3_eq_zero_ne hind hℓp hℓδ hℓ
    (by rw [euler_wPoly, hp.1, mul_zero]) hgδ hp.2
  exact ⟨c, hc⟩

/-- A point whose image under an injective map to a field is nonsingular lies on the integral cubic. -/
lemma wPoly_of_map_nonsingular {R K : Type*} [CommRing R] [Field K] (W : WeierstrassCurve.Projective R)
    (f : R →+* K) (hf : Function.Injective f) (P : Fin 3 → R) (hP : (W.map f).Nonsingular (f ∘ P)) :
    wPoly W P = 0 := by
  have h1 := ((nonsingular_iff_wGrad _ _).mp hP).1
  have h2 : wPoly (W.map f) (fun i => f (P i)) = 0 := h1
  rw [wPoly_map] at h2
  exact (map_eq_zero_iff f hf).mp h2

open scoped WeierstrassCurve.Projective in
/-- Silverman VII.2.1, tangent case, the line: when `q1, q2` reduce to the same smooth point `p̄`, the
reduction of the primitive chord `ℓ0` (with `cross3 q1 q2 = e • ℓ0`) is a multiple of the tangent `∇p̄`.
BAC-CAB gives `(q1·y) q2 = (q2·y) q1 + e (ℓ0 × y)`; Taylor at `q1` and `e ∈ 𝔪` give `∇p̄ ⊥ (ℓ0 × y)‾`. -/
lemma reduced_chord_is_tangent {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    (W : WeierstrassCurve.Projective R) (q1 q2 : Fin 3 → R)
    (hq1 : (W.map (IsLocalRing.residue R)).Nonsingular (fun x => IsLocalRing.residue R (q1 x)))
    (hq1W : wPoly W q1 = 0) (hq2W : wPoly W q2 = 0)
    (htan : ((IsLocalRing.residue R) ∘ q1) ≈ ((IsLocalRing.residue R) ∘ q2))
    (ℓ0 : Fin 3 → R) (e : R) (he0 : e ≠ 0) (hℓ0 : ∃ i, IsUnit (ℓ0 i)) (hce : cross3 q1 q2 = e • ℓ0) :
    ∃ c : IsLocalRing.ResidueField R, ∀ i, IsLocalRing.residue R (ℓ0 i) =
      c * wGrad (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (q1 x)) i := by
  classical
  obtain ⟨j, hj⟩ := hℓ0
  have hlj : IsLocalRing.residue R (ℓ0 j) ≠ 0 := fun h =>
    (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h) hj
  have h0 : q1 1 * q2 2 - q1 2 * q2 1 = e * ℓ0 0 := by simpa [cross3] using congrFun hce 0
  have h1 : q1 2 * q2 0 - q1 0 * q2 2 = e * ℓ0 1 := by simpa [cross3] using congrFun hce 1
  have h2 : q1 0 * q2 1 - q1 1 * q2 0 = e * ℓ0 2 := by simpa [cross3] using congrFun hce 2
  have hq1ne : (fun x => IsLocalRing.residue R (q1 x)) ≠ 0 := by
    intro h0'
    rw [h0'] at hq1
    simp [WeierstrassCurve.Projective.nonsingular_iff] at hq1
  obtain ⟨i, hi⟩ : ∃ i, IsLocalRing.residue R (q1 i) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hq1ne (funext hc)
  obtain ⟨u, hu⟩ := htan
  have huq : u • ((IsLocalRing.residue R) ∘ q2) = (IsLocalRing.residue R) ∘ q1 := hu
  have hu0 : ∀ m, (u : IsLocalRing.ResidueField R) * IsLocalRing.residue R (q2 m) =
      IsLocalRing.residue R (q1 m) := by
    intro m
    have h := congrFun huq m
    simpa [Units.smul_def] using h
  -- e reduces to zero: the reduced chord of two equivalent points vanishes
  have hre : IsLocalRing.residue R e = 0 := by
    have hcj : IsLocalRing.residue R (cross3 q1 q2 j) = 0 := by
      fin_cases j <;> simp [cross3, ← hu0] <;> ring
    rw [hce] at hcj
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hcj
    exact (mul_eq_zero.mp hcj).resolve_right hlj
  -- the direction x = ℓ0 × y with y = e_i
  set y : Fin 3 → R := Pi.single i 1 with hydef
  have hy1 : dot3 q1 y = q1 i := by
    rw [hydef]; fin_cases i <;> simp [dot3]
  have hy2 : dot3 q2 y = q2 i := by
    rw [hydef]; fin_cases i <;> simp [dot3]
  set x : Fin 3 → R := cross3 ℓ0 y with hxdef
  have hkey : (fun m => dot3 q2 y * q1 m + e * x m) = fun m => dot3 q1 y * q2 m := by
    funext m
    rw [hxdef]
    fin_cases m <;> simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | linear_combination (-(y 2)) * h1 + y 1 * h2
        | linear_combination y 2 * h1 - y 1 * h2
        | linear_combination (-(y 0)) * h2 + y 2 * h0
        | linear_combination y 0 * h2 - y 2 * h0
        | linear_combination (-(y 1)) * h0 + y 0 * h1
        | linear_combination y 1 * h0 - y 0 * h1
  have hw : wPoly W (fun m => dot3 q2 y * q1 m + e * x m) = 0 := by
    rw [hkey, wPoly_smul, hq2W, mul_zero]
  obtain ⟨Q, hQ⟩ := taylor_tangent_dvd W (dot3 q2 y) e q1 x he0 hq1W hw
  have hred := congrArg (IsLocalRing.residue R) hQ
  simp only [map_mul, map_pow, map_neg, hre, zero_mul, neg_zero] at hred
  have hq2y : IsLocalRing.residue R (dot3 q2 y) ≠ 0 := by
    rw [hy2]
    intro h
    apply hi
    rw [← hu0 i, h, mul_zero]
  have hgx : IsLocalRing.residue R (dot3 (wGrad W q1) x) = 0 :=
    (mul_eq_zero.mp hred).resolve_left (pow_ne_zero 2 hq2y)
  have hmapdot : ∀ a b : Fin 3 → R, IsLocalRing.residue R (dot3 a b) =
      dot3 (fun t => IsLocalRing.residue R (a t)) (fun t => IsLocalRing.residue R (b t)) := by
    intro a b
    simp [dot3]
  have hgrad : (fun t => IsLocalRing.residue R (wGrad W q1 t)) =
      wGrad (W.map (IsLocalRing.residue R)) (fun x => IsLocalRing.residue R (q1 x)) := by
    funext t
    rw [wGrad_map]
  have hℓq1 : dot3 ℓ0 q1 = 0 := by
    have h := dot3_cross3_left q1 q2
    rw [hce] at h
    have h' : e * dot3 ℓ0 q1 = 0 := by
      rw [← h]; simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring
    exact (mul_eq_zero.mp h').resolve_left he0
  have hq1ℓ : dot3 q1 ℓ0 = 0 := by
    simp only [dot3] at hℓq1 ⊢; linear_combination hℓq1
  refine tangent_of_direction (W.map (IsLocalRing.residue R)) hq1
    (δ := fun t => IsLocalRing.residue R (x t)) ?_ ?_ ?_ ?_ ?_
  · intro h
    apply hlj
    simpa using congrFun h j
  · rw [← hmapdot, hℓq1, map_zero]
  · intro h
    have hc : cross3 q1 x = dot3 q1 y • ℓ0 - dot3 q1 ℓ0 • y := by
      rw [hxdef]
      funext m
      fin_cases m <;> simp [cross3, dot3] <;> ring
    have hj2 := congrFun h j
    have hmapc : cross3 (fun t => IsLocalRing.residue R (q1 t)) (fun t => IsLocalRing.residue R (x t)) j =
        IsLocalRing.residue R (cross3 q1 x j) := by
      fin_cases j <;> simp [cross3]
    rw [hmapc, hc] at hj2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hq1ℓ, zero_mul, sub_zero, map_mul, hy1,
      Pi.zero_apply] at hj2
    exact (mul_ne_zero hi hlj) hj2
  · rw [← hmapdot]
    have hlx : dot3 ℓ0 x = 0 := by
      rw [hxdef]
      simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hlx, map_zero]
  · rw [← hgrad, ← hmapdot]
    exact hgx

/-- Over a field, a nonzero point of a cubic with nonzero discriminant is smooth. -/
lemma smooth_of_good {k : Type*} [Field k] (W : WeierstrassCurve.Projective k) (hΔ : W.Δ ≠ 0)
    {s : Fin 3 → k} (hsW : wPoly W s = 0) (hs0 : s ≠ 0) : W.Nonsingular s := by
  by_cases hz : s 2 = 0
  · have hx : s 0 = 0 := by
      have h : -(s 0 ^ 3) = 0 := by simpa [wPoly, hz] using hsW
      exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (neg_eq_zero.mp h)
    have hy : s 1 ≠ 0 := by
      intro hy
      apply hs0
      funext i
      fin_cases i <;> simp [hx, hy, hz]
    rw [nonsingular_iff_wGrad]
    refine ⟨hsW, fun h => hy ?_⟩
    have h2 := congrFun h 2
    simpa [wGrad, hx, hz] using h2
  · have heq : W.Equation s := by
      rw [WeierstrassCurve.Projective.equation_iff]
      exact hsW
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz]
    rw [WeierstrassCurve.Projective.equation_of_Z_ne_zero hz] at heq
    exact (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq

open scoped WeierstrassCurve.Projective in
/-- Good reduction: every point of `E(K)` lies in `E₀(K)`. Clear denominators, take the primitive factor; its
reduction is a nonzero point of the reduced cubic, whose discriminant is a unit, so it is smooth. -/
lemma E0_all_of_good {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve.Projective R) (hg : IsUnit W.Δ)
    (P : (W⁄K).Point) : P ∈ W.nonsingularReduction K := by
  classical
  obtain ⟨p, hp⟩ := Quotient.exists_rep P.point
  have hpn : (W⁄K).Nonsingular p := by
    have h := P.nonsingular
    rw [← hp] at h
    exact (WeierstrassCurve.Projective.nonsingularLift_iff _).mp h
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [WeierstrassCurve.Projective.nonsingular_iff] at hpn
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) p
  have hb' : ∀ i, ∃ zi : R, algebraMap R K zi = (b : R) • p i := fun i => RingHom.mem_rangeS.mp (hb i)
  choose z hz using hb'
  have hbK : algebraMap R K (b : R) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hz0 : z ≠ 0 := by
    intro h0
    apply hp0
    funext i
    have h := hz i
    rw [h0, Pi.zero_apply, map_zero, Algebra.smul_def] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hbK
  obtain ⟨d, q, hd0, hqp, hzq⟩ := exists_primitive_factor z hz0
  have hdK : algebraMap R K d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd0)
  have hcK : algebraMap R K (b : R) / algebraMap R K d ≠ 0 := div_ne_zero hbK hdK
  have hqp' : (Units.mk0 _ hcK) • p = (algebraMap R K <| q ·) := by
    funext i
    have h1 := hz i
    rw [hzq, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def] at h1
    simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
    field_simp
    first | linear_combination h1 | linear_combination (-1 : K) * h1
  have hq : P.point = ⟦(algebraMap R K <| q ·)⟧ := by
    rw [← hp]
    exact (Quotient.sound (show (algebraMap R K <| q ·) ≈ p from ⟨Units.mk0 _ hcK, hqp'⟩)).symm
  refine ⟨q, hq, ?_⟩
  have hn : (W.map (algebraMap R K)).Nonsingular (algebraMap R K ∘ q) := by
    have h := P.nonsingular
    rw [hq] at h
    exact (WeierstrassCurve.Projective.nonsingularLift_iff _).mp h
  have hqW : wPoly W q = 0 :=
    wPoly_of_map_nonsingular W (algebraMap R K) (IsFractionRing.injective R K) q hn
  have hq0 : (IsLocalRing.residue R <| q ·) ≠ 0 := by
    obtain ⟨i, hi⟩ := hqp
    intro h
    have h' := congrFun h i
    exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h') hi
  have hqW' : wPoly (W.map (IsLocalRing.residue R)) (IsLocalRing.residue R <| q ·) = 0 := by
    rw [wPoly_map, hqW, map_zero]
  have hΔ : (W.map (IsLocalRing.residue R)).Δ ≠ 0 := by
    first
      | (rw [WeierstrassCurve.map_Δ]; exact (hg.map (IsLocalRing.residue R)).ne_zero)
      | (erw [WeierstrassCurve.map_Δ]; exact (hg.map (IsLocalRing.residue R)).ne_zero)
      | (simp only [WeierstrassCurve.Projective.map, WeierstrassCurve.map_Δ]; exact (hg.map (IsLocalRing.residue R)).ne_zero)
  exact smooth_of_good _ hΔ hqW' hq0

open scoped WeierstrassCurve.Projective in
/-- The component group `E(K)/E₀(K)` is finite: trivial at good reduction (every point is in `E₀`); the bad
primes are the remaining case. -/
lemma finite_E0_quotient {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve.Projective R) (H : AddSubgroup (W⁄K).Point)
    (hH : ∀ P, P ∈ H ↔ P ∈ W.nonsingularReduction K)
    (hbad : ¬ IsUnit W.Δ → Finite ((W⁄K).Point ⧸ H)) : Finite ((W⁄K).Point ⧸ H) := by
  by_cases hg : IsUnit W.Δ
  · have hall : ∀ P, P ∈ H := fun P => (hH P).mpr (E0_all_of_good W hg P)
    haveI : Subsingleton ((W⁄K).Point ⧸ H) := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
      exact QuotientAddGroup.eq.mpr (hall _)⟩
    exact Finite.of_subsingleton
  · exact hbad hg


/-! ### Section 2: DVR topology helpers (using only compactness + finite residue field) -/

section DVR
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [Finite (IsLocalRing.ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

/-- Principal ideal `π^m R` as a set. -/
def piPow (π : R) (m : ℕ) : Set R := {x | ∃ y, x = π ^ m * y}

lemma piPow_eq_range (π : R) (m : ℕ) : piPow π m = Set.range fun y : R => π ^ m * y := by
  ext x; simp [piPow, eq_comm]

lemma piPow_mem_iff {π : R} (m : ℕ) (x : R) :
    x ∈ piPow π m ↔ x ∈ Ideal.span ({π ^ m} : Set R) := by
  simp only [piPow, Set.mem_setOf_eq, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]

lemma isClosed_piPow (π : R) (m : ℕ) : IsClosed (piPow π m) := by
  rw [piPow_eq_range]; exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

lemma exists_finset_coset_reps {π : R} (hπ : Irreducible π) :
    ∀ m : ℕ, ∃ F : Finset R, ∀ x : R, ∃ r ∈ F, x - r ∈ piPow π m := by
  intro m
  induction m with
  | zero =>
    exact ⟨{0}, fun x => ⟨0, Finset.mem_singleton_self 0, ⟨x, by simp⟩⟩⟩
  | succ m ih =>
    obtain ⟨F, hF⟩ := ih
    letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    let R0 : Finset R := Finset.univ.image (Function.surjInv IsLocalRing.residue_surjective)
    have hR0 : ∀ y : R, ∃ s ∈ R0, y - s ∈ piPow π 1 := by
      intro y
      let s := Function.surjInv IsLocalRing.residue_surjective (IsLocalRing.residue R y)
      refine ⟨s, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [piPow_mem_iff, pow_one, ← hπ.maximalIdeal_eq]
      exact (IsLocalRing.residue_eq_zero_iff (y - s)).mp (by
        simp [map_sub, s, Function.surjInv_eq IsLocalRing.residue_surjective])
    refine ⟨F.biUnion fun r => R0.image fun s => r + π ^ m * s, fun x => ?_⟩
    obtain ⟨r, hr, y, hy⟩ := hF x
    obtain ⟨s, hs, z, hz⟩ := hR0 y
    refine ⟨r + π ^ m * s,
      Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image_of_mem _ hs⟩, ⟨z, ?_⟩⟩
    calc x - (r + π ^ m * s) = (x - r) - π ^ m * s := by ring
      _ = π ^ m * (y - s) := by rw [hy]; ring
      _ = π ^ m * (π ^ 1 * z) := by rw [hz]
      _ = π ^ (m + 1) * z := by rw [pow_succ]; ring

lemma isOpen_coset_piPow (π : R) (m : ℕ) (a : R) (hO : IsOpen (piPow π m)) :
    IsOpen ((a + ·) '' piPow π m) := by
  have : (a + ·) '' piPow π m = (fun x => x - a) ⁻¹' piPow π m := by
    ext x; constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by ring⟩
    · rintro ⟨y, hy⟩; exact ⟨π ^ m * y, ⟨y, rfl⟩, by linear_combination -hy⟩
  rw [this]
  exact hO.preimage (continuous_id.sub continuous_const)

lemma isOpen_piPow {π : R} (hπ : Irreducible π) (m : ℕ) : IsOpen (piPow π m) := by
  obtain ⟨F, hF⟩ := exists_finset_coset_reps hπ m
  have hcompl : (piPow π m)ᶜ =
      ⋃ r ∈ F.filter (fun r => r ∉ piPow π m), (fun y : R => r + π ^ m * y) '' Set.univ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter, Set.mem_image,
      Set.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨r, hr, y, hy⟩ := hF x
      refine ⟨r, ⟨hr, ?_⟩, y, by linear_combination -hy⟩
      intro hrp; apply hx
      obtain ⟨w, hw⟩ := hrp
      exact ⟨w + y, by linear_combination hy + hw⟩
    · rintro ⟨r, ⟨_, hrp⟩, y, rfl⟩ hx
      apply hrp
      obtain ⟨w, hw⟩ := hx
      exact ⟨w - y, by linear_combination hw⟩
  rw [← isClosed_compl_iff, hcompl]
  exact isClosed_biUnion_finset fun r _ =>
    (isCompact_univ.image (continuous_const.add (continuous_const.mul continuous_id))).isClosed

lemma isUnit_iff_not_mem_piPow_one {π : R} (hπ : Irreducible π) (x : R) :
    IsUnit x ↔ x ∉ piPow π 1 := by
  rw [piPow_mem_iff, pow_one, ← hπ.maximalIdeal_eq]
  exact IsLocalRing.notMem_maximalIdeal.symm

lemma isClosed_isUnit {π : R} (hπ : Irreducible π) : IsClosed {x : R | IsUnit x} := by
  have : {x : R | IsUnit x} = (piPow π 1)ᶜ := Set.ext (isUnit_iff_not_mem_piPow_one hπ)
  rw [this]; exact (isOpen_piPow hπ 1).isClosed_compl

lemma isOpen_isUnit {π : R} (hπ : Irreducible π) : IsOpen {x : R | IsUnit x} := by
  have : {x : R | IsUnit x} = (piPow π 1)ᶜ := Set.ext (isUnit_iff_not_mem_piPow_one hπ)
  rw [this]; exact (isClosed_piPow π 1).isOpen_compl

lemma continuous_residue {π : R} (hπ : Irreducible π) :
    @Continuous R (IsLocalRing.ResidueField R) _ ⊥ (IsLocalRing.residue R) := by
  letI : TopologicalSpace (IsLocalRing.ResidueField R) := ⊥
  haveI : DiscreteTopology (IsLocalRing.ResidueField R) := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro c
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
  have : IsLocalRing.residue R ⁻¹' {IsLocalRing.residue R r} =
      (r + ·) '' piPow π 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, piPow]
    rw [show IsLocalRing.residue R x = IsLocalRing.residue R r ↔
        IsLocalRing.residue R (x - r) = 0 by simp [map_sub, sub_eq_zero]]
    rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton,
        dvd_iff_exists_eq_mul_right]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨π * y, ⟨y, by ring⟩, by linear_combination -hy⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by ring⟩
  rw [this]
  exact isOpen_coset_piPow π 1 r (isOpen_piPow hπ 1)

/-- Dividing a continuous map `f : X → R` taking values in `π^m R` by `π^m` is continuous. -/
lemma continuous_div_piPow {X : Type*} [TopologicalSpace X] {π : R} (hπ : Irreducible π)
    (m : ℕ) {f g : X → R} (hf : Continuous f) (hfg : ∀ x, f x = π ^ m * g x) :
    Continuous g := by
  let φ : R → piPow π m := fun y => ⟨π ^ m * y, ⟨y, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero) (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, y, rfl⟩; exact ⟨y, rfl⟩
  have hcont : Continuous φ := (continuous_const.mul continuous_id).subtype_mk _
  let e : R ≃ₜ piPow π m :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij) hcont)
  have hg : g = e.symm ∘ fun x => ⟨f x, ⟨g x, hfg x⟩⟩ := by
    ext x
    exact hbij.1 (show φ (g x) = φ (e.symm ⟨f x, ⟨g x, hfg x⟩⟩) by
      rw [show φ (e.symm _) = e (e.symm _) from rfl, e.apply_symm_apply]
      exact Subtype.ext (hfg x).symm)
  rw [hg]
  exact e.symm.continuous.comp (hf.subtype_mk _)

/-- Local primitive rescaling lemma: near `x₀` where `F x₀ ≠ 0`, `F x = π^m • g x`
    with `g` continuous and primitive (some coordinate a unit). -/
lemma exists_open_nhd_primitive {X : Type*} [TopologicalSpace X] {π : R} (hπ : Irreducible π)
    (F : X → Fin 3 → R) (hF : Continuous F) (x₀ : X) (hne : F x₀ ≠ 0) :
    ∃ (U : Set X) (hU : IsOpen U) (_ : x₀ ∈ U) (m : ℕ) (g : X → Fin 3 → R),
      ContinuousOn g U ∧
      (∀ x ∈ U, ∀ i, F x i = π ^ m * g x i) ∧
      (∀ x ∈ U, ∃ i, IsUnit (g x i)) := by
  have hval : ∀ i, F x₀ i ≠ 0 → ∃ (k : ℕ) (u : Rˣ), F x₀ i = u * π ^ k := fun i hi =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hπ
  have hex : ∃ i, F x₀ i ≠ 0 := by by_contra h; push_neg at h; exact hne (funext h)
  let I : Finset (Fin 3) := Finset.univ.filter fun i => F x₀ i ≠ 0
  have hI : I.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let deg : Fin 3 → ℕ := fun i => if hi : F x₀ i ≠ 0 then (hval i hi).choose else 0
  obtain ⟨i₀, hi₀I, hi₀min⟩ := I.exists_min_image deg hI
  let m := deg i₀
  have hdiv0 : ∀ i, F x₀ i ∈ piPow π m := by
    intro i
    by_cases hi : F x₀ i = 0
    · exact ⟨0, by simp [hi]⟩
    · have hle : m ≤ deg i := hi₀min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      obtain ⟨u, hu⟩ := (hval i hi).choose_spec
      have hdeg : deg i = (hval i hi).choose := dif_pos hi
      refine ⟨(u : R) * π ^ (deg i - m), ?_⟩
      rw [hu, ← hdeg, ← mul_assoc, mul_comm (π ^ m) (u : R), mul_assoc, ← pow_add,
          Nat.add_sub_cancel' hle]
  have hndiv0 : F x₀ i₀ ∉ piPow π (m + 1) := by
    have hi₀ : F x₀ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀I).2
    obtain ⟨u, hu⟩ := (hval i₀ hi₀).choose_spec
    rintro ⟨y, hy⟩
    have : (u : R) = π * y := by
      apply mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero)
      have hdeg0 : m = (hval i₀ hi₀).choose := dif_pos hi₀
      rw [show π ^ m * (u : R) = F x₀ i₀ by rw [hu, mul_comm, hdeg0], hy, pow_succ, mul_assoc]
    exact (isUnit_iff_not_mem_piPow_one hπ (u : R)).mp u.isUnit ⟨y, by rw [pow_one]; exact this⟩
  let U : Set X := ⋂ i : Fin 3, (fun x => F x i) ⁻¹' ((F x₀ i + ·) '' piPow π (m + 1))
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isOpen_coset_piPow π (m + 1) (F x₀ i) (isOpen_piPow hπ (m + 1))).preimage
      ((continuous_apply i).comp hF)
  have hx₀U : x₀ ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_preimage]
    intro i; exact ⟨0, ⟨0, by simp⟩, by simp⟩
  have hmemU : ∀ x ∈ U, ∀ i, F x i ∈ piPow π m := by
    intro x hx i
    have hxi : F x i - F x₀ i ∈ piPow π (m + 1) := by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Set.mem_iInter.mp hx i
      dsimp only at hy
      exact ⟨y, by linear_combination -hy⟩
    obtain ⟨a, ha⟩ := hdiv0 i
    obtain ⟨b, hb⟩ := hxi
    exact ⟨a + π * b, by rw [pow_succ] at hb; linear_combination ha + hb⟩
  -- Choose `g` via divisibility on `U` (and `0` outside `U`).
  let g : X → Fin 3 → R := fun x i =>
    if hx : x ∈ U then (hmemU x hx i).choose else 0
  have hfg : ∀ x ∈ U, ∀ i, F x i = π ^ m * g x i := fun x hx i => by
    simp only [g, dif_pos hx]
    exact (hmemU x hx i).choose_spec
  have hgU : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_pi fun i => ?_
    exact continuous_div_piPow hπ m
      (((continuous_apply i).comp hF).comp continuous_subtype_val)
      (fun x => hfg x.1 x.2 i)
  have hprim : ∀ x ∈ U, ∃ i, IsUnit (g x i) := fun x hx => by
    refine ⟨i₀, (isUnit_iff_not_mem_piPow_one hπ _).mpr ?_⟩
    rintro ⟨z, hz⟩
    apply hndiv0
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Set.mem_iInter.mp hx i₀
    refine ⟨z - y, ?_⟩
    have h1 := hfg x hx i₀
    rw [hz] at h1
    dsimp only at hy
    linear_combination h1 + hy
  exact ⟨U, hU, hx₀U, m, g, hgU, hfg, hprim⟩

/-- Scaling any nonzero vector in `K³` into a primitive vector in `R³`. -/
lemma exists_primitive_rep {π : R} (hπ : Irreducible π) (p : Fin 3 → K) (hp : p ≠ 0) :
    ∃ (c : Kˣ) (q : Fin 3 → R),
      (∃ i, IsUnit (q i)) ∧ ∀ i, algebraMap R K (q i) = c * p i := by
  have hfrac : ∀ i, ∃ a b : R, b ≠ 0 ∧ p i = algebraMap R K a / algebraMap R K b := fun i => by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (p i)
    refine ⟨a, b, nonZeroDivisors.ne_zero b.2, ?_⟩
    have hb : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero b.2)
    field_simp [hb]; exact hab
  let B : R := ∏ i : Fin 3, (hfrac i).choose_spec.choose
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    (hfrac i).choose_spec.choose_spec.1
  have hBK : algebraMap R K B ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hB
  have hint : ∀ i, ∃ r : R, algebraMap R K r = algebraMap R K B * p i := fun i => by
    obtain ⟨hb0, hpi⟩ := (hfrac i).choose_spec.choose_spec
    obtain ⟨d, hd⟩ : (hfrac i).choose_spec.choose ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hb : algebraMap R K (hfrac i).choose_spec.choose ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
    have hpb : p i * algebraMap R K (hfrac i).choose_spec.choose = algebraMap R K (hfrac i).choose := by
      rw [eq_div_iff hb] at hpi; exact hpi
    refine ⟨(hfrac i).choose * d, ?_⟩
    rw [map_mul, hd, map_mul]
    linear_combination (-(algebraMap R K d)) * hpb
  let r : Fin 3 → R := fun i => (hint i).choose
  have hr : r ≠ 0 := by
    intro h0; apply hp; ext i
    have := (hint i).choose_spec
    have h0i : (hint i).choose = 0 := congrFun h0 i
    rw [h0i, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hBK
  -- Pull out minimum π-adic exponent of `r`.
  have hval : ∀ i, r i ≠ 0 → ∃ (k : ℕ) (u : Rˣ), r i = u * π ^ k := fun i hi =>
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi hπ
  let I : Finset (Fin 3) := Finset.univ.filter fun i => r i ≠ 0
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by by_contra h; push_neg at h; exact hr (funext h)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let deg : Fin 3 → ℕ := fun i => if hi : r i ≠ 0 then (hval i hi).choose else 0
  obtain ⟨i₀, hi₀I, hi₀min⟩ := I.exists_min_image deg hI
  let m := deg i₀
  have hdiv : ∀ i, ∃ q : R, r i = π ^ m * q := fun i => by
    by_cases hi : r i = 0
    · exact ⟨0, by simp [hi]⟩
    · obtain ⟨u, hu⟩ := (hval i hi).choose_spec
      have hle := hi₀min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have hdeg : deg i = (hval i hi).choose := dif_pos hi
      exact ⟨(u : R) * π ^ (deg i - m), by
        rw [hu, ← hdeg, ← mul_assoc, mul_comm (π ^ m) (u : R), mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hle]⟩
  let q : Fin 3 → R := fun i => (hdiv i).choose
  have hπK : algebraMap R K (π ^ m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero m hπ.ne_zero)
  refine ⟨Units.mk0 (algebraMap R K B / algebraMap R K (π ^ m)) (div_ne_zero hBK hπK), q, ?_, ?_⟩
  · refine ⟨i₀, ?_⟩
    have hi₀ : r i₀ ≠ 0 := (Finset.mem_filter.mp hi₀I).2
    obtain ⟨u, hu⟩ := (hval i₀ hi₀).choose_spec
    have hq0 : q i₀ = u := by
      apply mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero)
      have hdeg0 : m = (hval i₀ hi₀).choose := dif_pos hi₀
      rw [← (hdiv i₀).choose_spec, hu, mul_comm, hdeg0]
    rw [hq0]; exact u.isUnit
  · intro i
    simp only [Units.val_mk0]
    field_simp [hπK]
    have h1 := (hint i).choose_spec
    have hri : (hint i).choose = π ^ m * q i := (hdiv i).choose_spec
    rw [hri, map_mul] at h1
    linear_combination h1

end DVR

/-! ### Section 3: Projective curve topology (both `S_K` and `S_𝒪`) -/

-- copied from the parent RS55a L2090 (kernel-accepted there)
section TopCurve
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [Finite (IsLocalRing.ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

/-- A nonsingular projective solution is not the zero vector (every partial vanishes at 0). -/
lemma ne_zero_of_nonsingular {k : Type*} [Field k] {W : WeierstrassCurve.Projective k} {p : Fin 3 → k}
    (h : W.Nonsingular p) : p ≠ 0 := by
  rintro rfl
  rw [WeierstrassCurve.Projective.nonsingular_iff] at h
  simp at h

/-- For an elliptic Weierstrass curve over a field, every nonzero solution is nonsingular. -/
lemma nonsingular_of_wPoly_zero {k : Type*} [Field k] (W : WeierstrassCurve.Projective k)
    [W.IsElliptic] {p : Fin 3 → k} (hp : p ≠ 0) (heq : wPoly W p = 0) :
    W.Nonsingular p := by
  -- Bridges `wPoly` to Mathlib's `Projective.Nonsingular` for elliptic curves (12-21: replaces the invented
  -- `polynomial_ne_zero_of_isElliptic`): split on Z; Z = 0 forces X = 0, Y ≠ 0; Z ≠ 0 is the affine statement.
  have hE : W.Equation p := by simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using heq
  by_cases hz : p 2 = 0
  · have hx : p 0 = 0 := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero hE hz
    have hy : p 1 ≠ 0 := by
      intro hy; apply hp; ext i; fin_cases i <;> simp [hx, hy, hz]
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
    exact ⟨hE, Or.inr (by simp [hx, hy])⟩
  · rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz]
    exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp hE)

/-- Nonzero solutions of `W` over `K`. -/
abbrev SK (W : WeierstrassCurve.Projective K) := {p : Fin 3 → K // p ≠ 0 ∧ wPoly W p = 0}

/-- Primitive solutions of `W₀` over `R`. -/
abbrev SR (W₀ : WeierstrassCurve.Projective R) :=
  {p : Fin 3 → R // (∃ i, IsUnit (p i)) ∧ wPoly W₀ p = 0}

def toPtK (W : WeierstrassCurve.Projective K) [W.IsElliptic] (p : SK W) : W.Point :=
  { point := ⟦p.1⟧, nonsingular := nonsingular_of_wPoly_zero W p.2.1 p.2.2 }

def toPtR (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic]
    (p : SR W₀) : (W₀.map (algebraMap R K)).Point :=
  toPtK (W₀.map (algebraMap R K))
    ⟨fun i => algebraMap R K (p.1 i),
     by
       obtain ⟨i, hi⟩ := p.2.1
       intro h0
       have := congrFun h0 i
       exact (Units.map (algebraMap R K).toMonoidHom hi.unit).ne_zero this,
     by rw [wPoly_map, p.2.2, map_zero]⟩

/-- Quotient topology on `W.Point` induced from `SK W`. -/
def projTop (W : WeierstrassCurve.Projective K) [W.IsElliptic] : TopologicalSpace W.Point :=
  TopologicalSpace.coinduced (toPtK W) inferInstance

/-- Quotient topology on `(W₀.map ι).Point` induced from `SR W₀`. -/
def intTop (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    TopologicalSpace (W₀.map (algebraMap R K)).Point :=
  TopologicalSpace.coinduced (toPtR (K := K) W₀) inferInstance

lemma toPtR_surjective {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    Function.Surjective (toPtR (K := K) W₀) := by
  intro P
  obtain ⟨p, hp⟩ := Quotient.exists_rep P.point
  have hns : (W₀.map (algebraMap R K)).Nonsingular p := by
    have := P.nonsingular; rw [← hp] at this; exact this
  have hp0 : p ≠ 0 := by
    intro h0; exact (ne_zero_of_nonsingular hns) h0
  have hpW : wPoly (W₀.map (algebraMap R K)) p = 0 := by
    simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using hns.1
  obtain ⟨c, q, hprim, hq⟩ := exists_primitive_rep hπ p hp0
  have hqW : wPoly W₀ q = 0 := by
    apply IsFractionRing.injective R K
    rw [map_zero, ← wPoly_map, show (fun i => algebraMap R K (q i)) = fun i => (c : K) * p i
        from funext hq, wPoly_smul, hpW, mul_zero]
  refine ⟨⟨q, hprim, hqW⟩, ?_⟩
  apply WeierstrassCurve.Projective.Point.ext
  change ⟦fun i => algebraMap R K (q i)⟧ = P.point
  rw [← hp]; apply Quotient.sound
  exact ⟨c, funext fun i => (hq i).symm⟩

lemma toPtR_eq_iff (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic]
    (s₁ s₂ : SR W₀) :
    toPtR (K := K) W₀ s₁ = toPtR (K := K) W₀ s₂ ↔
      ∃ u : Rˣ, ∀ i, s₂.1 i = (u : R) * s₁.1 i := by
  constructor
  · intro h
    have hpt : (⟦fun i => algebraMap R K (s₁.1 i)⟧ : WeierstrassCurve.Projective.PointClass K) =
        ⟦fun i => algebraMap R K (s₂.1 i)⟧ := congrArg WeierstrassCurve.Projective.Point.point h
    obtain ⟨c, hc⟩ := Quotient.exact hpt.symm
    obtain ⟨i₁, hi₁⟩ := s₁.2.1
    obtain ⟨i₂, hi₂⟩ := s₂.2.1
    let a : R := s₂.1 i₁ * (hi₁.unit⁻¹ : Rˣ)
    let b : R := s₁.1 i₂ * (hi₂.unit⁻¹ : Rˣ)
    have h1 : algebraMap R K a = c := by
      have hc1 : (c : K) * algebraMap R K (s₁.1 i₁) = algebraMap R K (s₂.1 i₁) :=
        congrFun hc i₁
      have hne1 : algebraMap R K (s₁.1 i₁) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom hi₁.unit).ne_zero
      change algebraMap R K (s₂.1 i₁ * ↑hi₁.unit⁻¹) = c
      rw [map_mul, ← hc1]
      field_simp [hne1]
      simp [map_units_inv]
      exact mul_inv_cancel₀ hne1
    have h2 : algebraMap R K b = (c : K)⁻¹ := by
      have hc2 : (c : K) * algebraMap R K (s₁.1 i₂) = algebraMap R K (s₂.1 i₂) :=
        congrFun hc i₂
      have hne2 : algebraMap R K (s₂.1 i₂) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom hi₂.unit).ne_zero
      change algebraMap R K (s₁.1 i₂ * ↑hi₂.unit⁻¹) = (c : K)⁻¹
      have hu2 : algebraMap R K (↑hi₂.unit⁻¹ : R) = (algebraMap R K (s₂.1 i₂))⁻¹ := by
        simp [map_units_inv]
      have hne1' : algebraMap R K (s₁.1 i₂) ≠ 0 := by
        intro h0; apply hne2; rw [← hc2, h0, mul_zero]
      rw [map_mul, hu2, ← hc2]
      field_simp [c.ne_zero, hne1']
    have hab : a * b = 1 := by
      apply IsFractionRing.injective R K
      rw [map_mul, map_one, h1, h2, mul_inv_cancel₀ c.ne_zero]
    let u : Rˣ := ⟨a, b, hab, by rw [mul_comm, hab]⟩
    refine ⟨u, fun i => ?_⟩
    apply IsFractionRing.injective R K
    rw [map_mul]; change algebraMap R K (s₂.1 i) = algebraMap R K a * algebraMap R K (s₁.1 i)
    rw [h1]; exact (congrFun hc i).symm
  · rintro ⟨u, hu⟩
    apply WeierstrassCurve.Projective.Point.ext
    symm
    apply Quotient.sound
    refine ⟨Units.map (algebraMap R K).toMonoidHom u, funext fun i => ?_⟩
    simp [hu i, map_mul, Units.smul_def]

lemma compactSpace_SR {π : R} (hπ : Irreducible π) (W₀ : WeierstrassCurve.Projective R) :
    CompactSpace (SR W₀) := by
  refine isCompact_iff_compactSpace.mp ?_
  have h1 : IsClosed {p : Fin 3 → R | ∃ i, IsUnit (p i)} := by
    have : {p : Fin 3 → R | ∃ i, IsUnit (p i)} =
        ⋃ i : Fin 3, (fun p : Fin 3 → R => p i) ⁻¹' {x : R | IsUnit x} := by ext p; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i => (isClosed_isUnit hπ).preimage (continuous_apply i)
  have h2 : IsClosed {p : Fin 3 → R | wPoly W₀ p = 0} :=
    isClosed_eq (by unfold wPoly; fun_prop) continuous_const
  exact (h1.inter h2).isCompact

lemma isClosedMap_toPtR {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    @IsClosedMap (SR W₀) (W₀.map (algebraMap R K)).Point _ (intTop (K := K) W₀)
      (toPtR (K := K) W₀) := by
  letI := intTop (K := K) W₀
  intro C hC
  refine isClosed_coinduced.mpr ?_
  haveI : CompactSpace (SR W₀) := compactSpace_SR hπ W₀
  let Uset : Set R := {x : R | IsUnit x}
  have hUcomp : IsCompact Uset := (isClosed_isUnit hπ).isCompact
  let act : R × (Fin 3 → R) → Fin 3 → R := fun p i => p.1 * p.2 i
  have hact_cont : Continuous act :=
    continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd)
  have hpre : Subtype.val '' (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C)) =
      act '' (Uset ×ˢ (Subtype.val '' C)) := by
    ext p; simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Uset, Set.mem_setOf_eq]
    constructor
    · rintro ⟨s₂, ⟨s₁, hs₁C, heq⟩, rfl⟩
      obtain ⟨u, hu⟩ := (toPtR_eq_iff (K := K) W₀ s₁ s₂).mp heq
      exact ⟨((u : R), s₁.1), ⟨u.isUnit, s₁, hs₁C, rfl⟩, funext fun i => (hu i).symm⟩
    · rintro ⟨⟨a, p₁⟩, ⟨ha, s₁, hs₁C, rfl⟩, rfl⟩
      let u : Rˣ := ha.unit
      have hprim : ∃ i, IsUnit (act (a, s₁.1) i) :=
        let ⟨i, hi⟩ := s₁.2.1; ⟨i, ha.mul hi⟩
      have heqW : wPoly W₀ (act (a, s₁.1)) = 0 := by
        change wPoly W₀ (fun i => a * s₁.1 i) = 0; rw [wPoly_smul, s₁.2.2, mul_zero]
      refine ⟨⟨act (a, s₁.1), hprim, heqW⟩, ⟨s₁, hs₁C, ?_⟩, rfl⟩
      exact (toPtR_eq_iff (K := K) W₀ s₁ ⟨act (a, s₁.1), hprim, heqW⟩).mpr
        ⟨u, fun i => rfl⟩
  have hcl : IsClosed (Subtype.val '' (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C))) := by
    rw [hpre]
    exact (hUcomp.prod (hC.isCompact.image continuous_subtype_val)).image hact_cont |>.isClosed
  have : toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C) =
      Subtype.val ⁻¹' (Subtype.val '' (toPtR (K := K) W₀ ⁻¹' (toPtR (K := K) W₀ '' C))) := by
    rw [Set.preimage_image_eq _ Subtype.val_injective]
  rw [this]
  exact hcl.preimage continuous_subtype_val

lemma compactSpace_intTop {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    @CompactSpace (W₀.map (algebraMap R K)).Point (intTop (K := K) W₀) := by
  letI := intTop (K := K) W₀
  haveI : CompactSpace (SR W₀) := compactSpace_SR hπ W₀
  refine ⟨by
    rw [← (toPtR_surjective (K := K) hπ W₀).range_eq]
    exact isCompact_range continuous_coinduced_rng⟩

lemma t2Space_intTop {π : R} (hπ : Irreducible π)
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    @T2Space (W₀.map (algebraMap R K)).Point (intTop (K := K) W₀) := by
  letI := intTop (K := K) W₀
  haveI : CompactSpace (SR W₀) := compactSpace_SR hπ W₀
  have hcl := isClosedMap_toPtR (K := K) hπ W₀
  have hq : Continuous (toPtR (K := K) W₀) := continuous_coinduced_rng
  refine ⟨fun x y hxy => ?_⟩
  -- Prove `{x}` is closed using `hcl` on `{s}`:
  have hxs : IsClosed ({x} : Set (W₀.map (algebraMap R K)).Point) := by
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ x
    simpa [Set.image_singleton] using hcl {s} isClosed_singleton
  have hys : IsClosed ({y} : Set (W₀.map (algebraMap R K)).Point) := by
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ y
    simpa [Set.image_singleton] using hcl {s} isClosed_singleton
  have hdisj : Disjoint (toPtR (K := K) W₀ ⁻¹' {x}) (toPtR (K := K) W₀ ⁻¹' {y}) :=
    Set.disjoint_left.mpr fun s hsx hsy => hxy (hsx.symm.trans hsy)
  obtain ⟨U, V, hU, hV, hUx, hVy, hUV⟩ :=
    normal_separation (hxs.preimage hq) (hys.preimage hq) hdisj
  let U' := (toPtR (K := K) W₀ '' Uᶜ)ᶜ
  let V' := (toPtR (K := K) W₀ '' Vᶜ)ᶜ
  refine ⟨U', V', (hcl Uᶜ hU.isClosed_compl).isOpen_compl, (hcl Vᶜ hV.isClosed_compl).isOpen_compl,
    ?_, ?_, ?_⟩
  · rintro ⟨s, hsU, rfl⟩; exact hsU (hUx rfl)
  · rintro ⟨s, hsV, rfl⟩; exact hsV (hVy rfl)
  · refine Set.disjoint_left.mpr fun z hzU hzV => ?_
    obtain ⟨s, rfl⟩ := toPtR_surjective (K := K) hπ W₀ z
    have hsU : s ∈ U := by by_contra h; exact hzU ⟨s, h, rfl⟩
    have hsV : s ∈ V := by by_contra h; exact hzV ⟨s, h, rfl⟩
    exact Set.disjoint_left.mp hUV hsU hsV

/-- `intTop = projTop` once `R` is an open subring of `K` and `algebraMap R K` is an embedding. -/
lemma intTop_eq_projTop {π : R} (hπ : Irreducible π)
    (hopen : IsOpen (Set.range (algebraMap R K)))
    (hemb : Topology.IsInducing (algebraMap R K))
    (W₀ : WeierstrassCurve.Projective R) [(W₀.map (algebraMap R K)).IsElliptic] :
    intTop (K := K) W₀ = projTop (W₀.map (algebraMap R K)) := by
  let W := W₀.map (algebraMap R K)
  symm
  apply le_antisymm
  · -- `projTop ≤ intTop`: `toPtK W` is continuous into `intTop` via local rescaling.
    refine continuous_iff_coinduced_le.mp ?_
    letI := intTop (K := K) W₀
    rw [continuous_iff_continuousAt]
    intro p₀
    -- Scale `p₀` into `R³` by a fixed power `π^M`.
    obtain ⟨c, q₀, _, hq₀⟩ := exists_primitive_rep hπ p₀.1 p₀.2.1
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (c : K)
    obtain ⟨k, u, hbu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero b.2) hπ
    -- Simpler: pick `M` directly so `algebraMap R K (π^M) * p₀.1 i ∈ range (algebraMap R K)`.
    have hmul : ∀ i, ∃ M : ℕ, algebraMap R K (π ^ M) * p₀.1 i ∈ Set.range (algebraMap R K) := by
      intro i
      obtain ⟨⟨ai, bi⟩, hbi⟩ := IsLocalization.surj (nonZeroDivisors R) (p₀.1 i)
      obtain ⟨ki, ui, hbi'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero bi.2) hπ
      refine ⟨ki, ai * (ui⁻¹ : Rˣ), ?_⟩
      have hne_u : algebraMap R K (ui : R) ≠ 0 :=
        (Units.map (algebraMap R K).toMonoidHom ui).ne_zero
      rw [map_mul, show algebraMap R K (π ^ ki) * p₀.1 i =
          algebraMap R K (ui⁻¹ : Rˣ) * (algebraMap R K (bi : R) * p₀.1 i) by
        rw [hbi', map_mul, map_units_inv]; field_simp [hne_u]]
      rw [mul_comm (algebraMap R K (bi : R)) (p₀.1 i), hbi, map_units_inv]
      field_simp [hne_u]
    let M : ℕ := max ((hmul 0).choose) (max ((hmul 1).choose) ((hmul 2).choose))
    have hM_mem : ∀ i : Fin 3,
        algebraMap R K (π ^ M) * p₀.1 i ∈ Set.range (algebraMap R K) := fun i => by
      have hle : (hmul i).choose ≤ M := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨r, hr⟩ := (hmul i).choose_spec
      refine ⟨π ^ (M - (hmul i).choose) * r, ?_⟩
      rw [map_mul, hr, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
    let V : Set (SK W) :=
      ⋂ i : Fin 3, (fun p : SK W => algebraMap R K (π ^ M) * p.1 i) ⁻¹'
        Set.range (algebraMap R K)
    have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
      hopen.preimage (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
    have hp₀V : p₀ ∈ V := Set.mem_iInter.mpr hM_mem
    let F : V → Fin 3 → R := fun p i => (Set.mem_iInter.mp p.2 i).choose
    have hF_spec : ∀ p : V, ∀ i : Fin 3,
        algebraMap R K (F p i) = algebraMap R K (π ^ M) * p.1.1 i :=
      fun p i => (Set.mem_iInter.mp p.2 i).choose_spec
    have hF_cont : Continuous F := continuous_pi fun i => by
      rw [hemb.continuous_iff]
      have : (algebraMap R K ∘ fun p : V => F p i) =
          fun p : V => algebraMap R K (π ^ M) * p.1.1 i := funext fun p => hF_spec p i
      rw [this]
      exact continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))
    have hF_ne : F ⟨p₀, hp₀V⟩ ≠ 0 := by
      intro h0; apply p₀.2.1; ext i
      have := hF_spec ⟨p₀, hp₀V⟩ i
      rw [show F ⟨p₀, hp₀V⟩ i = 0 from congrFun h0 i, map_zero] at this
      have hπM : algebraMap R K (π ^ M) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero M hπ.ne_zero)
      exact (mul_eq_zero.mp this.symm).resolve_left hπM
    obtain ⟨U, hU, hp₀U, m, g, hgU, hfg, hprim⟩ :=
      exists_open_nhd_primitive hπ F hF_cont ⟨p₀, hp₀V⟩ hF_ne
    let U' : Set (SK W) := Subtype.val '' U
    have hU' : IsOpen U' := hV.isOpenMap_subtype_val U hU
    have hp₀U' : p₀ ∈ U' := ⟨⟨p₀, hp₀V⟩, hp₀U, rfl⟩
    let gSR : U → SR W₀ := fun p =>
      ⟨g p.1, hprim p.1 p.2, by
        apply IsFractionRing.injective R K; rw [map_zero, ← wPoly_map]
        have hπm : algebraMap R K (π ^ m) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero m hπ.ne_zero)
        have hscale : (fun i => algebraMap R K (π ^ m) * algebraMap R K (g p.1 i)) =
            fun i => algebraMap R K (π ^ M) * p.1.1.1 i := funext fun i => by
          rw [← map_mul, ← hfg p.1 p.2 i, hF_spec p.1 i]
        have h0 : algebraMap R K (π ^ m) ^ 3 * wPoly W (fun i => algebraMap R K (g p.1 i)) = 0 := by
          rw [← wPoly_smul, hscale, wPoly_smul, p.1.1.2.2, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 hπm)⟩
    have hgSR_cont : Continuous gSR := (continuousOn_iff_continuous_restrict.mp hgU).subtype_mk _
    have hagree : ∀ p : U, toPtK W p.1.1 = toPtR (K := K) W₀ (gSR p) := fun p => by
      apply WeierstrassCurve.Projective.Point.ext; apply Quotient.sound
      have hπM : algebraMap R K (π ^ M) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero M hπ.ne_zero)
      have hπm : algebraMap R K (π ^ m) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero m hπ.ne_zero)
      refine ⟨Units.mk0 (algebraMap R K (π ^ m) / algebraMap R K (π ^ M))
        (div_ne_zero hπm hπM), funext fun i => ?_⟩
      have h1 := hF_spec p.1 i
      rw [hfg p.1 p.2 i, map_mul] at h1
      simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
      show algebraMap R K (π ^ m) / algebraMap R K (π ^ M) * algebraMap R K (g p.1 i) = _
      rw [div_mul_eq_mul_div, div_eq_iff hπM]
      linear_combination h1
    have hcont_on : @ContinuousOn (SK W) W.Point _ (intTop (K := K) W₀) (toPtK W) U' := by
      letI := intTop (K := K) W₀
      let e : U' ≃ₜ U :=
        { toFun := fun p => ⟨⟨p.1, let ⟨q, _, hq⟩ := p.2; hq ▸ q.2⟩,
            by obtain ⟨q, hqU, hq⟩ := p.2; convert hqU using 1; exact Subtype.ext (by first | exact hq.symm | exact hq)⟩
          invFun := fun p => ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by
            first
              | (apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact continuous_subtype_val)
              | fun_prop
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
      rw [continuousOn_iff_continuous_restrict]
      have : U'.domRestrict (toPtK W) = (toPtR (K := K) W₀ ∘ gSR) ∘ e :=
        funext fun p => hagree (e p)
      rw [this]
      exact (continuous_coinduced_rng.comp hgSR_cont).comp e.continuous
    exact @ContinuousOn.continuousAt _ _ _ (intTop (K := K) W₀) _ _ _ hcont_on (hU'.mem_nhds hp₀U')
  · -- `intTop ≤ projTop`: `toPtR = toPtK ∘ incl` is continuous into `projTop`.
    refine continuous_iff_coinduced_le.mp ?_
    have hincl : Continuous (fun s : SR W₀ =>
        (⟨fun i => algebraMap R K (s.1 i),
          by
            obtain ⟨i, hi⟩ := s.2.1
            intro h0
            exact (Units.map (algebraMap R K).toMonoidHom hi.unit).ne_zero (congrFun h0 i),
          by rw [wPoly_map, s.2.2, map_zero]⟩ : SK W)) :=
      (continuous_pi fun i => hemb.continuous.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
    exact @Continuous.comp _ _ _ _ _ (projTop W) _ _ continuous_coinduced_rng hincl

/-- A linear shift `shiftVec r t` is a homeomorphism for `projTop`. -/
lemma continuous_shiftPts (W : WeierstrassCurve.Projective K) [W.IsElliptic] (r t : K)
    [(shiftW W r t).IsElliptic] :
    @Continuous W.Point (shiftW W r t).Point (projTop W) (projTop (shiftW W r t))
      (fun P => { point := ⟦shiftVec r t (Quotient.out P.point)⟧, nonsingular := (by
        have hns := P.nonsingular; rw [← Quotient.out_eq P.point] at hns
        have h0 : shiftVec r t (Quotient.out P.point) ≠ 0 := by
          intro h; apply (ne_zero_of_nonsingular hns)
          all_goals (refine (shiftVec_inv r t (Quotient.out P.point)).symm.trans ?_
                     rw [h]; first | done | (ext i; fin_cases i <;> simp [shiftVec]))
        exact nonsingular_of_wPoly_zero _ h0 (by
          rw [wPoly_shiftVec]
          simpa [wPoly, WeierstrassCurve.Projective.equation_iff] using hns.1)) }) := by
  letI := projTop W
  letI := projTop (shiftW W r t)
  refine continuous_coinduced_dom.mpr ?_
  let f : SK W → SK (shiftW W r t) := fun p =>
    ⟨shiftVec r t p.1,
     fun h => p.2.1 (by rw [← shiftVec_inv r t p.1, h]; ext i; fin_cases i <;> simp [shiftVec]),
     by rw [wPoly_shiftVec, p.2.2]⟩
  have hc : ∀ j : Fin 3, Continuous fun p : SK W => p.1 j :=
    fun j => (continuous_apply j).comp continuous_subtype_val
  have hf : Continuous f :=
    (continuous_pi fun i => by
      fin_cases i <;> simp [f, shiftVec] <;>
        first
          | exact (hc 0).sub (continuous_const.mul (hc 2))
          | exact (hc 1).sub (continuous_const.mul (hc 2))
          | exact hc 2).subtype_mk _
  -- 12-21: congr instead of rewriting with a hand copy of the map (Point's `point` is implicit at this pin)
  refine (continuous_coinduced_rng.comp hf).congr fun p => ?_
  apply WeierstrassCurve.Projective.Point.ext
  obtain ⟨c, hc'⟩ := Quotient.exact (Quotient.out_eq (toPtK W p).point)
  symm
  apply Quotient.sound
  refine ⟨c, funext fun i => ?_⟩
  have := fun j => congrFun hc' j
  fin_cases i <;> simp [f, shiftVec, Units.smul_def, ← this 0, ← this 1, ← this 2] <;> ring

/-- Continuous maps into `SK W` compose with `toPtK W` to give continuous maps into `projTop W`. -/
lemma continuousAt_toPtK_of_formula {X : Type*} [TopologicalSpace X]
    (W : WeierstrassCurve.Projective K) [W.IsElliptic]
    {f : X → W.Point} {x₀ : X} {U : Set X} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (F : X → Fin 3 → K) (hF : ContinuousOn F U)
    (hFne : ∀ x ∈ U, F x ≠ 0) (hFW : ∀ x ∈ U, wPoly W (F x) = 0)
    (hagree : ∀ x ∈ U, (f x).point = ⟦F x⟧) :
    @ContinuousAt X W.Point _ (projTop W) f x₀ := by
  letI := projTop W
  have hco : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_restrict]
    let FU : U → SK W := fun x => ⟨F x.1, hFne x.1 x.2, hFW x.1 x.2⟩
    have hFU : Continuous FU := (continuousOn_iff_continuous_restrict.mp hF).subtype_mk _
    have heq : U.domRestrict f = toPtK W ∘ FU :=
      funext fun x => WeierstrassCurve.Projective.Point.ext (hagree x.1 x.2)
    rw [heq]
    exact continuous_coinduced_rng.comp hFU
  exact hco.continuousAt (hU.mem_nhds hx₀)


/-- E0 (points with nonsingular reduction) is open for `intTop` (Obligation Master 12-21: the piece `Q4a_E0_open`, which no
file had). Its preimage in `SR` is `{s | reduction of s nonsingular}`: a nonsingular reduction makes any representative
primitive, `toPtR_eq_iff` makes it a unit multiple of `s`, and nonsingularity is invariant under unit scaling. That set is
the preimage of a set in the discrete space `Fin 3 → k` under the continuous map `s ↦ residue ∘ s`. -/
lemma isOpen_E0_intTop {π : R} (hπ : Irreducible π) (W₀ : WeierstrassCurve.Projective R)
    [(W₀.map (algebraMap R K)).IsElliptic] :
    @IsOpen (W₀.map (algebraMap R K)).Point (intTop (K := K) W₀)
      {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R K (q i)⟧ ∧
        (W₀.map (IsLocalRing.residue R)).Nonsingular (fun i => IsLocalRing.residue R (q i))} := by
  letI : TopologicalSpace (IsLocalRing.ResidueField R) := ⊥
  haveI : DiscreteTopology (IsLocalRing.ResidueField R) := ⟨rfl⟩
  rw [intTop, isOpen_coinduced]
  have hwe : ∀ (W : WeierstrassCurve.Projective K) (p : Fin 3 → K), W.Equation p ↔ wPoly W p = 0 := by
    intro W p; rw [WeierstrassCurve.Projective.equation_iff]; rfl
  have hset : (toPtR (K := K) W₀) ⁻¹' {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R K (q i)⟧ ∧
        (W₀.map (IsLocalRing.residue R)).Nonsingular (fun i => IsLocalRing.residue R (q i))} =
      (fun s : SR W₀ => fun i => IsLocalRing.residue R (s.1 i)) ⁻¹'
        {x | (W₀.map (IsLocalRing.residue R)).Nonsingular x} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, hq, hns⟩
      have hq0 : (fun i => IsLocalRing.residue R (q i)) ≠ 0 := ne_zero_of_nonsingular hns
      obtain ⟨i, hi⟩ : ∃ i, IsLocalRing.residue R (q i) ≠ 0 := by
        by_contra h; push_neg at h; exact hq0 (funext h)
      have hunit : IsUnit (q i) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi
      have hpt : (⟦fun i => algebraMap R K (s.1 i)⟧ : WeierstrassCurve.Projective.PointClass K) =
          ⟦fun i => algebraMap R K (q i)⟧ := hq
      have hsK : (W₀.map (algebraMap R K)).Equation (fun i => algebraMap R K (s.1 i)) := by
        rw [hwe, wPoly_map, s.2.2, map_zero]
      have hqK := (WeierstrassCurve.Projective.equation_of_equiv (Quotient.exact hpt)).mp hsK
      have hqW : wPoly W₀ q = 0 := by
        apply IsFractionRing.injective R K
        rw [map_zero, ← wPoly_map, ← hwe]; exact hqK
      let sq : SR W₀ := ⟨q, ⟨i, hunit⟩, hqW⟩
      have heq : toPtR (K := K) W₀ s = toPtR (K := K) W₀ sq := WeierstrassCurve.Projective.Point.ext hpt
      obtain ⟨u, hu⟩ := (toPtR_eq_iff (K := K) W₀ s sq).mp heq
      have hsc : (fun j => IsLocalRing.residue R (q j)) =
          (IsLocalRing.residue R (u : R)) • (fun j => IsLocalRing.residue R (s.1 j)) :=
        funext fun j => by simp [show q j = (u : R) * s.1 j from hu j, map_mul]
      rw [hsc] at hns
      exact (WeierstrassCurve.Projective.nonsingular_smul _ (u.isUnit.map (IsLocalRing.residue R))).mp hns
    · intro hs; exact ⟨s.1, rfl, hs⟩
  have hcont : Continuous (fun s : SR W₀ => fun i => IsLocalRing.residue R (s.1 i)) :=
    continuous_pi fun i => (continuous_residue hπ).comp ((continuous_apply i).comp continuous_subtype_val)
  rw [hset]
  exact hcont.isOpen_preimage _ (isOpen_discrete _)

/-- Translation by `R` is continuous at every point other than `R`: one `addXYZ` formula, nonvanishing near `P₀`
(via `continuousAt_toPtK_of_formula` on `SK W`, the open set `cross3 · r ≠ 0`, `add_of_not_equiv`, `nonsingular_add`).
Named hole (Obligation Master route 12-21); everything below it is checked. -/
lemma toPtK_surjective (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    Function.Surjective (toPtK W) := fun P => by
  have hns : W.Nonsingular (Quotient.out P.point) := by
    have := P.nonsingular; rwa [← Quotient.out_eq P.point] at this
  have hwe : W.Equation (Quotient.out P.point) := hns.1
  refine ⟨⟨Quotient.out P.point, ne_zero_of_nonsingular hns, ?_⟩, ?_⟩
  · rw [WeierstrassCurve.Projective.equation_iff] at hwe; exact hwe
  · exact WeierstrassCurve.Projective.Point.ext (Quotient.out_eq P.point)

open scoped WeierstrassCurve.Projective in
lemma continuousAt_add_right_of_ne (W : WeierstrassCurve.Projective K) [W.IsElliptic] (R P₀ : W.Point)
    (h : P₀ ≠ R) : @ContinuousAt W.Point W.Point (projTop W) (projTop W) (fun P => P + R) P₀ := by
  letI := projTop W
  obtain ⟨r, rfl⟩ := toPtK_surjective W R
  have hwp : ∀ p : Fin 3 → K, wPoly W p = 0 ↔ W.Equation p := fun p => by
    rw [WeierstrassCurve.Projective.equation_iff]; rfl
  -- toPtK s = toPtK r  <->  cross3 s r = 0
  have heqv : ∀ s : SK W, toPtK W s = toPtK W r ↔ cross3 s.1 r.1 = 0 := fun s => by
    constructor
    · intro hs
      have hpt : (⟦s.1⟧ : WeierstrassCurve.Projective.PointClass K) = ⟦r.1⟧ :=
        congrArg WeierstrassCurve.Projective.Point.point hs
      obtain ⟨c, hc⟩ := Quotient.exact hpt
      rw [← hc]; ext i; fin_cases i <;> simp [cross3, Units.smul_def] <;> ring
    · intro h0
      exact WeierstrassCurve.Projective.Point.ext (Quotient.sound (equiv_of_cross3_eq_zero s.2.1 r.2.1 h0))
  -- V = {P | P ≠ toPtK r} is open
  have hV : IsOpen {P : W.Point | P ≠ toPtK W r} := by
    have hc : IsClosed {P : W.Point | P = toPtK W r} := by
      refine isClosed_coinduced.mpr ?_
      have : toPtK W ⁻¹' {P | P = toPtK W r} = (fun s : SK W => cross3 s.1 r.1) ⁻¹' {0} := by
        ext s; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]; exact heqv s
      rw [this]
      refine isClosed_singleton.preimage ?_
      have hpoly : Continuous fun p : Fin 3 → K => cross3 p r.1 :=
        continuous_pi fun i => by fin_cases i <;> simp [cross3] <;> fun_prop
      exact hpoly.comp continuous_subtype_val
    exact hc.isOpen_compl
  -- on V, translation is toPtK of the addXYZ formula
  have hq : Topology.IsQuotientMap (toPtK W) := { surjective := toPtK_surjective W, eq_coinduced := rfl }
  have hq' := hq.restrictPreimage_isOpen hV
  have hcontOn : ContinuousOn (fun P : W.Point => P + toPtK W r) {P | P ≠ toPtK W r} := by
    rw [continuousOn_iff_continuous_restrict, hq'.continuous_iff]
    let F : (toPtK W ⁻¹' {P | P ≠ toPtK W r}) → SK W := fun s =>
      ⟨W.addXYZ s.1.1 r.1, by
        have hns := WeierstrassCurve.Projective.nonsingular_add
          (nonsingular_of_wPoly_zero W s.1.2.1 s.1.2.2) (nonsingular_of_wPoly_zero W r.2.1 r.2.2)
        have hne : ¬ s.1.1 ≈ r.1 := fun he => s.2 (WeierstrassCurve.Projective.Point.ext (Quotient.sound he))
        rw [WeierstrassCurve.Projective.add_of_not_equiv hne] at hns
        exact ⟨ne_zero_of_nonsingular hns, (hwp _).mpr hns.1⟩⟩
    have hpoly : Continuous fun p : Fin 3 → K => W.addXYZ p r.1 :=
      continuous_pi fun i => by
        fin_cases i <;> simp [WeierstrassCurve.Projective.addXYZ, WeierstrassCurve.Projective.addX,
          WeierstrassCurve.Projective.addY, WeierstrassCurve.Projective.addZ,
          WeierstrassCurve.Projective.negAddY, WeierstrassCurve.Projective.negY] <;> fun_prop
    have hF : Continuous F :=
      (hpoly.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    refine (continuous_coinduced_rng.comp hF).congr fun s => ?_
    apply WeierstrassCurve.Projective.Point.ext
    have hne : ¬ s.1.1 ≈ r.1 := fun he => s.2 (WeierstrassCurve.Projective.Point.ext (Quotient.sound he))
    show (⟦W.addXYZ s.1.1 r.1⟧ : WeierstrassCurve.Projective.PointClass K) = ⟦W.add s.1.1 r.1⟧
    rw [WeierstrassCurve.Projective.add_of_not_equiv hne]
  exact hcontOn.continuousAt (hV.mem_nhds h)

/-- Translation by `Q` is continuous everywhere WITHOUT a second addition law: away from `Q` use `addXYZ(·, Q)`; at
`P₀ = Q` factor `τ_Q = τ_{Q-R} ∘ τ_R` through any `R ≠ Q` with `Q + R ≠ Q - R`, so both factors are evaluated off their
diagonals. Such an `R` exists unless `E(K_v)` has at most 5 points, where the quotient is finite outright. -/
lemma continuous_add_right_of_aux (W : WeierstrassCurve.Projective K) [W.IsElliptic] (Q : W.Point)
    (hR : ∃ R : W.Point, R ≠ Q ∧ Q + R ≠ Q - R) :
    @Continuous W.Point W.Point (projTop W) (projTop W) (fun P => P + Q) := by
  letI := projTop W
  rw [continuous_iff_continuousAt]
  intro P₀
  by_cases h : P₀ = Q
  · subst h
    obtain ⟨R, hRQ, h2⟩ := hR
    have hfac : (fun P : W.Point => P + P₀) = (fun P => P + (P₀ - R)) ∘ (fun P => P + R) := by
      funext P; simp only [Function.comp]; abel
    rw [hfac]
    exact ContinuousAt.comp (continuousAt_add_right_of_ne W (P₀ - R) (P₀ + R) h2)
      (continuousAt_add_right_of_ne W R P₀ (Ne.symm hRQ))
  · exact continuousAt_add_right_of_ne W Q P₀ h

end TopCurve

open scoped WeierstrassCurve.Projective in
/-- Bad reduction, finite index from the lane, with `E₀` given as the nonsingular-reduction subgroup: openness of
`E₀` in the quotient topology is openness of its preimage among primitive solutions (`isOpen_coinduced`). -/
lemma finite_E0_quotient_bad {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic)
    (H : AddSubgroup (W.map (algebraMap R K)).Point)
    (hsep : haveI := hE; @SeparatelyContinuousAdd _ (intTop (K := K) W) _)
    (hpre : haveI := hE; IsOpen (toPtR (K := K) W ⁻¹' (H : Set (W.map (algebraMap R K)).Point))) :
    Finite ((W.map (algebraMap R K)).Point ⧸ H) := by
  haveI := hE
  have hopen : @IsOpen _ (intTop (K := K) W) (H : Set (W.map (algebraMap R K)).Point) :=
    isOpen_coinduced.mpr hpre
  exact @AddSubgroup.quotient_finite_of_isOpen _ _ (intTop (K := K) W) hsep
    (compactSpace_intTop (K := K) (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R)) W) H hopen

open scoped Classical in
/-- On an infinite point group, every `Q` has an escape point `R`: `R ≠ Q` and `Q + R ≠ Q - R` (i.e. `2R ≠ 0`). -/
theorem point_escape {K : Type*} [Field K] (W : WeierstrassCurve.Projective K) [W.IsElliptic]
    [Infinite W.Point] (Q : W.Point) : ∃ R : W.Point, R ≠ Q ∧ Q + R ≠ Q - R := by
  by_contra hno
  push_neg at hno
  -- every R ≠ Q is 2-torsion
  have h2 : ∀ R : W.Point, R ≠ Q → (2 : ℤ) • R = 0 := fun R hR => by
    have h := hno R hR
    have hR' : Q + R = Q + -R := by rw [h, sub_eq_add_neg]
    have hneg : R = -R := add_left_cancel hR'
    rw [two_zsmul]
    nth_rewrite 2 [hneg]
    exact add_neg_cancel R
  -- E[2] is finite (TauCeti, transported along the projective/affine equivalence)
  haveI : Finite (AddSubgroup.torsionBy W.Point 2) := by
    haveI hA := WeierstrassCurve.finite_torsionBy (W := (W : WeierstrassCurve K)) (n := 2) two_ne_zero
    let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv W
    exact Finite.of_injective
      (fun x : AddSubgroup.torsionBy W.Point 2 =>
        (⟨e x, by
          have hx : (2 : ℤ) • (x : W.Point) = 0 := x.2; show (2 : ℤ) • e x = 0; rw [← map_zsmul, hx, map_zero]⟩ :
          AddSubgroup.torsionBy W.toAffine.Point 2))
      fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val hxy))
  -- so E = {Q} ∪ E[2] is finite: contradiction
  have hfin : (Set.univ : Set W.Point).Finite := by
    refine ((Set.toFinite (AddSubgroup.torsionBy W.Point 2 : Set W.Point)).insert Q).subset fun R _ => ?_
    by_cases hRQ : R = Q
    · exact Or.inl hRQ
    · exact Or.inr (by show (2 : ℤ) • R = 0; exact h2 R hRQ)
  exact Set.infinite_univ hfin

open scoped WeierstrassCurve.Projective in
/-- `E₀` is open in the lane's quotient topology: a primitive solution lies over `E₀` exactly when
its own reduction is nonsingular (scaling by a unit of `R` preserves nonsingularity), and that
condition depends only on the coordinates modulo the open maximal ideal. -/
lemma preimage_E0_open {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic) :
    haveI := hE; IsOpen (toPtR (K := K) W ⁻¹'
      {P | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
        (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| q ·)}) := by
  haveI := hE
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  -- a nonsingular reduction has a unit coordinate
  have unit_of_ns : ∀ q : Fin 3 → R,
      (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| q ·) →
      ∃ i, IsUnit (q i) := by
    intro q hns
    by_contra hcon
    push_neg at hcon
    have h0 : (fun i => IsLocalRing.residue R (q i)) = 0 := by
      funext i
      exact (IsLocalRing.residue_eq_zero_iff _).mpr
        ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hcon i)))
    rw [h0] at hns
    simp [WeierstrassCurve.Projective.nonsingular_iff] at hns
  have key : ∀ p : SR W, (∃ q : Fin 3 → R,
      (toPtR (K := K) W p).point = ⟦(algebraMap R K <| q ·)⟧ ∧
      (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| q ·)) ↔
      (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| p.1 ·) := by
    intro p
    constructor
    · rintro ⟨q, hq, hns⟩
      obtain ⟨i, hi⟩ := unit_of_ns q hns
      obtain ⟨j, hj⟩ := p.2.1
      have hpq : (fun k => algebraMap R K (p.1 k)) ≈ (fun k => algebraMap R K (q k)) :=
        Quotient.exact hq
      obtain ⟨u, hu⟩ := hpq
      have hu' : ∀ k, (u : K) * algebraMap R K (q k) = algebraMap R K (p.1 k) := fun k =>
        congrFun hu k
      set c : R := p.1 i * ↑hi.unit⁻¹ with hc
      have huc : (u : K) = algebraMap R K c := by
        have h1 := hu' i
        have hqi : algebraMap R K (q i) ≠ 0 := by
          intro h
          exact (hi.map (algebraMap R K)).ne_zero h
        rw [hc, map_mul, ← h1, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
      have hpc : ∀ k, p.1 k = c * q k := by
        intro k
        apply hinj
        rw [map_mul, ← huc, hu' k]
      have hcu : IsUnit c := by
        have : IsUnit (c * q j) := by rw [← hpc j]; exact hj
        exact isUnit_of_mul_isUnit_left this
      have hres : (fun k => IsLocalRing.residue R (p.1 k)) =
          IsLocalRing.residue R c • (fun k => IsLocalRing.residue R (q k)) := by
        funext k
        rw [hpc k, map_mul]
        rfl
      rw [hres]
      exact (WeierstrassCurve.Projective.nonsingular_smul _ (hcu.map _)).mpr hns
    · intro hns
      exact ⟨p.1, rfl, hns⟩
  have hm : IsOpen ((IsLocalRing.maximalIdeal R : Ideal R) : Set R) :=
    IsLocalRing.isOpen_maximalIdeal R
  have hset : IsOpen {p : SR W |
      (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| p.1 ·)} := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    refine ⟨{p' : SR W | ∀ k, p'.1 k - p.1 k ∈ IsLocalRing.maximalIdeal R}, ?_, ?_, ?_⟩
    · intro p' hp'
      have hrr : (fun k => IsLocalRing.residue R (p'.1 k)) =
          (fun k => IsLocalRing.residue R (p.1 k)) := by
        funext k
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        exact hp' k
      show (W.map (IsLocalRing.residue R)).Nonsingular (fun k => IsLocalRing.residue R (p'.1 k))
      rw [hrr]
      exact hp
    · have hEq : {p' : SR W | ∀ k, p'.1 k - p.1 k ∈ IsLocalRing.maximalIdeal R} =
          ⋂ k, (fun p' : SR W => p'.1 k - p.1 k) ⁻¹'
            ((IsLocalRing.maximalIdeal R : Ideal R) : Set R) := by
        ext p'
        simp
      rw [hEq]
      exact isOpen_iInter_of_finite fun k =>
        hm.preimage (((continuous_apply k).comp continuous_subtype_val).sub continuous_const)
    · intro k
      simp
  have hpre : toPtR (K := K) W ⁻¹'
      {P | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
        (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| q ·)} =
      {p : SR W | (W.map (IsLocalRing.residue R)).Nonsingular (IsLocalRing.residue R <| p.1 ·)} :=
    Set.ext key
  rw [hpre]
  exact hset

open scoped WeierstrassCurve.Projective in
/-- Addition is separately continuous in the lane's quotient topology: the bridge `intTop_eq_projTop` moves it to
the field-side topology, where right translation by `Q` is continuous as soon as some `R ≠ Q` has `Q + R ≠ Q - R`
(`continuous_add_right_of_aux`, two translations each used off its own diagonal); left translation is the same by
commutativity. -/
lemma sep_add_intTop_full {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (hopen : IsOpen (Set.range (algebraMap R K)))
    (hemb : Topology.IsInducing (algebraMap R K))
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic)
    (hR : haveI := hE; ∀ Q : (W.map (algebraMap R K)).Point, ∃ R' : (W.map (algebraMap R K)).Point,
      R' ≠ Q ∧ Q + R' ≠ Q - R') :
    haveI := hE; @SeparatelyContinuousAdd _ (intTop (K := K) W) _ := by
  haveI := hE
  rw [intTop_eq_projTop (K := K) (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R))
    hopen hemb W]
  letI : TopologicalSpace (W.map (algebraMap R K)).Point := projTop (W.map (algebraMap R K))
  refine ⟨fun {a} => ?_, fun {a} => continuous_add_right_of_aux _ a (hR a)⟩
  have hcomm : (fun x : (W.map (algebraMap R K)).Point => a + x) = (fun x => x + a) :=
    funext fun x => add_comm a x
  rw [hcomm]
  exact continuous_add_right_of_aux _ a (hR a)

open scoped WeierstrassCurve.Projective in
/-- Bad reduction, finite index, every case: a finite point group has a finite quotient outright; an infinite one
always has a translation escape point (`hesc`), which gives separate continuity of addition for the lane topology. -/
lemma finite_E0_quotient_bad2 {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (hopen : IsOpen (Set.range (algebraMap R K)))
    (hemb : Topology.IsInducing (algebraMap R K))
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic)
    (H : AddSubgroup (W.map (algebraMap R K)).Point)
    (hesc : haveI := hE; Infinite (W.map (algebraMap R K)).Point →
      ∀ Q : (W.map (algebraMap R K)).Point, ∃ R' : (W.map (algebraMap R K)).Point,
        R' ≠ Q ∧ Q + R' ≠ Q - R')
    (hpre : haveI := hE; IsOpen (toPtR (K := K) W ⁻¹' (H : Set (W.map (algebraMap R K)).Point))) :
    Finite ((W.map (algebraMap R K)).Point ⧸ H) := by
  haveI := hE
  rcases finite_or_infinite (W.map (algebraMap R K)).Point with hfin | hinf
  · exact Finite.of_surjective _ (QuotientAddGroup.mk_surjective (s := H))
  · exact finite_E0_quotient_bad W hE H (sep_add_intTop_full hopen hemb W hE (hesc hinf)) hpre

open scoped WeierstrassCurve.Projective in
/-- Bad reduction, finite index, no side condition: the infinite case's escape point is `point_escape`
(`E = {Q} ∪ E[2]` would be finite, TauCeti's `finite_torsionBy`). -/
lemma finite_E0_quotient_bad3 {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [Finite (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]
    (hopen : IsOpen (Set.range (algebraMap R K)))
    (hemb : Topology.IsInducing (algebraMap R K))
    (W : WeierstrassCurve.Projective R) (hE : (W.map (algebraMap R K)).IsElliptic)
    (H : AddSubgroup (W.map (algebraMap R K)).Point)
    (hpre : haveI := hE; IsOpen (toPtR (K := K) W ⁻¹' (H : Set (W.map (algebraMap R K)).Point))) :
    Finite ((W.map (algebraMap R K)).Point ⧸ H) := by
  haveI := hE
  exact finite_E0_quotient_bad2 hopen hemb W hE H
    (fun hinf Q => by haveI := hinf; exact point_escape (W.map (algebraMap R K)) Q) hpre


/-!
The BSD limit in its classical form (12-22, for `Q2a_limit_at_one` in fullBSD_Q).
For an entire `L` with a zero of exact order `r` at `1`, the trailing coefficient at `1` is
`L^{(r)}(1) / r!`, so the frozen limit `(s-1)^(-r) L(s) → c` is the literature's
`L^{(r)}(E,1)/r! = c`.
-/

open Filter Topology

theorem trailing_eq_iteratedDeriv (L : ℂ → ℂ) (hL : Differentiable ℂ L) (r : ℕ)
    (hord : meromorphicOrderAt L 1 = r) :
    meromorphicTrailingCoeffAt L 1 = iteratedDeriv r L 1 / (r.factorial : ℂ) := by
  classical
  have ha : AnalyticAt ℂ L 1 := hL.analyticAt 1
  have hord' : analyticOrderAt L 1 = r := by
    have h := ha.meromorphicOrderAt_eq
    rw [hord] at h
    cases hn : analyticOrderAt L 1 with
    | top => rw [hn] at h; simp at h
    | coe m =>
      rw [hn] at h
      have hm : ((r : ℤ) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ) := by simpa using h
      have hrm : (r : ℤ) = m := WithTop.coe_injective hm
      have : m = r := by exact_mod_cast hrm.symm
      rw [this]
  obtain ⟨g, hg, hg0, hfg⟩ := ha.analyticOrderAt_eq_natCast.mp hord'
  have htrail : meromorphicTrailingCoeffAt L 1 = g 1 := by
    apply hg.meromorphicTrailingCoeffAt_of_eq_nhdsNE
    rw [hord]
    filter_upwards [nhdsWithin_le_nhds hfg] with z hz
    rw [hz]
    simp [zpow_natCast]
  set R₁ : ℂ → ℂ := fun z => if z = 1 then g 1 else L z / (z - 1) ^ r with hR₁
  have hloc : ∀ᶠ z in 𝓝 (1 : ℂ), R₁ z = g z := by
    filter_upwards [hfg] with z hz
    by_cases h1 : z = 1
    · subst h1; simp [hR₁]
    · have hne : (z - 1) ^ r ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h1)
      simp only [hR₁, if_neg h1, hz, smul_eq_mul]
      field_simp
  have hR₁an : ∀ z, AnalyticAt ℂ R₁ z := by
    intro z
    by_cases h1 : z = 1
    · subst h1
      exact hg.congr (hloc.mono fun w hw => hw.symm)
    · have hev : (fun w => L w / (w - 1) ^ r) =ᶠ[𝓝 z] R₁ := by
        filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
        have hw' : w ≠ 1 := hw
        simp [hR₁, if_neg hw']
      have hpow : AnalyticAt ℂ (fun w : ℂ => (w - 1) ^ r) z := by fun_prop
      have hz : (z - 1) ^ r ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h1)
      exact ((hL.analyticAt z).div hpow hz).congr hev
  have hfac : ∀ z, L z = (z - 1) ^ (r + 0) * R₁ z := by
    intro z
    by_cases h1 : z = 1
    · subst h1
      have h0 := hfg.self_of_nhds
      rw [h0]
      simp [hR₁, smul_eq_mul]
    · have hne : (z - 1) ^ r ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h1)
      simp only [hR₁, if_neg h1, add_zero]
      field_simp
  obtain ⟨R₂, -, hR₂⟩ :=
    iteratedDeriv_mul_pow_sub_of_analytic (k := r) (t := 0) (z₀ := (1 : ℂ)) hR₁an hfac
  have hd := hR₂ 1
  simp only [sub_self, pow_zero, one_mul, zero_mul, add_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hd
  have hR1 : R₁ 1 = g 1 := by simp [hR₁]
  have hfact : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [htrail, hd, hR1]
  field_simp

/-- The frozen BSD limit is the classical derivative statement. -/
theorem bsd_limit_iff_derivative (L : ℂ → ℂ) (hL : Differentiable ℂ L) (r : ℕ)
    (hord : meromorphicOrderAt L 1 = r) (c : ℂ) :
    Tendsto ((fun x : ℂ => x - 1) ^ (-(meromorphicOrderAt L 1).untop₀) • L) (𝓝[≠] (1 : ℂ)) (𝓝 c) ↔
      iteratedDeriv r L 1 / (r.factorial : ℂ) = c := by
  have hT := (hL.analyticAt 1).meromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt
  rw [← trailing_eq_iteratedDeriv L hL r hord]
  exact ⟨fun h => tendsto_nhds_unique hT h, fun h => h ▸ hT⟩


/-!
The BSD limit's left side is real (12-22, for `Q2a_derivative_form` in fullBSD_Q).
An entire `L` with `conj (L (conj z)) = L z` (the proof's `heq`, from real Dirichlet coefficients)
has every iterated derivative real on the real axis; so `L^{(r)}(1)/r!` is a real number and the
frontier identity is an identity of reals.
-/

open ComplexConjugate

theorem deriv_conj_symm {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hsym : ∀ z, conj (f (conj z)) = f z) :
    ∀ z, conj (deriv f (conj z)) = deriv f z := by
  intro z
  have h1 : HasDerivAt (fun w => conj (f (conj w))) (conj (deriv f (conj z))) (conj (conj z)) :=
    (hf (conj z)).hasDerivAt.conj_conj
  rw [Complex.conj_conj] at h1
  have hfun : (fun w => conj (f (conj w))) = f := funext hsym
  rw [hfun] at h1
  exact h1.deriv.symm

theorem iteratedDeriv_conj_symm {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsym : ∀ z, conj (f (conj z)) = f z) (n : ℕ) :
    ∀ z, conj (iteratedDeriv n f (conj z)) = iteratedDeriv n f z := by
  have hcd : ContDiff ℂ ⊤ f := hf.contDiff
  induction n with
  | zero => simpa using hsym
  | succ n ih =>
    have hdn : Differentiable ℂ (iteratedDeriv n f) :=
      hcd.differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
    intro z
    rw [iteratedDeriv_succ]
    exact deriv_conj_symm hdn ih z

theorem iteratedDeriv_real {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsym : ∀ z, conj (f (conj z)) = f z) (n : ℕ) (x : ℝ) :
    (iteratedDeriv n f x).im = 0 := by
  have h := iteratedDeriv_conj_symm hf hsym n x
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h


/-- Real (integer) Dirichlet coefficients make an entire continuation conjugation-symmetric. -/
theorem conj_symm_of_LSeries {L : ℂ → ℂ} (hL : Differentiable ℂ L) (a : ℕ → ℤ)
    (hagree : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (a n : ℂ)) s) :
    ∀ z, conj (L (conj z)) = L z := by
  set M : ℂ → ℂ := fun s => conj (L (conj s)) with hMdef
  have hM : Differentiable ℂ M := fun z => by
    simpa [hMdef, Function.comp_def] using (hL (conj z)).conj_conj
  have hMagree : ∀ s : ℂ, 3 / 2 < s.re → M s = L s := by
    intro s hs
    have hs' : 3 / 2 < (conj s).re := by simpa using hs
    simp only [hMdef]
    rw [hagree _ hs', hagree _ hs, LSeries, LSeries, Complex.conj_tsum]
    congr 1
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · simp
    · have harg : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_pos.ne
      rw [map_div₀, Complex.cpow_conj _ _ harg]
      simp [Complex.conj_conj, map_intCast]
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : M =ᶠ[nhds (2 : ℂ)] L :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds (by norm_num)) fun s hs => hMagree s hs
  have heq : Set.EqOn M L Set.univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hM.analyticAt z)
      (fun z _ => hL.analyticAt z) isPreconnected_univ (Set.mem_univ 2) hev
  intro z
  simpa [hMdef] using heq (Set.mem_univ z)

/-- Both pieces together: every Taylor coefficient at 1 of an entire L-function with integer
coefficients is real. -/
theorem iteratedDeriv_real_of_LSeries {L : ℂ → ℂ} (hL : Differentiable ℂ L) (a : ℕ → ℤ)
    (hagree : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (a n : ℂ)) s) (n : ℕ) :
    iteratedDeriv n L 1 = ((iteratedDeriv n L 1).re : ℂ) := by
  have h := iteratedDeriv_real hL (conj_symm_of_LSeries hL a hagree) n 1
  rw [Complex.ofReal_one] at h
  exact Complex.ext (by simp) (by simp [h])

end Alg

/-- OM7 (/solve 12-22): two positive rationals with the same p-adic valuation at every prime are equal
(the file's own valuation argument, banked as one lemma so every rank's leading-term goal can use it). -/
theorem rat_eq_of_pos_padic (x y : ℚ) (hx : 0 < x) (hy : 0 < y)
    (h : ∀ p : ℕ, p.Prime → padicValRat p x = padicValRat p y) : x = y := by
  have key : ∀ x : ℚ, 0 < x → (∀ p : ℕ, p.Prime → padicValRat p x = 0) → x = 1 := by
    intro x hx hv
    have hnum0 : x.num ≠ 0 := Rat.num_ne_zero.mpr hx.ne'
    have hval : ∀ p : ℕ, p.Prime → padicValNat p x.num.natAbs = padicValNat p x.den := by
      intro p hp'
      haveI := Fact.mk hp'
      have h := hv p hp'
      rw [← Rat.num_div_den x, padicValRat.div (by exact_mod_cast hnum0) (by exact_mod_cast x.den_nz),
        padicValRat.of_int, padicValRat.of_nat] at h
      simp only [padicValInt] at h
      omega
    have hnum : x.num.natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp', hpd⟩ := Nat.exists_prime_and_dvd hne
      haveI := Fact.mk hp'
      have hpden : ¬ p ∣ x.den := fun hd => hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced hpd hd)
      have h1 := hval p hp'
      rw [padicValNat.eq_zero_of_not_dvd hpden] at h1
      have := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hnum0) hpd
      omega
    have hden : x.den = 1 := by
      by_contra hne
      obtain ⟨p, hp', hpd⟩ := Nat.exists_prime_and_dvd hne
      haveI := Fact.mk hp'
      have hpnum : ¬ p ∣ x.num.natAbs := fun hd => hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced hd hpd)
      have h1 := hval p hp'
      rw [padicValNat.eq_zero_of_not_dvd hpnum] at h1
      have := one_le_padicValNat_of_dvd x.den_nz hpd
      omega
    have hnum1 : x.num = 1 := by
      have := Rat.num_pos.mpr hx
      omega
    rw [← Rat.num_div_den x, hnum1, hden]; norm_num
  have h1 := key (x / y) (div_pos hx hy) (fun p hp' => by
    haveI := Fact.mk hp'
    rw [padicValRat.div hx.ne' hy.ne', h p hp', sub_self])
  exact (div_eq_one_iff_eq hy.ne').mp h1

end Q4aProof
end Q4aPaste

namespace FullBSDQ

instance mordellWeilProved {K : Type*} [Field K] [_root_.NumberField K] [DecidableEq K] (E : Affine K)
    [E.IsElliptic] : Module.Finite ℤ E.Point :=
  Module.Finite.iff_addGroup_fg.mpr Affine.fg_point_of_numberField

namespace NumberField

open _root_.NumberField

variable {K : Type*} [Field K] [_root_.NumberField K] [DecidableEq K] (E : Affine K)

noncomputable def bsdQuotient [E.IsElliptic] [Module.Finite ℤ E.Point] : ℝ :=
  E.period * Affine.Point.regulator E * Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

def StrongBSD [E.IsElliptic] [Module.Finite ℤ E.Point] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

end NumberField

set_option maxHeartbeats 2000000 in
-- RS23a (restart step 12 refire): tangent nonsingular wired through nonsingular_of_line_on_cubic (bridge lemma proved)
-- RS22a (restart step 12 refire): nonsingularity over K read off P, Q in one-line blocks (convert using 2)
-- RS20a (restart step 12 thinkbigger): chord point nonzero proved; nonsingularity over K of q1, q2 named
-- RS19b: membership passed directly in the nonempty step
-- RS19a (restart step 11 shot at the gap): primitive factorisation over the DVR proved; chord point nonzero named
-- RS18a (restart step 11 kbk process r1): RS16a + kernel receipts for the tangent and primitivity lemmas
-- RS16a (restart step 10 refire): lemma orientation fixed, primitive-part hole made visible
-- RS15c (restart step 10 thinkbigger): tangent case K-side by add_eq_smul_of_not_equiv; holes = primitive part + nonsingular reduction
-- RS14a (restart step 9 jspace): tangent case split off before the witness: the false hole becomes the true Silverman VII.2.1 tangent statement
-- RS13a (restart step 8 thinkbigger): K-equivalence descends for primitive reps (FaithfulSMul injectivity)
-- RS11a (restart step 6): literature form; Algebra Q K_v instances agree by Subsingleton
-- RS10c (restart step 6): literature form + comp_def then congr
-- RS9c (restart step 6): literature form + rw with the lemmas directly
-- RS8b (restart step 6 thinkbigger): explicit W + literature-form frontier
-- RS7b (restart step 5 refire): literature-form frontier + K-witness, explicit dblXYZ/addXYZ
-- RS6b: RS6a with the analytic frontier as rationality + p-part (literature form)
-- RS6a (restart step 5 impossible): witness chosen by K-equivalence; coordinate step closed in every case
-- RS5g: (card^2).im = 0 by pow_two
-- RS5f: imaginary part closed directly (rw hL1im, then the cast quotient's im = 0)
-- RS5e: RS5d + imaginary part of Sha*prod c/tors^2 closed
-- RS5d (restart step 4 thinkbigger): all three routes together
-- RS4a (kbk process r1): coordinate reduction over K_v closed by add_map_of_reflect where K-equivalence reflects
-- RS3a (restart step 2 shot): Q2a split by rank; rank 0 carries Reg = 1, c = L(E,1)
-- RS2a (restart step 2 thinkbigger): the whole analytic frontier is ONE statement, the BSD leading formula; hQ1 follows from it
/-! OM51p: gl takes its det != 0 branch (det of the identity is 1), then Umat 0 = 1 entrywise
    OM51o: Umat 0 = 1 entrywise by rfl after ext (the vault's simp alternatives do not close it in this file's simp set)
    OM51n: Eichler limit at the cusp 0 (ported verbatim from ALC1i, kernel-checked there on standard axioms) -/
namespace FullBSDQ.Formalizer.Eichler

open Filter Topology
open OAI.NumberTheory.Transcendence.MixedTate.Modular

theorem eichler_at_zero (f : Newform) :
    Tendsto (fun y : ℝ => f.eichler ((y : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (eConst (Umat 0 * qsl ModularGroup.S) f)) := by
  simpa using f.vertical 0

theorem eichler_at_zero_symbol (f : Newform) :
    Tendsto (fun y : ℝ => f.eichler ((y : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (symbol ModularGroup.S f)) := by
  have hU : Umat (0 : ℚ) = 1 := by
    unfold Umat Bmat gl
    rw [dif_pos (by simp [Matrix.det_fin_two_of])]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  simpa [hU, eConst_symbol] using eichler_at_zero f

/-- The same limit for the newform OpenAI's modularity theorem attaches to `E`. -/
theorem eichler_at_zero_of_curve (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ f : Newform, f.eps = 1 ∧ (∀ n : ℕ, f.a n = E.LFunction n) ∧
      Tendsto (fun y : ℝ => f.eichler ((y : ℂ) * Complex.I)) (𝓝[>] 0)
        (𝓝 (eConst (Umat 0 * qsl ModularGroup.S) f)) := by
  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled E
  exact ⟨f, hf1, hfa, eichler_at_zero f⟩

end FullBSDQ.Formalizer.Eichler

/-! OM53a: L(E,1) as the Mellin integral of E's Gamma0(N) cusp form for every E/Q (ported verbatim from the vault's ALC1z4, kernel-checked there on propext/choice/Quot.sound) -/
namespace FullBSDQ.Formalizer.LValue

open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter
open OAI.NumberTheory.RankCircuits.XL.Classic OAI.NumberTheory.RankCircuits.XL.Classic.Cadence

theorem form_of_curve (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (_ : NeZero N) (f : CuspForm (Gamma0 N) 2) (w : ℂ), (w = 1 ∨ w = -1) ∧
      OAI.NumberTheory.Transcendence.MixedTate.Modular.fricke N f = -w • (f : ℍ → ℂ) ∧
      ∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L → L = plain f := by
  obtain ⟨A, ⟨N, hn⟩, hp⟩ := OAI.NumberTheory.RankCircuits.LT.modularity E inferInstance
  haveI : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, he⟩ := hn.cusp
  have key : ∀ w : ℂ, w ≠ 0 → OAI.NumberTheory.Transcendence.MixedTate.Modular.fricke N f = -w • (f : ℍ → ℂ) →
      ∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L → L = plain f := by
    intro w hw hfe L hL
    obtain ⟨hd, -⟩ := fe hw hfe
    have hpd := plain_diff hd
    have hopen : IsOpen {z : ℂ | (3/2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    apply (hL.1.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
      (hpd.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2)
    filter_upwards [hopen.mem_nhds (by norm_num : (3/2 : ℝ) < (2 : ℂ).re)] with z hz
    have hz' : 3/2 < z.re := hz
    have h2 : HasProd (OAI.NumberTheory.EllipticRank.localFactor E z) (plain f z) := by
      rw [plain_eq hs hz']
      unfold OAI.NumberTheory.EllipticRank.localFactor
      simp_rw [hp]
      exact A.euler hz'
    exact (hL.2 z hz').unique h2
  rcases he with he | he
  · exact ⟨N, inferInstance, f, -1, Or.inr rfl, by simpa using he, key (-1) (by norm_num) (by simpa using he)⟩
  · exact ⟨N, inferInstance, f, 1, Or.inl rfl, by simpa using he, key 1 one_ne_zero (by simpa using he)⟩

theorem plain_one (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2) :
    plain f 1 = ((2 * Real.pi / Real.sqrt N : ℝ) : ℂ) * ∫ x in Set.Ioi (0:ℝ), f (ray (Real.sqrt N) x) := by
  simp only [plain, completed, scale, mellin, sub_self, Complex.cpow_zero, one_smul, Complex.Gamma_one, inv_one,
    mul_one, Complex.cpow_neg_one, inv_inv]
  first | ring | rw [mul_comm]

/-- **Hecke's integral at s = 1, for every E/ℚ.** Every L-function of E (entire, Euler product on Re s > 3/2) takes at
s = 1 the value (2π/√N) ∫₀^∞ f(ix/√N) dx of E's Fricke-eigen weight-2 cusp form f of level N. -/
theorem L_one_eq_integral (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (_ : NeZero N) (f : CuspForm (Gamma0 N) 2) (w : ℂ), (w = 1 ∨ w = -1) ∧
      OAI.NumberTheory.Transcendence.MixedTate.Modular.fricke N f = -w • (f : ℍ → ℂ) ∧
      ∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L →
        L 1 = ((2 * Real.pi / Real.sqrt N : ℝ) : ℂ) * ∫ x in Set.Ioi (0:ℝ), f (ray (Real.sqrt N) x) := by
  obtain ⟨N, hN, f, w, hw, hfe, hL⟩ := form_of_curve E
  exact ⟨N, hN, f, w, hw, hfe, fun L hl => by rw [hL L hl]; exact plain_one N f⟩

end FullBSDQ.Formalizer.LValue

/-! OM54a: the vault's Link + PeriodLink blocks (ALC1z3/z5, kernel-checked there on propext/choice/Quot.sound), ported verbatim -/
namespace FullBSDQ.Formalizer.Link

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.MixedTate.Modular

theorem ray_tendsto : Tendsto (fun t : ℝ => UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I)) atTop
    UpperHalfPlane.atImInfty := by
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hz : 0 < ((t : ℂ) * Complex.I).im := by simpa using ht
  simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem eichler_ray (f : Newform) (y : ℝ) (hy : 0 < y) :
    f.eichler ((y : ℂ) * Complex.I) =
      2 * Real.pi * ∫ t in Set.Ioi y, (f : UpperHalfPlane → ℂ) (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I)) := by
  have hE : EichlerTheory := EichlerTheory.assemblyStep
  set h : ℝ → ℂ := fun t => (f : UpperHalfPlane → ℂ) (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I)) with hh
  set g : ℝ → ℂ := fun t => f.eichler ((t : ℂ) * Complex.I) with hg
  have hder : ∀ t : ℝ, 0 < t → HasDerivAt g (-(2 * Real.pi : ℂ) * h t) t := by
    intro t ht
    have hz : 0 < ((t : ℂ) * Complex.I).im := by simpa using ht
    have h1 := hE.deriv f (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I))
    have hpt : ((UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I) : UpperHalfPlane) : ℂ) = (t : ℂ) * Complex.I := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    rw [hpt] at h1
    have h2 : HasDerivAt (fun w : ℂ => w * Complex.I) Complex.I (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const Complex.I
    have h3 : HasDerivAt (f.eichler ∘ fun w : ℂ => w * Complex.I)
        (2 * Real.pi * Complex.I * h t * Complex.I) (t : ℂ) := h1.comp (t : ℂ) h2
    have h4 := h3.comp_ofReal
    refine HasDerivAt.congr_deriv h4 ?_
    linear_combination (2 * Real.pi * h t) * Complex.I_sq
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 := (hE.infinity f).comp ray_tendsto
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hz : 0 < ((x : ℂ) * Complex.I).im := by simpa using hx
    simp only [Function.comp, hg]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have hcont : ContinuousWithinAt g (Set.Ici y) y := (hder y hy).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℂ ((f : UpperHalfPlane → ℂ) ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo f.form)
  have hcontOn : ContinuousOn h (Set.Ici y) := by
    have hm : Set.MapsTo (fun t : ℝ => (t : ℂ) * Complex.I) (Set.Ici y) {z : ℂ | 0 < z.im} := by
      intro t ht
      have : 0 < t := lt_of_lt_of_le hy ht
      simpa using this
    exact hdiffOn.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * Complex.I).continuousOn hm
  obtain ⟨c, hc, ho⟩ := CuspFormClass.exp_decay_atImInfty' f.form
  have hO : h =O[atTop] fun t => Real.exp (-c * t) := by
    have h1 := ho.comp_tendsto ray_tendsto
    refine h1.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hz : 0 < ((t : ℂ) * Complex.I).im := by simpa using ht
    simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have hk : IntegrableOn (fun t => ‖h t‖) (Set.Ioi y) :=
    integrable_of_isBigO_exp_neg hc (continuous_norm.comp_continuousOn hcontOn) hO.norm_left
  have hhint : IntegrableOn h (Set.Ioi y) :=
    Integrable.mono' hk ((hcontOn.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (ae_of_all _ fun t => le_rfl)
  have hint : IntegrableOn (fun t => -(2 * Real.pi : ℂ) * h t) (Set.Ioi y) :=
    Integrable.const_mul hhint (-(2 * Real.pi : ℂ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun t ht => hder t (lt_trans hy ht)) hint hlim
  rw [integral_const_mul] at hftc
  simp only [hg] at hftc
  linear_combination hftc

end FullBSDQ.Formalizer.Link

/-! ## The period link L(E,1) = {0, i∞}_f, for every elliptic curve over ℚ (ALC1z5, 12-22)

The coefficient match below is OpenAI's own argument (BSD/WeakBSD, kept private there), restated publicly: matching local
polynomials force the Atlas coefficients to equal a_n(E). Then the Coda form and the modularity newform have the same
q-expansion, so they are the same function on ℍ, and Hecke's integral meets the Eichler integral at the cusp 0. -/

namespace OAI.NumberTheory.BSD
open _root_.OAI.NumberTheory.RankCircuits.XL.Classic _root_.OAI.NumberTheory.Transcendence.Modularity

theorem atlas_coeff_formalizer (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q)
    (n : ℕ) : E.LFunction n = A.coeff n := by
  have hpair (q : Nat.Primes) : EC.pair E q = (A.trace q, A.det q) := by
    have h := hp q
    rw [EC.localPolynomial_eq, Atlas.poly] at h
    have ht := congrArg (fun f : Polynomial ℤ => f.coeff 1) h
    have hd := congrArg (fun f : Polynomial ℤ => f.coeff 2) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at ht hd
    exact Prod.ext (by simpa [EC.pair] using ht) (by simpa [EC.pair] using hd)
  have he : (⟨A.coeff, A.coeff_zero⟩ : ArithmeticFunction ℤ) = euler A.trace A.det := by
    refine (eq_euler_iff ..).2 ⟨A.coeff_one, ?_⟩
    intro q m
    simp only [ArithmeticFunction.coe_mk, A.coeff_rec q m, mul_ite, mul_zero, sub_add_cancel]
  rw [EC.LFunction_eq]
  simp only [hpair]
  exact congrArg (fun f : ArithmeticFunction ℤ => f n) he.symm

end OAI.NumberTheory.BSD

namespace FullBSDQ.Formalizer.PeriodLink

open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology
open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.MixedTate.Modular

theorem L_eq_plain (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {N : ℕ} [NeZero N] (F : CuspForm (Gamma0 N) 2) (hs : Score F A.tune) {w : ℂ} (hw : w ≠ 0)
    (hfe : fricke N F = -w • (F : ℍ → ℂ)) (L : ℂ → ℂ)
    (hL : OAI.NumberTheory.EllipticRank.IsLFunction E L) : L = Cadence.plain F := by
  obtain ⟨hd, -⟩ := Cadence.fe hw hfe
  have hpd := Cadence.plain_diff hd
  have hopen : IsOpen {z : ℂ | (3/2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply (hL.1.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hpd.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2)
  filter_upwards [hopen.mem_nhds (by norm_num : (3/2 : ℝ) < (2 : ℂ).re)] with z hz
  have hz' : 3/2 < z.re := hz
  have h2 : HasProd (OAI.NumberTheory.EllipticRank.localFactor E z) (Cadence.plain F z) := by
    rw [Cadence.plain_eq hs hz']
    unfold OAI.NumberTheory.EllipticRank.localFactor
    simp_rw [hp]
    exact A.euler hz'
  exact (hL.2 z hz').unique h2

/-- **The form identity.** The Coda form of E and the modularity newform of E are the same function on ℍ. -/
theorem form_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {N : ℕ} [NeZero N] (F : CuspForm (Gamma0 N) 2) (hs : Score F A.tune) (f : Newform)
    (hfa : ∀ n, f.a n = E.LFunction n) (z : ℍ) : F z = f z := by
  have h2 := f.hasSum z
  have hc : (fun m : ℕ => f.a m * Function.Periodic.qParam 1 z ^ m) =
      fun n => A.tune n * Function.Periodic.qParam 1 z ^ n := by
    funext m
    rw [hfa m, OAI.NumberTheory.BSD.atlas_coeff_formalizer E A hp m]
    rfl
  rw [hc] at h2
  exact (hs z).unique h2

theorem ray_integrable {N : ℕ} [NeZero N] (F : CuspForm (Gamma0 N) 2) {w : ℂ} (hw : w ≠ 0)
    (hfe : fricke N F = -w • (F : ℍ → ℂ)) :
    IntegrableOn (fun x : ℝ => F (Cadence.ray (√N) x)) (Set.Ioi 0) := by
  have hn := NeZero.pos N
  have hd : 0 < √(N:ℝ) := by positivity
  have hi := (F.holo'.continuous.comp_continuousOn (Cadence.ray_cont hd)).locallyIntegrableOn
    (μ := volume) measurableSet_Ioi
  let P : WeakFEPair ℂ := {
    f := fun x => F (Cadence.ray (√N) x)
    g := fun x => F (Cadence.ray (√N) x)
    k := 2
    ε := w
    f₀ := 0
    g₀ := 0
    hf_int := hi
    hg_int := hi
    hk := by norm_num
    hε := hw
    h_feq := Cadence.ray_invert hfe
    hf_top := Cadence.rapid hd F
    hg_top := Cadence.rapid hd F }
  have hbot : (fun x : ℝ => F (Cadence.ray (√N) x)) =O[𝓝[>] 0] (· ^ (-(0:ℝ))) := by
    refine (P.hf_zero (-(0:ℝ))).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    first | simp [P] | (change _ - _ • (0:ℂ) = _; rw [smul_zero, sub_zero])
  have htop : (fun x : ℝ => F (Cadence.ray (√N) x)) =O[atTop] (· ^ (-(2:ℝ))) :=
    (Cadence.rapid hd F (-(2:ℝ))).congr' (Eventually.of_forall fun x => sub_zero _) EventuallyEq.rfl
  have hm : MellinConvergent (fun x : ℝ => F (Cadence.ray (√N) x)) 1 :=
    mellinConvergent_of_isBigO_rpow hi htop (by norm_num) hbot (by norm_num)
  unfold MellinConvergent at hm
  refine hm.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

/-- **The period link, for every E/ℚ.** For the modularity newform f of E and every L-function L of E,
L(E,1) = {0, i∞}_f = symbol S f. -/
theorem period_link (E : WeierstrassCurve ℚ) [E.IsElliptic] (f : Newform) (hfa : ∀ n, f.a n = E.LFunction n)
    (L : ℂ → ℂ) (hL : OAI.NumberTheory.EllipticRank.IsLFunction E L) :
    L 1 = symbol ModularGroup.S f := by
  obtain ⟨A, ⟨N, hn⟩, hp⟩ := OAI.NumberTheory.RankCircuits.LT.modularity E inferInstance
  haveI : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨F, hs, he⟩ := hn.cusp
  obtain ⟨w, hw, hfe⟩ : ∃ w : ℂ, w ≠ 0 ∧ fricke N F = -w • (F : ℍ → ℂ) := by
    rcases he with he | he
    · exact ⟨-1, by norm_num, by simpa using he⟩
    · exact ⟨1, one_ne_zero, by simpa using he⟩
  have hLp := L_eq_plain E A hp F hs hw hfe L hL
  have hd : 0 < √(N:ℝ) := by have := NeZero.pos N; positivity
  set g : ℝ → ℂ := fun t => (f : UpperHalfPlane → ℂ) (UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I)) with hg
  have hray : ∀ x : ℝ, F (Cadence.ray (√N) x) = g ((√(N:ℝ))⁻¹ * x) := by
    intro x
    rw [form_eq E A hp F hs f hfa]
    simp only [hg, Cadence.ray]
    congr 2
    push_cast
    ring
  have hgi : IntegrableOn g (Set.Ioi 0) := by
    have h2 : IntegrableOn (fun x => g ((√(N:ℝ))⁻¹ * x)) (Set.Ioi 0) :=
      (ray_integrable F hw hfe).congr_fun (fun x _ => hray x) measurableSet_Ioi
    have h3 := (integrableOn_Ioi_comp_mul_left_iff g 0 (inv_pos.mpr hd)).mp h2
    simpa using h3
  have hL1 : L 1 = 2 * Real.pi * ∫ t in Set.Ioi (0:ℝ), g t := by
    rw [hLp, FullBSDQ.Formalizer.LValue.plain_one N F]
    have hsub : ∫ x in Set.Ioi (0:ℝ), F (Cadence.ray (√N) x) = (√(N:ℝ)) • ∫ t in Set.Ioi (0:ℝ), g t := by
      simp_rw [hray]
      rw [integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hd), mul_zero, inv_inv]
    rw [hsub, Complex.real_smul]
    have hne : ((√(N:ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
  have hseq : Tendsto (fun n : ℕ => ((1:ℝ) / ((n:ℝ) + 1))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
    show (0:ℝ) < 1 / ((n:ℝ) + 1)
    positivity
  have hA := (FullBSDQ.Formalizer.Eichler.eichler_at_zero_symbol f).comp hseq
  have hmono : Monotone (fun n : ℕ => Set.Ioi ((1:ℝ) / ((n:ℝ) + 1))) := by
    intro m n hmn x hx
    simp only [Set.mem_Ioi] at hx ⊢
    refine lt_of_le_of_lt ?_ hx
    have : (m:ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  have hU : (⋃ n : ℕ, Set.Ioi ((1:ℝ) / ((n:ℝ) + 1))) = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩
      exact lt_trans (by positivity) hn
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn⟩
  have hB := tendsto_setIntegral_of_monotone (μ := volume) (f := g) (fun n => measurableSet_Ioi) hmono
    (by rw [hU]; exact hgi)
  rw [hU] at hB
  have hC : Tendsto (fun n : ℕ => f.eichler ((((1:ℝ) / ((n:ℝ) + 1) : ℝ) : ℂ) * Complex.I)) atTop
      (𝓝 (2 * Real.pi * ∫ t in Set.Ioi (0:ℝ), g t)) := by
    refine (hB.const_mul (2 * Real.pi : ℂ)).congr (fun n => ?_)
    exact (FullBSDQ.Formalizer.Link.eichler_ray f _ (by positivity)).symm
  rw [hL1]
  exact tendsto_nhds_unique hC hA

/-- The same, on the newform OpenAI's modularity theorem attaches to E. -/
theorem period_link_of_curve (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ f : Newform, f.eps = 1 ∧ (∀ n, f.a n = E.LFunction n) ∧
      ∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L → L 1 = symbol ModularGroup.S f := by
  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled E
  exact ⟨f, hf1, hfa, fun L hL => period_link E f hfa L hL⟩

end FullBSDQ.Formalizer.PeriodLink

/-! OM62: completion valuation of a rational (kernel-checked in a clean context first, logs/ProbeAM.log) -/
theorem _root_.FullBSDQ.ffValCompletion (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (q : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) q) = v.valuation ℚ q :=
  by
    have e := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v q
    convert e using 2
    have h3 := congrFun (IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion (NumberField.RingOfIntegers ℚ) ℚ (S := ℚ) v) q
    simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply] at h3
    rw [← h3]
    exact (eq_ratCast _ q).trans (eq_ratCast _ q).symm

-- RESTART /solve 12-21 (FEAR MODE OFF) from T46a: frozen statement unchanged; hardest target first (rank-2 / rank>=3 leading identity, Q2a)
-- RS3a whole proof: analytic frontier = Q2a split by rank (rank 0: L(E,1) = Sha·∏c/tors²·Ω)
-- OM51m: OAI's primitive has derivative 2 pi i f and vanishes at i infinity (IsPrimitive), so symbol_S f = 2 pi int_0^inf f(iy) dy is already real: Omega_f := Re(symbol_S f), r1 = 1 (the 2 pi Im form of OM38c was the wrong normalization)
-- OM51l: slashed primitive at i from OAI's primitive_move (F(S.z) = F_S(z) + eConst S f) and S.i = i
-- OM51i (/kbk process r1 step 17): OAI's GL2(Q) slash action brought into scope for the period rewrite
open OAI.NumberTheory.Transcendence.MixedTate.Modular in
-- (/kbk rapid r1 step 13: Euler product premise + Gamma0 slash + cusp transfer joined)
-- (/jspace step 9: eight routes, one wide volley, every one the whole proof)
-- OM46c: OM46a's Euler product + OM46b's Gamma0 invariance + OM45b's cusp transfer in one proof
-- OM51h: the slashed primitive's weight written as (2 : Z) so the SlashAction over G resolves
-- OM51g: the primitive of f|S is F(S z) up to its normalization, so at z = i the difference of primitives is the value of F at the cusp 0 - the integral of f from 0 to i infinity
-- OM51f: S . i rewritten by modular_S_smul first (mk (-i)^-1), then -1/i = i coordinatewise
-- OM51e: S fixes i (S . i = -1/i = i), so the symbol is ePrimitive f(i) - ePrimitive(f|S)(i)
-- OM51d: the symbol's upper endpoint: qsl(S) . I = S . I = -1/I = I, so eConst_S f = ePrimitive f(I) - ePrimitive(f|S)(I)
-- OM51c: Gamma(N) <= Gamma1(N) entrywise: a = d = 1 and c = 0 mod N
-- OM51b: Global's invariance field: level nonzero by instance, Gamma(N)-invariance from the form's Gamma1(N)-invariance (Gamma(N) <= Gamma1(N))
-- OM51a: the newform is Global of weight 2: holomorphic (holo'), vanishing at every SL2(Z) cusp (its own cusp condition through isCusp_iff_isCusp_SL2Z), invariant under Gamma(N) inside Gamma1(N)
-- OM50c: the newform is Global of weight 2, so ePrimitive f is a genuine primitive of f dz - the symbol is the integral of f from 0 to i infinity
-- OM48i: joined - cusps via SL2(Z) (OM48a), symbol as eConst primitive (OM48e), Manin period form (OM48f), q-expansion score (OM48g)
-- OM47c: the Atkin-Lehner eigenvalue w is +1 or -1, so w != 0 by cases
-- OM46f: Gamma0 slash identity: on Gamma1 it is the form's own invariance; off Gamma1 it is the nebentypus value chi(d) = 1
-- OM46e: the typed Gamma0 hole opened with refine (exact cannot create a goal)
-- OM46d: Gamma0 membership destructured through Subgroup.mem_map explicitly
-- OM46a: the Euler product lemma's last premise f 0 = 0 is LSeries.term _ z 0 = 0, true by the definition of term
-- OM45c: LSeries unfolded to the plain sum of terms, which is exactly the right side of EulerProduct.eulerProduct_hasProd
-- OM43c: the Euler product's function pinned to the complex-valued term sequence f n = term a z n, so the field is C
-- OM42a: the Euler product's coefficient sequence named once (Atlas.tune of the newform's atlas), shared by plain_eq and the geometric local factors
-- OM41f: Euler product via Mathlib EulerProduct.eulerProduct_hasProd: each local factor is the geometric series of the prime-power terms
-- OM41e: Euler product of L at Re z > 3/2 is the Dirichlet series of the newform's coefficients (HasProd.unique)
-- OM41d: the newform's level is nonzero (NeZero instance carried by the modularity output, or its level field)
-- OM41c: the Euler-product = Dirichlet-series hole stated as an equation (Eq.trans), not applied as a function
-- OM41a: OM41b + L = plain F0 by the identity theorem (L entire, plain F0 entire, equal on Re s > 3/2)
-- ALC1c (/thinkbigger alchemy round 2, 12-22): ALC1b minus the trace-match scaffold nobody consumes; rank-0 rationality = modularity + Q2a_hp_symbol_then_manin
-- (was ALC1b: the whole modularity block is ONE call - OpenAI's unconditional ModularityTheorem.assembled E
theorem _root_.FullBSDQ.ffProdFormula (q : ℚ) (hq : q ≠ 0) :
    |((q.num : ℤ) : ℚ)| = ((q.den : ℕ) : ℚ) * ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      ((Ideal.absNorm v.asIdeal : ℕ) : ℚ) ^ padicValRat (Ideal.absNorm v.asIdeal) q := by
  have hgen : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      Ideal.absNorm v.asIdeal = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
    intro v
    have hs := Rat.HeightOneSpectrum.span_natGenerator v
    have hv : v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      have h2 := congrArg (Ideal.comap (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ))) hs
      rw [Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)).bijective] at h2
      rw [← h2, ← Ideal.map_symm, Ideal.map_span, Set.image_singleton, map_natCast, Int.cast_natCast]
    rw [hv, Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (NumberField.RingOfIntegers ℚ)), Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]
    rfl
  simp_rw [hgen]
  rw [finprod_comp_equiv (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ))
    (f := fun p : Nat.Primes => (((p : ℕ) : ℚ) ^ padicValRat (p : ℕ) q))]
  have hpow : ∀ n : ℕ, n ≠ 0 → ∏ᶠ p : Nat.Primes, (((p : ℕ) : ℚ) ^ ((padicValNat (p : ℕ) n : ℕ) : ℤ)) = (n : ℚ) := by
    intro n hn
    have hiff : ∀ {p : ℕ}, ((p : ℚ) ^ ((padicValNat p n : ℕ) : ℤ)) ≠ 1 → (p.Prime ↔ p ∈ n.primeFactors) := by
      intro p hp
      rw [Nat.mem_primeFactors]
      refine ⟨fun h => ⟨h, ?_, hn⟩, fun h => h.1⟩
      by_contra hd
      exact hp (by simp [padicValNat.eq_zero_of_not_dvd hd])
    rw [show (∏ᶠ p : Nat.Primes, (((p : ℕ) : ℚ) ^ ((padicValNat (p : ℕ) n : ℕ) : ℤ))) =
        ∏ᶠ (p : ℕ) (_ : p.Prime), ((p : ℚ) ^ ((padicValNat p n : ℕ) : ℤ)) from
        finprod_subtype_eq_finprod_cond (f := fun p : ℕ => ((p : ℚ) ^ ((padicValNat p n : ℕ) : ℤ))) Nat.Prime,
      finprod_cond_eq_prod_of_cond_iff (fun p : ℕ => ((p : ℚ) ^ ((padicValNat p n : ℕ) : ℤ))) hiff]
    simp_rw [zpow_natCast]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
  have hsplit : ∀ p : Nat.Primes, (((p : ℕ) : ℚ) ^ padicValRat (p : ℕ) q) =
      (((p : ℕ) : ℚ) ^ ((padicValNat (p : ℕ) q.num.natAbs : ℕ) : ℤ)) / (((p : ℕ) : ℚ) ^ ((padicValNat (p : ℕ) q.den : ℕ) : ℤ)) := by
    intro p
    rw [← zpow_sub₀ (Nat.cast_ne_zero.mpr p.2.ne_zero)]
    rfl
  simp_rw [hsplit]
  have hfin : ∀ n : ℕ, n ≠ 0 → (Function.mulSupport (fun p : Nat.Primes => (((p : ℕ) : ℚ) ^ ((padicValNat (p : ℕ) n : ℕ) : ℤ)))).Finite := by
    intro n hn
    refine (Set.Finite.preimage Subtype.val_injective.injOn n.primeFactors.finite_toSet).subset (fun p hp => ?_)
    show (p : ℕ) ∈ (n.primeFactors : Set ℕ)
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, hn⟩
    by_contra hd
    exact hp (by simp [padicValNat.eq_zero_of_not_dvd hd])
  have hnum : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  rw [finprod_div_distrib (hfin _ hnum) (hfin _ q.den_nz), hpow _ hnum, hpow _ q.den_nz, Nat.cast_natAbs, Int.cast_abs]
  field_simp

theorem _root_.FullBSDQ.ffAbsNormPrime (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  have hs := Rat.HeightOneSpectrum.span_natGenerator v
  have hv : v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    have h2 := congrArg (Ideal.comap (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ))) hs
    rw [Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)).bijective] at h2
    rw [← h2, ← Ideal.map_symm, Ideal.map_span, Set.image_singleton, map_natCast, Int.cast_natCast]
  have hgen : Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
    rw [hv, Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (NumberField.RingOfIntegers ℚ)), Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]
  rw [hgen]
  exact Rat.HeightOneSpectrum.prime_natGenerator v

theorem _root_.FullBSDQ.ffAbsNormEq (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    Ideal.absNorm v.asIdeal = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have hs := Rat.HeightOneSpectrum.span_natGenerator v
  have hv : v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    have h2 := congrArg (Ideal.comap (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ))) hs
    rw [Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)).bijective] at h2
    rw [← h2, ← Ideal.map_symm, Ideal.map_span, Set.image_singleton, map_natCast, Int.cast_natCast]
  have hgen : Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
    rw [hv, Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (NumberField.RingOfIntegers ℚ)), Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]
  rw [hgen]
  rfl


namespace FullBSDQ.S5Period
open OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup

/-- S5_121: a newform with trivial character is invariant under Gamma0(N) (the vault's MD.inv_gamma0, carried). -/
theorem inv_gamma0' (f : Newform) (hf1 : f.eps = 1) : InvAt (2 : ℤ) (Gamma0 f.level) f := by
  intro γ hγ
  have hd := f.diamond γ hγ
  have h10 : ((γ 1 0 : ℤ) : ZMod f.level) = 0 := Gamma0_mem.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have hunit : IsUnit ((γ 1 1 : ℤ) : ZMod f.level) := by
    have := congrArg (fun t : ℤ => (t : ZMod f.level)) hdet
    push_cast at this
    rw [h10, mul_zero, sub_zero] at this
    first
    | exact isUnit_iff_exists_inv.mpr ⟨((γ 0 0 : ℤ) : ZMod f.level), by rw [mul_comm]; exact this⟩
    | exact IsUnit.of_mul_eq_one ((γ 0 0 : ℤ) : ZMod f.level) (by rw [mul_comm]; exact this)
  rw [hd, hf1]
  have : (1 : DirichletCharacter ℂ f.level) ((γ 1 1 : ℤ) : ZMod f.level) = 1 := MulChar.one_apply hunit
  rw [this, one_smul]

/-- S5_117 (period-lattice step, Galois half): OAI's Galois Betti planes (PeriodsGal) carried from Gamma1 to every
matrix by Manin's trick (Transport.extend_all). For the curve's own newform (rational coefficients, so f.gal s = f and
f.bar = f) every automorphism of C moves the whole symbol family into the plane spanned by it and its conjugate. -/
theorem symbols_gal_plane (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (E : WeierstrassCurve ℚ)
    (hfa : ∀ n, f.a n = E.LFunction n) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ a b : ℂ, ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      σ (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f) =
        a * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f +
          b * (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f) := by
  haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.assembled
  haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.EichlerTheory :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.EichlerTheory.assembled
  haveI : NeZero f.level := ⟨by
    have := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.level_ge_two f; omega⟩
  have hgal : f.gal σ = f := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.a_injective
    (funext fun n => by
      rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.gal_a, hfa n, map_intCast])
  have hbar : f.bar = f := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.a_injective
    (funext fun n => by
      rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a, hfa n]; simp)
  obtain ⟨a, b, h⟩ := OAI.NumberTheory.Transcendence.MixedTate.Modular.PeriodsGal.assembled σ f
  rw [hgal, hbar] at h
  refine ⟨a, b, fun γ => ?_⟩
  have hext := OAI.NumberTheory.Transcendence.MixedTate.Modular.Transport.extend_all (N := f.level) (σ := σ)
    f dvd_rfl a b (fun δ hδ => by
      rw [hgal, hbar, ← OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hδ]
      exact h δ hδ) γ
  rw [hgal, hbar] at hext
  exact hext



/-- S5_118 (period-lattice step, conjugation): for the curve's newform (f.bar = f, Gamma0-invariant since eps = 1),
complex conjugation of a Gamma0 symbol is the symbol of gamma* = [[a,-b],[-c,d]] (OAI's conj_eichler plus the
Moebius identity -conj(gamma i) = gamma* i). -/
theorem conj_symbol_gamma0 (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (E : WeierstrassCurve ℚ)
    (hfa : ∀ n, f.a n = E.LFunction n) (hf1 : f.eps = 1)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma0 f.level) :
    ∃ γ' ∈ CongruenceSubgroup.Gamma0 f.level, (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f) = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ' f := by
  haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory :=
    OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.assembled
  have hbar : f.bar = f := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.a_injective
    (funext fun n => by
      rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a, hfa n]; simp)
  have hinv := inv_gamma0' f hf1
  have hP : ∀ δ ∈ CongruenceSubgroup.Gamma0 f.level,
      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f δ = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f := fun δ hδ => by
    rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period,
      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler_eq,
      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler_eq,
      (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.global f).period hinv hδ, add_sub_cancel_left]
  let γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    rw [Matrix.det_fin_two_of]
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    linear_combination h⟩
  have hγ' : γ' ∈ CongruenceSubgroup.Gamma0 f.level := by
    have h10 := hγ
    rw [CongruenceSubgroup.Gamma0_mem] at h10
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [γ', h10]
  refine ⟨γ', hγ', ?_⟩
  have hmob : -(starRingEnd ℂ) (((γ • UpperHalfPlane.I : UpperHalfPlane)) : ℂ) =
      ((γ' • UpperHalfPlane.I : UpperHalfPlane) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply, map_div₀,
      ← neg_div]
    congr 1 <;> simp [γ', Complex.conj_I, Complex.conj_ofReal] <;> ring
  have hI : -(starRingEnd ℂ) ((UpperHalfPlane.I : UpperHalfPlane) : ℂ) = ((UpperHalfPlane.I : UpperHalfPlane) : ℂ) := by
    simp [UpperHalfPlane.coe_I, Complex.conj_I]
  rw [← hP γ hγ, ← hP γ' hγ', OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period,
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period, map_sub,
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.conj_eichler,
    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.conj_eichler, hbar, hmob, hI]


/-- S5_118: every ring automorphism of C scales the real parts of all Gamma0 symbols by one common factor. -/
theorem re_gal_scale (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (E : WeierstrassCurve ℚ)
    (hfa : ∀ n, f.a n = E.LFunction n) (hf1 : f.eps = 1) (g : ℂ ≃+* ℂ) :
    ∃ l : ℂ, ∀ x ∈ CongruenceSubgroup.Gamma0 f.level, g ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f).re : ℂ) = l * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f).re : ℂ) := by
  have hg : ∀ x : ℚ, g (algebraMap ℚ ℂ x) = algebraMap ℚ ℂ x := fun x => by
    rw [eq_ratCast (algebraMap ℚ ℂ) x, map_ratCast]
  obtain ⟨a, b, h⟩ := symbols_gal_plane f E hfa (AlgEquiv.ofRingEquiv (f := g) hg)
  have h' : ∀ γ, g (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f) = a * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f + b * (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f) := fun γ => by
    have := h γ; rwa [AlgEquiv.ofRingEquiv_apply] at this
  refine ⟨a + b, fun x hx => ?_⟩
  obtain ⟨x', -, hc⟩ := conj_symbol_gamma0 f E hfa hf1 x hx
  have hcc : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x' f) = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f := by rw [← hc, Complex.conj_conj]
  rw [Complex.re_eq_add_conj, hc, map_div₀, map_add, h' x, h' x', hcc, ← hc, map_ofNat]
  ring

/-- S5_118: the same for the imaginary parts, read through z - conj z (the factor 2i cancels in every ratio). -/
theorem im_gal_scale (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (E : WeierstrassCurve ℚ)
    (hfa : ∀ n, f.a n = E.LFunction n) (hf1 : f.eps = 1) (g : ℂ ≃+* ℂ) :
    ∃ l : ℂ, ∀ x ∈ CongruenceSubgroup.Gamma0 f.level,
      g (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f - (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f)) = l * (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f - (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f)) := by
  have hg : ∀ x : ℚ, g (algebraMap ℚ ℂ x) = algebraMap ℚ ℂ x := fun x => by
    rw [eq_ratCast (algebraMap ℚ ℂ) x, map_ratCast]
  obtain ⟨a, b, h⟩ := symbols_gal_plane f E hfa (AlgEquiv.ofRingEquiv (f := g) hg)
  have h' : ∀ γ, g (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f) = a * OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f + b * (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f) := fun γ => by
    have := h γ; rwa [AlgEquiv.ofRingEquiv_apply] at this
  refine ⟨a - b, fun x hx => ?_⟩
  obtain ⟨x', -, hc⟩ := conj_symbol_gamma0 f E hfa hf1 x hx
  have hcc : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x' f) = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f := by rw [← hc, Complex.conj_conj]
  rw [hc, map_sub, h' x, h' x', hcc, ← hc]
  ring

/-- S5_118: real parts of Gamma0 symbols are rational multiples of any nonzero one (Galois descent through OAI's
exists_rat_of_fixed: the ratio is fixed by every automorphism of C). -/
theorem re_ratio_rat (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (E : WeierstrassCurve ℚ)
    (hfa : ∀ n, f.a n = E.LFunction n) (hf1 : f.eps = 1) (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 f.level) (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h0 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).re ≠ 0) : ∃ q : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f).re = q * (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).re := by
  have hδ0 : ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).re : ℂ) ≠ 0 := by exact_mod_cast h0
  obtain ⟨q, hq⟩ := OAI.NumberTheory.ShaFiniteness.exists_rat_of_fixed
    (z := ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f).re : ℂ) / ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).re : ℂ)) (fun g => by
      obtain ⟨l, hl⟩ := re_gal_scale f E hfa hf1 g
      have hl0 : l ≠ 0 := by
        intro hl0
        have h1 := hl δ hδ
        rw [hl0, zero_mul, map_eq_zero_iff g g.injective] at h1
        exact hδ0 h1
      rw [map_div₀, hl γ hγ, hl δ hδ, mul_div_mul_left _ _ hl0])
  have e : ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f).re : ℂ) = (q : ℂ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).re : ℂ) := by rw [hq, div_mul_cancel₀ _ hδ0]
  exact ⟨q, by exact_mod_cast e⟩

/-- S5_118: imaginary parts of Gamma0 symbols are rational multiples of any nonzero one. -/
theorem im_ratio_rat (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (E : WeierstrassCurve ℚ)
    (hfa : ∀ n, f.a n = E.LFunction n) (hf1 : f.eps = 1) (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 f.level) (hδ : δ ∈ CongruenceSubgroup.Gamma0 f.level)
    (h0 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).im ≠ 0) : ∃ q : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f).im = q * (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).im := by
  have hD : ∀ x : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f - (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f) = ((2 * (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol x f).im : ℝ) : ℂ) * Complex.I :=
    fun x => Complex.sub_conj _
  have hδ0 : OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f - (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f) ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero h0) Complex.I_ne_zero
  obtain ⟨q, hq⟩ := OAI.NumberTheory.ShaFiniteness.exists_rat_of_fixed
    (z := (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f - (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f)) / (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f - (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f))) (fun g => by
      obtain ⟨l, hl⟩ := im_gal_scale f E hfa hf1 g
      have hl0 : l ≠ 0 := by
        intro hl0
        have h1 := hl δ hδ
        rw [hl0, zero_mul, map_eq_zero_iff g g.injective] at h1
        exact hδ0 h1
      rw [map_div₀, hl γ hγ, hl δ hδ, mul_div_mul_left _ _ hl0])
  have e : OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f - (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f) = (q : ℂ) * (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f - (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f)) := by
    rw [hq, div_mul_cancel₀ _ hδ0]
  rw [hD, hD] at e
  have e2 : ((2 * (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f).im : ℝ) : ℂ) = (q : ℂ) * ((2 * (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).im : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [e]; ring
  have e3 : (2 * (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f).im : ℝ) = (q : ℝ) * (2 * (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).im) := by exact_mod_cast e2
  exact ⟨q, by linear_combination e3 / 2⟩




#print axioms FullBSDQ.S5Period.re_ratio_rat

/-- OM179a (MSL CS13): the anchor loop from the period witness alone: Omega != 0 and Omega = q * r delta force
r delta != 0 and q != 0, so no separate nonvanishing input is needed. -/
theorem anchor_of_witness {G : Type*} (S : Set G) (r : G → ℝ) (Ω : ℝ) (hΩ : Ω ≠ 0)
    (hw : ∃ δ ∈ S, ∃ q : ℚ, Ω = (q : ℝ) * r δ) :
    ∃ g ∈ S, r g ≠ 0 ∧ ∃ q : ℚ, r g = (q : ℝ) * Ω := by
  obtain ⟨δ, hδ, q, hq⟩ := hw
  have hq0 : (q : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at hq; exact hΩ hq
  have hr0 : r δ ≠ 0 := by rintro h; rw [h, mul_zero] at hq; exact hΩ hq
  refine ⟨δ, hδ, hr0, q⁻¹, ?_⟩
  rw [hq]; push_cast; field_simp

/-- OM177a (MSL CS10): the anchor loop from the one-loop period comparison (the vault's curve_period_rational_loop
shape, COND54a R0) plus one nonzero real loop symbol. -/
theorem anchor_of_comparison {G : Type*} (S : Set G) (r : G → ℝ) (Ω : ℝ) (hΩ : Ω ≠ 0)
    (hcmp : (∀ g ∈ S, r g = 0) ∨ ∃ δ ∈ S, ∃ q : ℚ, Ω = (q : ℝ) * r δ) (hnz : ∃ δ ∈ S, r δ ≠ 0) :
    ∃ g ∈ S, r g ≠ 0 ∧ ∃ q : ℚ, r g = (q : ℝ) * Ω := by
  rcases hcmp with hz | ⟨δ, hδ, q, hq⟩
  · obtain ⟨δ, hδ, h0⟩ := hnz
    exact absurd (hz δ hδ) h0
  · have hq0 : (q : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at hq; exact hΩ hq
    have hr0 : r δ ≠ 0 := by rintro h; rw [h, mul_zero] at hq; exact hΩ hq
    refine ⟨δ, hδ, hr0, q⁻¹, ?_⟩
    rw [hq]; push_cast; field_simp

/-- OM175b (MSL CS5, helper placed before the OM174a docstring): the anchor loop from the period lattice plus one nonzero real loop symbol. -/
theorem anchor_of_period_lattice {G : Type*} (S : Set G) (r : G → ℝ) (Ω : ℝ)
    (hlat : ∃ c : ℚ, ∀ g ∈ S, ∃ k : ℤ, r g = (c : ℝ) * (k : ℝ) * Ω) (hnz : ∃ δ ∈ S, r δ ≠ 0) :
    ∃ g ∈ S, r g ≠ 0 ∧ ∃ q : ℚ, r g = (q : ℝ) * Ω := by
  obtain ⟨c, hlat⟩ := hlat
  obtain ⟨δ, hδ, h0⟩ := hnz
  obtain ⟨k, hk⟩ := hlat δ hδ
  exact ⟨δ, hδ, h0, c * k, by rw [hk]; push_cast; ring⟩

/-- OM174a: loop rationality from ONE anchor loop, by `re_ratio_rat` (any two real loop symbols have a rational ratio). -/
theorem loop_rat_of_anchor (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (E : WeierstrassCurve ℚ)
    (hfa : ∀ n, f.a n = E.LFunction n) (hf1 : f.eps = 1) (X : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hX : X ∈ CongruenceSubgroup.Gamma0 f.level) (Ω : ℝ)
    (hanchor : ∃ δ ∈ CongruenceSubgroup.Gamma0 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).re ≠ 0 ∧
      ∃ c : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol δ f).re = c * Ω) :
    ∃ qa : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol X f).re = qa * Ω := by
  obtain ⟨δ, hδ, h0, c, hc⟩ := hanchor
  obtain ⟨q, hq⟩ := re_ratio_rat f E hfa hf1 X δ hX hδ h0
  exact ⟨q * c, by rw [hq, hc]; push_cast; ring⟩

end FullBSDQ.S5Period


theorem carve_1 (E : Affine ℚ) [inst : WeierstrassCurve.IsElliptic E]
  (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
  (hv :
    v ∈
      Function.mulSupport fun (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) =>
        IsDedekindDomain.HeightOneSpectrum.asIdeal v ^ minimalDiscriminantExponent E v) :
  v ∈
    {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) |
      IsDedekindDomain.HeightOneSpectrum.asIdeal v ∣
        Ideal.span
          {(↑(Rat.num (Δ E) *
                  (↑(Rat.den (a₁ E) * Rat.den (a₂ E) * Rat.den (a₃ E) * Rat.den (a₄ E) * Rat.den (a₆ E)) : ℤ)) :
              NumberField.RingOfIntegers ℚ)}} := by
  have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v ≠ 0 := (fun h0 => hv (by simp [h0])); by_contra hnot; apply he; unfold WeierstrassCurve.minimalDiscriminantExponent; rw [Int.toNat_eq_zero, neg_nonpos]; unfold WeierstrassCurve.minimal; have hM := (WeierstrassCurve.exists_isMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))).choose_spec; set C0 := (WeierstrassCurve.exists_isMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))).choose with hC0; haveI hWint : WeierstrassCurve.IsIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)) := (WeierstrassCurve.IsIntegral.mk ⟨(⟨⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₁), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₂), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₃), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₄), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₆), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩⟩ : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v)), (by ext <;> rfl)⟩); haveI hMint : WeierstrassCurve.IsIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))) := (by simpa using hM.val_Δ_maximal.1); have hle : WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)) ≤ WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))) := (by by_contra hlt; push_neg at hlt; have h2 := hM.val_Δ_maximal.2 (j := C0⁻¹) (by simp only [inv_smul_smul]; exact hWint) (by simp only [inv_smul_smul, one_smul]; exact hlt.le); simp only [inv_smul_smul, one_smul] at h2; exact absurd h2 (not_le.mpr hlt)); have hunit : (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v))) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)).Δ = 1 := (by simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; refine (fun hdu => ?_) (show ∃ u : ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v))ˣ, algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (u : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v)) = algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) from by obtain ⟨Wi, hWi⟩ := hWint.integral; have hx : algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) Wi.Δ = algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) := (by have h1 := congrArg WeierstrassCurve.Δ hWi; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h1; exact h1.symm); have hle : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≤ 1 := (by rw [← FullBSDQ.ffValCompletion, ← hx]; exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (NumberField.RingOfIntegers ℚ) ℚ v).mp Wi.Δ.2); have hnum : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : ℚ) = 1 := (by rw [show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ)) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ)) (by push_cast; ring)) hmem))); have hdenle : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℚ) ≤ 1 := (by exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ)); have hdenpos : (0 : WithZero (Multiplicative ℤ)) < IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℚ) := (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))); have hval : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) = 1 := (by rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), map_div₀, hnum] at hle ⊢; have hge : 1 ≤ IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℚ) := (div_le_one₀ hdenpos).mp hle; rw [le_antisymm hdenle hge, div_one]); have hV : Valued.v (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) Wi.Δ) = 1 := (by rw [hx, FullBSDQ.ffValCompletion, hval]); exact ⟨(IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hV : IsUnit Wi.Δ).unit, by rw [IsUnit.unit_spec]; exact hx⟩); obtain ⟨u, hu⟩ := hdu; rw [← hu, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit); have hMv := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))); have hWv := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)); have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ (WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))) : WithZero (Multiplicative ℤ)) := (by have hW1 : ((WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)) : WithZero (Multiplicative ℤ))) = 1 := (by convert hunit using 1); exact hW1.symm.trans_le (by exact_mod_cast hle)); have hx := h1; rw [hMv] at hx; rw [← WithZero.log_one]; first | exact (WithZero.log_le_log one_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hx))).mpr hx | exact WithZero.log_le_log hx | (convert (WithZero.log_le_log one_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hx))).mpr hx using 3 <;> first | rfl | (congr! <;> exact Subsingleton.elim _ _) | congr! | (simp only [hC0]; congr!) | exact congrArg WeierstrassCurve.Δ (congrArg (· • _) (Subsingleton.elim _ _)))

/-- S5_124: the discriminant scale factor of the real period is a positive rational (lifted from the proof's own inline block). -/
theorem S5_period_scale_rat (E : Affine ℚ) [E.IsElliptic] : ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) ^ (1 / 12 : ℝ) = (u : ℝ) := by refine (fun h12 => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) = (u : ℝ) ^ 12 from by rw [Algebra.norm_self, MonoidHom.id_apply]; unfold WeierstrassCurve.minimalDiscriminant; have hfin : Function.HasFiniteMulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.asIdeal ^ WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v) := (Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {(((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((E : WeierstrassCurve ℚ).a₁.den * (E : WeierstrassCurve ℚ).a₂.den * (E : WeierstrassCurve ℚ).a₃.den * (E : WeierstrassCurve ℚ).a₄.den * (E : WeierstrassCurve ℚ).a₆.den : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by positivity))) (fun v hv => (carve_1 E v hv))); rw [map_finprod Ideal.absNorm hfin]; have hc := map_finprod (Nat.castRingHom ℝ) (hfin.fun_comp (map_one Ideal.absNorm)); simp only [Nat.coe_castRingHom] at hc; rw [hc]; simp only [map_pow]; refine ⟨(∏ᶠ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm p.asIdeal : ℚ) ^ ((padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ)) / 12))), (finprod_induction (fun x : ℚ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => zpow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)), ?_⟩; push_cast; rw [div_eq_iff (ne_of_gt (finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)))]; rw [← Rat.cast_pow, finprod_pow (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2]))]; simp only [← zpow_natCast, ← zpow_mul]; refine (fun h12 => ?_) (((fun p => by unfold WeierstrassCurve.minimalDiscriminantExponent; rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ]; rw [map_mul, map_pow, WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), WithZero.log_pow]; rw [Int.toNat_of_nonneg (by rw [neg_nonneg, ← WithZero.log_pow, ← WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), ← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, WithZero.log_le_iff_le_exp ((map_ne_zero _).mpr (by rw [WeierstrassCurve.variableChange_Δ]; exact mul_ne_zero (by simp) (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))), WithZero.exp_zero]; have hgen : ∀ (W0 : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (C : WeierstrassCurve.VariableChange (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), WeierstrassCurve.IsMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (C • W0) → (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))) (C • W0).Δ ≤ 1 := (fun W0 C hmin => by have hi := hmin.val_Δ_maximal.1; simp only [one_smul] at hi; obtain ⟨⟨W', hW'⟩⟩ := hi; have h2 := congrArg WeierstrassCurve.Δ hW'; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h2; rw [h2]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) W'.Δ); apply hgen; exact (WeierstrassCurve.exists_isMinimal _ _).choose_spec)]; rw [sub_neg_eq_add, add_left_comm, nsmul_eq_mul, Nat.cast_ofNat]; refine (Int.dvd_add_right (dvd_mul_right 12 _)).mpr ?_; convert dvd_zero (12 : ℤ) using 1; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; haveI : Fact (Nat.Prime (Ideal.absNorm p.asIdeal)) := ⟨FullBSDQ.ffAbsNormPrime p⟩; rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), map_div₀, map_div₀, WithZero.log_div (by simp [Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero]) (by simp [(WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz])]; simp only [map_intCast, map_natCast]; rw [← map_intCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), ← map_natCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), WithZero.log_exp, WithZero.log_exp, padicValRat.of_int, padicValRat.of_nat]; have hmul : ∀ n : ℤ, n ≠ 0 → (multiplicity (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal (Ideal.span {((n : ℤ) : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)}) : ℤ) = padicValInt (Ideal.absNorm p.asIdeal) n := (fun n hn => by rw [padicValInt, Nat.cast_inj, FullBSDQ.ffAbsNormEq p]; obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) (Rat.HeightOneSpectrum.primesEquiv p).2.one_lt.ne'; haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv p).2⟩; have hv : padicValNat ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) n.natAbs = k := (by rw [hnm, padicValNat.mul (pow_ne_zero _ (Rat.HeightOneSpectrum.primesEquiv p).2.ne_zero) (by rintro rfl; exact hm (dvd_zero _)), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]); have hirr : Irreducible (((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (MulEquiv.irreducible_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv.toMulEquiv).mp (by simpa using PadicInt.irreducible_p); have hmu : IsUnit (((m : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (isUnit_map_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv _).mp (by rw [map_natCast]; exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (Rat.HeightOneSpectrum.primesEquiv p).2).mpr hm))); have hmax : (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal = Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} := hirr.maximalIdeal_eq; have ha := (Int.associated_natAbs n).map (Int.castRingHom (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)); simp only [eq_intCast, Int.cast_natCast] at ha; have hspan : Ideal.span {((n : ℤ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} = (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal ^ k := (by rw [Ideal.span_singleton_eq_span_singleton.mpr ha, hnm, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, Ideal.span_singleton_eq_top.mpr hmu, Ideal.mul_top, hmax]); rw [hspan, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).ne_bot (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).isPrime) k, hv]); rw [hmul _ (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) = (((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℤ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) from (Int.cast_natCast _).symm, hmul _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), padicValInt.of_nat]; ring)) : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), (12 : ℤ) ∣ (padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ))); simp only [Nat.cast_ofNat, Int.ediv_mul_cancel (h12 _)]; rw [show (∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℝ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))) = ((∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ)) : ℚ) : ℝ) from (by have hQfin : (Function.mulSupport fun i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))).Finite := Set.Finite.subset hfin (fun v hv => (by rw [Function.mem_mulSupport] at hv ⊢; intro h1; apply hv; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v = 0 := (by by_contra hne; have htop : (⊤ : Ideal (NumberField.RingOfIntegers ℚ)) ≤ v.asIdeal := (by rw [← Ideal.one_eq_top, ← h1]; exact Ideal.pow_le_self hne); exact v.isPrime.ne_top (top_le_iff.mp htop)); rw [he]; simp)); rw [← Rat.coe_castHom, map_finprod (Rat.castHom ℝ) hQfin]; simp only [Rat.coe_castHom, Rat.cast_zpow, Rat.cast_natCast]), ← Rat.cast_mul, ← Rat.cast_abs, Rat.cast_inj]; rw [← finprod_mul_distrib (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2])) (Set.Finite.subset hfin (fun p hp => fun h => hp (by have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; simp only [] at h; rw [h, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he])))]; have hnz : ∀ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℕ) : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (fun h => i.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)); simp_rw [← zpow_add₀ (hnz _), sub_add_cancel]; (conv_lhs => rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ))]); rw [abs_div, Nat.abs_cast]; field_simp; exact FullBSDQ.ffProdFormula _ (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero); obtain ⟨u, hu0, hu⟩ := h12; refine ⟨u, hu0, ?_⟩; rw [hu, show (1 / 12 : ℝ) = ((12 : ℕ) : ℝ)⁻¹ by norm_num]; exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

/-- S5_124: the curve's period over Q is a positive rational multiple of its real period integral. -/
theorem S5_period_eq (E : Affine ℚ) [E.IsElliptic] : ∃ u : ℚ, 0 < u ∧ E.period = (u : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := by
  obtain ⟨u, hu0, hu⟩ := S5_period_scale_rat E
  refine ⟨u, hu0, ?_⟩
  unfold WeierstrassCurve.period
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, dif_pos Rat.isReal_infinitePlace]
  rw [hu]; unfold WeierstrassCurve.realPeriod; ring

theorem carve_5 (E : Affine ℚ) [inst : WeierstrassCurve.IsElliptic E]
  (hrank :
    ∀ (L : ℂ → ℂ),
      OAI.NumberTheory.EllipticRank.IsLFunction E L →
        ∃ (a : ℕ),
          analyticOrderAt L (1 : ℂ) = (↑a : ℕ∞) ∧ OAI.NumberTheory.EllipticRank.pointRank E = (↑a : Cardinal.{0}))
  (L : ℂ → ℂ) (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L) (hL : HasMeromorphicContinuation E L)
  (hord : meromorphicOrderAt L (1 : ℂ) = (↑(Module.finrank ℤ (Affine.Point E)) : WithTop ℤ))
  (hSha : Finite ↥(Affine.tateShafarevich E)) (this : Finite ↥(AddCommGroup.torsion (Affine.Point E)))
  (htors : (0 : ℕ) < Nat.card ↥(AddCommGroup.torsion (Affine.Point E)))
  (hShaPos : (0 : ℕ) < Nat.card ↥(Affine.tateShafarevich E)) :
  let R : ℚ :=
    (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) * (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
      (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
  (0 : ℚ) < R →
    (∀ (s : ℂ), (1 : ℝ) < Complex.re s → L s ≠ (0 : ℂ)) →
      (∀ (σ : ℝ), (1 : ℝ) < σ → Complex.im (L (↑σ : ℂ)) = (0 : ℝ)) →
        (∃ (σ₀ : ℝ), (1 : ℝ) < σ₀ ∧ (0 : ℝ) < Complex.re (L (↑σ₀ : ℂ))) →
          ContinuousOn (fun (σ : ℝ) => Complex.re (L (↑σ : ℂ))) (Set.Ioi (1 : ℝ)) →
            (∀ (σ : ℝ), (1 : ℝ) < σ → (0 : ℝ) < Complex.re (L (↑σ : ℂ))) →
              (0 : ℝ) ≤ Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                meromorphicTrailingCoeffAt L (1 : ℂ) ≠ (0 : ℂ) →
                  Complex.im (meromorphicTrailingCoeffAt L (1 : ℂ)) = (0 : ℝ) →
                    (0 : ℝ) < period E →
                      (0 : ℝ) < Affine.Point.regulator E →
                        (0 : ℝ) < Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                          (0 : ℝ) <
                              Complex.re (iteratedDeriv (Module.finrank ℤ (Affine.Point E)) L (1 : ℂ)) /
                                (↑(Nat.factorial (Module.finrank ℤ (Affine.Point E))) : ℝ) →
                            let q : ℚ :=
                              (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                  (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
                            R = q →
                              q =
                                  (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                      (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                    (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ) →
                                Complex.re (iteratedDeriv (Module.finrank ℤ (Affine.Point E)) L (1 : ℂ)) /
                                      (↑(Nat.factorial (Module.finrank ℤ (Affine.Point E))) : ℝ) =
                                    (↑q : ℝ) * period E * Affine.Point.regulator E →
                                  Module.finrank ℤ (Affine.Point E) = (0 : ℕ) →
                                    Module.finrank ℤ (Affine.Point E ⧸ Submodule.torsion ℤ (Affine.Point E)) = (0 : ℕ) →
                                      Affine.Point.regulator E = (1 : ℝ) →
                                        ∀ (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform),
                                          OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eps f =
                                              (1 :
                                                DirichletCharacter ℂ
                                                  (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level f)) →
                                            (∀ (n : ℕ),
                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a f n =
                                                  (↑((LFunction E : ℕ → ℤ) n) : ℂ)) →
                                              ∀
                                                v ∈
                                                  Function.mulSupport
                                                    fun
                                                      (v :
                                                        IsDedekindDomain.HeightOneSpectrum
                                                          (NumberField.RingOfIntegers ℚ)) =>
                                                    IsDedekindDomain.HeightOneSpectrum.asIdeal v ^
                                                      minimalDiscriminantExponent E v,
                                                v ∈
                                                  {v :
                                                    IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) |
                                                    IsDedekindDomain.HeightOneSpectrum.asIdeal v ∣
                                                      Ideal.span
                                                        {(↑(Rat.num (Δ E) *
                                                                (↑(Rat.den (a₁ E) * Rat.den (a₂ E) * Rat.den (a₃ E) *
                                                                        Rat.den (a₄ E) *
                                                                      Rat.den (a₆ E)) :
                                                                  ℤ)) :
                                                            NumberField.RingOfIntegers ℚ)}} := by
  intro R hRpos hnz hreal hbig hcontR hposR hc_nonneg hc_ne hc_im hΩ hReg hcpos hvpos q hRdef hqdef hHoist1 hr0 hq0 hreg f hf1 hfa v hv
  have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v ≠ 0 := (fun h0 => hv (by simp [h0])); by_contra hnot; apply he; unfold WeierstrassCurve.minimalDiscriminantExponent; rw [Int.toNat_eq_zero, neg_nonpos]; unfold WeierstrassCurve.minimal; have hM := (WeierstrassCurve.exists_isMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))).choose_spec; set C0 := (WeierstrassCurve.exists_isMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))).choose with hC0; haveI hWint : WeierstrassCurve.IsIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)) := (WeierstrassCurve.IsIntegral.mk ⟨(⟨⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₁), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₂), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₃), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₄), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₆), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩⟩ : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v)), (by ext <;> rfl)⟩); haveI hMint : WeierstrassCurve.IsIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))) := (by simpa using hM.val_Δ_maximal.1); have hle : WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)) ≤ WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))) := (by by_contra hlt; push_neg at hlt; have h2 := hM.val_Δ_maximal.2 (j := C0⁻¹) (by simp only [inv_smul_smul]; exact hWint) (by simp only [inv_smul_smul, one_smul]; exact hlt.le); simp only [inv_smul_smul, one_smul] at h2; exact absurd h2 (not_le.mpr hlt)); have hunit : (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v))) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)).Δ = 1 := (by simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; refine (fun hdu => ?_) (show ∃ u : ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v))ˣ, algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (u : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v)) = algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) from by obtain ⟨Wi, hWi⟩ := hWint.integral; have hx : algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) Wi.Δ = algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) := (by have h1 := congrArg WeierstrassCurve.Δ hWi; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h1; exact h1.symm); have hle : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≤ 1 := (by rw [← FullBSDQ.ffValCompletion, ← hx]; exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (NumberField.RingOfIntegers ℚ) ℚ v).mp Wi.Δ.2); have hnum : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : ℚ) = 1 := (by rw [show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ)) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ)) (by push_cast; ring)) hmem))); have hdenle : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℚ) ≤ 1 := (by exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ)); have hdenpos : (0 : WithZero (Multiplicative ℤ)) < IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℚ) := (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))); have hval : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) = 1 := (by rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), map_div₀, hnum] at hle ⊢; have hge : 1 ≤ IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℚ) := (div_le_one₀ hdenpos).mp hle; rw [le_antisymm hdenle hge, div_one]); have hV : Valued.v (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) Wi.Δ) = 1 := (by rw [hx, FullBSDQ.ffValCompletion, hval]); exact ⟨(IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hV : IsUnit Wi.Δ).unit, by rw [IsUnit.unit_spec]; exact hx⟩); obtain ⟨u, hu⟩ := hdu; rw [← hu, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit); have hMv := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))); have hWv := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)); have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ (WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))) : WithZero (Multiplicative ℤ)) := (by have hW1 : ((WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)) : WithZero (Multiplicative ℤ))) = 1 := (by convert hunit using 1); exact hW1.symm.trans_le (by exact_mod_cast hle)); have hx := h1; rw [hMv] at hx; rw [← WithZero.log_one]; first | exact (WithZero.log_le_log one_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hx))).mpr hx | exact WithZero.log_le_log hx | (convert (WithZero.log_le_log one_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hx))).mpr hx using 3 <;> first | rfl | (congr! <;> exact Subsingleton.elim _ _) | congr! | (simp only [hC0]; congr!) | exact congrArg WeierstrassCurve.Δ (congrArg (· • _) (Subsingleton.elim _ _)))

theorem carve_2 (E : Affine ℚ) [inst : WeierstrassCurve.IsElliptic E]
  (hrank :
    ∀ (L : ℂ → ℂ),
      OAI.NumberTheory.EllipticRank.IsLFunction E L →
        ∃ (a : ℕ),
          analyticOrderAt L (1 : ℂ) = (↑a : ℕ∞) ∧ OAI.NumberTheory.EllipticRank.pointRank E = (↑a : Cardinal.{0}))
  (L : ℂ → ℂ) (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L) (hL : HasMeromorphicContinuation E L)
  (hord : meromorphicOrderAt L (1 : ℂ) = (↑(Module.finrank ℤ (Affine.Point E)) : WithTop ℤ))
  (hSha : Finite ↥(Affine.tateShafarevich E)) (this : Finite ↥(AddCommGroup.torsion (Affine.Point E)))
  (htors : (0 : ℕ) < Nat.card ↥(AddCommGroup.torsion (Affine.Point E)))
  (hShaPos : (0 : ℕ) < Nat.card ↥(Affine.tateShafarevich E)) :
  let R : ℚ :=
    (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) * (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
      (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
  (0 : ℚ) < R →
    (∀ (s : ℂ), (1 : ℝ) < Complex.re s → L s ≠ (0 : ℂ)) →
      (∀ (σ : ℝ), (1 : ℝ) < σ → Complex.im (L (↑σ : ℂ)) = (0 : ℝ)) →
        (∃ (σ₀ : ℝ), (1 : ℝ) < σ₀ ∧ (0 : ℝ) < Complex.re (L (↑σ₀ : ℂ))) →
          ContinuousOn (fun (σ : ℝ) => Complex.re (L (↑σ : ℂ))) (Set.Ioi (1 : ℝ)) →
            (∀ (σ : ℝ), (1 : ℝ) < σ → (0 : ℝ) < Complex.re (L (↑σ : ℂ))) →
              (0 : ℝ) ≤ Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                meromorphicTrailingCoeffAt L (1 : ℂ) ≠ (0 : ℂ) →
                  Complex.im (meromorphicTrailingCoeffAt L (1 : ℂ)) = (0 : ℝ) →
                    (0 : ℝ) < period E →
                      (0 : ℝ) < Affine.Point.regulator E →
                        (0 : ℝ) < Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                          (0 : ℝ) <
                              Complex.re (iteratedDeriv (Module.finrank ℤ (Affine.Point E)) L (1 : ℂ)) /
                                (↑(Nat.factorial (Module.finrank ℤ (Affine.Point E))) : ℝ) →
                            let q : ℚ :=
                              (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                  (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
                            R = q →
                              q =
                                  (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                      (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                    (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ) →
                                Module.finrank ℤ (Affine.Point E) = (0 : ℕ) →
                                  Module.finrank ℤ (Affine.Point E ⧸ Submodule.torsion ℤ (Affine.Point E)) = (0 : ℕ) →
                                    Affine.Point.regulator E = (1 : ℝ) →
                                      Module.finrank ℤ (Affine.Point E) = (0 : ℕ) →
                                        ∀ (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform),
                                          OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eps f =
                                              (1 :
                                                DirichletCharacter ℂ
                                                  (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level f)) →
                                            (∀ (n : ℕ),
                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a f n =
                                                  (↑((LFunction E : ℕ → ℤ) n) : ℂ)) →
                                              ∀
                                                v ∈
                                                  Function.mulSupport
                                                    fun
                                                      (v :
                                                        IsDedekindDomain.HeightOneSpectrum
                                                          (NumberField.RingOfIntegers ℚ)) =>
                                                    IsDedekindDomain.HeightOneSpectrum.asIdeal v ^
                                                      minimalDiscriminantExponent E v,
                                                v ∈
                                                  {v :
                                                    IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) |
                                                    IsDedekindDomain.HeightOneSpectrum.asIdeal v ∣
                                                      Ideal.span
                                                        {(↑(Rat.num (Δ E) *
                                                                (↑(Rat.den (a₁ E) * Rat.den (a₂ E) * Rat.den (a₃ E) *
                                                                        Rat.den (a₄ E) *
                                                                      Rat.den (a₆ E)) :
                                                                  ℤ)) :
                                                            NumberField.RingOfIntegers ℚ)}} := by
  intro R hRpos hnz hreal hbig hcontR hposR hc_nonneg hc_ne hc_im hΩ hReg hcpos hvpos q hRdef hqdef hr0' hq0 hreg1 hr0 f hf1 hfa v hv
  have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v ≠ 0 := (fun h0 => hv (by simp [h0])); by_contra hnot; apply he; unfold WeierstrassCurve.minimalDiscriminantExponent; rw [Int.toNat_eq_zero, neg_nonpos]; unfold WeierstrassCurve.minimal; have hM := (WeierstrassCurve.exists_isMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))).choose_spec; set C0 := (WeierstrassCurve.exists_isMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))).choose with hC0; haveI hWint : WeierstrassCurve.IsIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)) := (WeierstrassCurve.IsIntegral.mk ⟨(⟨⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₁), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₂), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₃), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₄), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩, ⟨algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) ((E : WeierstrassCurve ℚ).a₆), (by rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, FullBSDQ.ffValCompletion, ← Rat.num_div_den (WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)), map_div₀, (show IsDedekindDomain.HeightOneSpectrum.valuation ℚ v ((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℚ) = 1 from by rw [show (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ) * ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ))) (by push_cast; ring)) hmem))), div_one]; exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v ((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).num : NumberField.RingOfIntegers ℚ))⟩⟩ : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v)), (by ext <;> rfl)⟩); haveI hMint : WeierstrassCurve.IsIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))) := (by simpa using hM.val_Δ_maximal.1); have hle : WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)) ≤ WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))) := (by by_contra hlt; push_neg at hlt; have h2 := hM.val_Δ_maximal.2 (j := C0⁻¹) (by simp only [inv_smul_smul]; exact hWint) (by simp only [inv_smul_smul, one_smul]; exact hlt.le); simp only [inv_smul_smul, one_smul] at h2; exact absurd h2 (not_le.mpr hlt)); have hunit : (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v))) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)).Δ = 1 := (by simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; refine (fun hdu => ?_) (show ∃ u : ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v))ˣ, algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (u : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v)) = algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) from by obtain ⟨Wi, hWi⟩ := hWint.integral; have hx : algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) Wi.Δ = algebraMap ℚ (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) := (by have h1 := congrArg WeierstrassCurve.Δ hWi; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h1; exact h1.symm); have hle : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≤ 1 := (by rw [← FullBSDQ.ffValCompletion, ← hx]; exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (NumberField.RingOfIntegers ℚ) ℚ v).mp Wi.Δ.2); have hnum : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : ℚ) = 1 := (by rw [show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : ℚ)) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num : ℤ) : NumberField.RingOfIntegers ℚ)) from (by simp), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; intro hmem; exact hnot (Ideal.dvd_span_singleton.mpr (v.asIdeal.mem_of_dvd (Dvd.intro ((((WeierstrassCurve.a₁ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₂ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₃ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₄ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ) * (((WeierstrassCurve.a₆ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ)) (by push_cast; ring)) hmem))); have hdenle : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℚ) ≤ 1 := (by exact_mod_cast IsDedekindDomain.HeightOneSpectrum.valuation_le_one v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : NumberField.RingOfIntegers ℚ)); have hdenpos : (0 : WithZero (Multiplicative ℤ)) < IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℚ) := (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))); have hval : IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) = 1 := (by rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), map_div₀, hnum] at hle ⊢; have hge : 1 ≤ IsDedekindDomain.HeightOneSpectrum.valuation ℚ v (((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℚ) := (div_le_one₀ hdenpos).mp hle; rw [le_antisymm hdenle hge, div_one]); have hV : Valued.v (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) Wi.Δ) = 1 := (by rw [hx, FullBSDQ.ffValCompletion, hval]); exact ⟨(IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hV : IsUnit Wi.Δ).unit, by rw [IsUnit.unit_spec]; exact hx⟩); obtain ⟨u, hu⟩ := hdu; rw [← hu, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit); have hMv := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))); have hWv := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)); have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ (WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) (C0 • ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v))) : WithZero (Multiplicative ℤ)) := (by have hW1 : ((WeierstrassCurve.valuation_Δ_aux (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) ((E : WeierstrassCurve ℚ)⁄(IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v)) : WithZero (Multiplicative ℤ))) = 1 := (by convert hunit using 1); exact hW1.symm.trans_le (by exact_mod_cast hle)); have hx := h1; rw [hMv] at hx; rw [← WithZero.log_one]; first | exact (WithZero.log_le_log one_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hx))).mpr hx | exact WithZero.log_le_log hx | (convert (WithZero.log_le_log one_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hx))).mpr hx using 3 <;> first | rfl | (congr! <;> exact Subsingleton.elim _ _) | congr! | (simp only [hC0]; congr!) | exact congrArg WeierstrassCurve.Δ (congrArg (· • _) (Subsingleton.elim _ _)))

theorem one_Q5_loop_real_period_rational_n (E : Affine ℚ) [inst : WeierstrassCurve.IsElliptic E]
  (hrank :
    ∀ (L : ℂ → ℂ),
      OAI.NumberTheory.EllipticRank.IsLFunction E L →
        ∃ (a : ℕ),
          analyticOrderAt L (1 : ℂ) = (↑a : ℕ∞) ∧ OAI.NumberTheory.EllipticRank.pointRank E = (↑a : Cardinal.{0}))
  (L : ℂ → ℂ) (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L) (hL : HasMeromorphicContinuation E L)
  (hord : meromorphicOrderAt L (1 : ℂ) = (↑(Module.finrank ℤ (Affine.Point E)) : WithTop ℤ))
  (pf : IsTopologicalGroup (Field.absoluteGaloisGroup ℚ)) (hSha : Finite ↥(Affine.tateShafarevich E))
  (this : Finite ↥(AddCommGroup.torsion (Affine.Point E)))
  (htors : (0 : ℕ) < Nat.card ↥(AddCommGroup.torsion (Affine.Point E)))
  (hShaPos : (0 : ℕ) < Nat.card ↥(Affine.tateShafarevich E)) :
  let R : ℚ :=
    (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) * (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
      (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
  (0 : ℚ) < R →
    (∀ (s : ℂ), (1 : ℝ) < Complex.re s → L s ≠ (0 : ℂ)) →
      (∀ (σ : ℝ), (1 : ℝ) < σ → Complex.im (L (↑σ : ℂ)) = (0 : ℝ)) →
        (∃ (σ₀ : ℝ), (1 : ℝ) < σ₀ ∧ (0 : ℝ) < Complex.re (L (↑σ₀ : ℂ))) →
          ContinuousOn (fun (σ : ℝ) => Complex.re (L (↑σ : ℂ))) (Set.Ioi (1 : ℝ)) →
            (∀ (σ : ℝ), (1 : ℝ) < σ → (0 : ℝ) < Complex.re (L (↑σ : ℂ))) →
              (0 : ℝ) ≤ Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                meromorphicTrailingCoeffAt L (1 : ℂ) ≠ (0 : ℂ) →
                  Complex.im (meromorphicTrailingCoeffAt L (1 : ℂ)) = (0 : ℝ) →
                    (0 : ℝ) < period E →
                      ∀ (pf_1 : Module.Finite ℤ (Affine.Point E ⧸ Submodule.torsion ℤ (Affine.Point E))),
                        (0 : ℝ) < Affine.Point.regulator E →
                          (0 : ℝ) < Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                            (0 : ℝ) <
                                Complex.re (iteratedDeriv (Module.finrank ℤ (Affine.Point E)) L (1 : ℂ)) /
                                  (↑(Nat.factorial (Module.finrank ℤ (Affine.Point E))) : ℝ) →
                              let q_1 : ℚ :=
                                (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                    (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                  (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
                              R = q_1 →
                                q_1 =
                                    (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                        (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                      (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ) →
                                  Module.finrank ℤ (Affine.Point E) = (0 : ℕ) →
                                    Module.finrank ℤ (Affine.Point E ⧸ Submodule.torsion ℤ (Affine.Point E)) = (0 : ℕ) →
                                      Affine.Point.regulator E = (1 : ℝ) →
                                        ∀ (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform),
                                          OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eps f =
                                              (1 :
                                                DirichletCharacter ℂ
                                                  (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level f)) →
                                            (∀ (n : ℕ),
                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a f n =
                                                  (↑((LFunction E : ℕ → ℤ) n) : ℂ)) →
                                              ∀ (pf_2 : Nat.AtLeastTwo (nat_lit 2)),
                                                (2 : ℝ) *
                                                      ∫ (x : ℝ),
                                                        realPeriodIntegrand
                                                          (map E
                                                            (NumberField.InfinitePlace.embedding_of_isReal
                                                              Rat.isReal_infinitePlace))
                                                          x ≠
                                                    (0 : ℝ) →
                                                  (∀ (p : Nat.Primes),
                                                      |(↑((LFunction E : ℕ → ℤ) (↑p : ℕ)) : ℝ)| <
                                                        (↑(↑p : ℕ) : ℝ) + (1 : ℝ)) →
                                                    (↑(2 : ℕ) : ℝ) + (1 : ℝ) - (↑((LFunction E : ℕ → ℤ) (2 : ℕ)) : ℝ) ≠
                                                        (0 : ℝ) →
                                                      ∀ (pM : ℕ),
                                                        Nat.Prime pM →
                                                          pM ≡ (1 : ℕ) [MOD
                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                f] →
                                                            ∀
                                                              (δM :
                                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                    pM →
                                                                  Matrix.SpecialLinearGroup (Fin (2 : ℕ)) ℤ),
                                                              (∀
                                                                  (i :
                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                      pM),
                                                                  δM i ∈
                                                                    CongruenceSubgroup.Gamma1
                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                        f)) →
                                                                (∀
                                                                    (f_1 :
                                                                      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform),
                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                          f_1 ∣
                                                                        OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                          f →
                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                              f_1 pM -
                                                                            ((↑pM : ℂ) + (1 : ℂ))) *
                                                                          (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                ModularGroup.S :
                                                                              (UpperHalfPlane → ℂ) → ℂ)
                                                                            (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                  f_1) :
                                                                              UpperHalfPlane → ℂ) =
                                                                        ∑ i :
                                                                          OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                            pM,
                                                                          (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                (δM i) :
                                                                              (UpperHalfPlane → ℂ) → ℂ)
                                                                            (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                  f_1) :
                                                                              UpperHalfPlane → ℂ)) →
                                                                  (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                            f pM -
                                                                          ((↑pM : ℂ) + (1 : ℂ))) *
                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                              ModularGroup.S :
                                                                            (UpperHalfPlane → ℂ) → ℂ)
                                                                          (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                f) :
                                                                            UpperHalfPlane → ℂ) =
                                                                      ∑ i :
                                                                        OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                          pM,
                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                              (δM i) :
                                                                            (UpperHalfPlane → ℂ) → ℂ)
                                                                          (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                f) :
                                                                            UpperHalfPlane → ℂ) →
                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                            f pM -
                                                                          ((↑pM : ℂ) + (1 : ℂ)) ≠
                                                                        (0 : ℂ) →
                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                ModularGroup.S :
                                                                              (UpperHalfPlane → ℂ) → ℂ)
                                                                            (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                  f) :
                                                                              UpperHalfPlane → ℂ) =
                                                                          (∑ i :
                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                                pM,
                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                    (δM i) :
                                                                                  (UpperHalfPlane → ℂ) → ℂ)
                                                                                (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                      f) :
                                                                                  UpperHalfPlane → ℂ)) /
                                                                            (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                f pM -
                                                                              ((↑pM : ℂ) + (1 : ℂ))) →
                                                                        (∀ (n : ℕ),
                                                                            ∃ (q : ℚ),
                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                  f n =
                                                                                (↑q : ℂ)) →
                                                                          Complex.re (L (1 : ℂ)) =
                                                                              Complex.re
                                                                                ((∑ i :
                                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                                      pM,
                                                                                    (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                          (δM i) :
                                                                                        (UpperHalfPlane → ℂ) → ℂ)
                                                                                      (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                            f) :
                                                                                        UpperHalfPlane → ℂ)) /
                                                                                  (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                      f pM -
                                                                                    ((↑pM : ℂ) + (1 : ℂ)))) →
                                                                            ∀ (q : ℚ),
                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                    f pM =
                                                                                  (↑q : ℂ) →
                                                                                (∀
                                                                                    (l :
                                                                                      List
                                                                                        (Matrix.SpecialLinearGroup
                                                                                          (Fin (2 : ℕ)) ℤ)),
                                                                                    (∀ g ∈ l,
                                                                                        g ∈
                                                                                          CongruenceSubgroup.Gamma1
                                                                                            (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                              f)) →
                                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                              (List.prod l) :
                                                                                            (UpperHalfPlane → ℂ) → ℂ)
                                                                                          (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                                f) :
                                                                                            UpperHalfPlane → ℂ) =
                                                                                        List.sum
                                                                                          (List.map
                                                                                            (fun
                                                                                                (g :
                                                                                                  Matrix.SpecialLinearGroup
                                                                                                    (Fin (2 : ℕ)) ℤ) =>
                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                                    g :
                                                                                                  (UpperHalfPlane → ℂ) →
                                                                                                    ℂ)
                                                                                                (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                                      f) :
                                                                                                  UpperHalfPlane → ℂ))
                                                                                            l)) →
                                                                                  List.prod
                                                                                        (List.map δM
                                                                                          (Finset.toList Finset.univ)) ∈
                                                                                      CongruenceSubgroup.Gamma1
                                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                          f) →
                                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar
                                                                                          f =
                                                                                        f →
                                                                                      (∀ (z : ℂ),
                                                                                          (starRingEnd ℂ : ℂ → ℂ)
                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                f z) =
                                                                                            OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar
                                                                                                f)
                                                                                              (-(starRingEnd ℂ : ℂ → ℂ)
                                                                                                  z)) →
                                                                                        (starRingEnd ℂ : ℂ → ℂ)
                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                f
                                                                                                (List.prod
                                                                                                  (List.map δM
                                                                                                    (Finset.toList
                                                                                                      Finset.univ)))) =
                                                                                            OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                f
                                                                                                (-(starRingEnd ℂ :
                                                                                                      ℂ → ℂ)
                                                                                                    (↑(List.prod
                                                                                                            (List.map δM
                                                                                                              (Finset.toList
                                                                                                                Finset.univ)) •
                                                                                                          UpperHalfPlane.I) :
                                                                                                      ℂ)) -
                                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                f
                                                                                                (↑UpperHalfPlane.I :
                                                                                                  ℂ) →
                                                                                          ∀ (pf_3 : NeZero (2 : ℕ))
                                                                                            (pf_4 :
                                                                                              Matrix.det
                                                                                                  !![(↑(List.prod
                                                                                                              (List.map
                                                                                                                δM
                                                                                                                (Finset.toList
                                                                                                                  Finset.univ))) :
                                                                                                          Matrix
                                                                                                            (Fin
                                                                                                              (2 : ℕ))
                                                                                                            (Fin
                                                                                                              (2 : ℕ))
                                                                                                            ℤ)
                                                                                                        (0 :
                                                                                                          Fin (2 : ℕ))
                                                                                                        (0 :
                                                                                                          Fin (2 : ℕ)),
                                                                                                      -(↑(List.prod
                                                                                                                (List.map
                                                                                                                  δM
                                                                                                                  (Finset.toList
                                                                                                                    Finset.univ))) :
                                                                                                            Matrix
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ)
                                                                                                          (0 :
                                                                                                            Fin (2 : ℕ))
                                                                                                          (1 :
                                                                                                            Fin
                                                                                                              (2 : ℕ));
                                                                                                    -(↑(List.prod
                                                                                                                (List.map
                                                                                                                  δM
                                                                                                                  (Finset.toList
                                                                                                                    Finset.univ))) :
                                                                                                            Matrix
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ)
                                                                                                          (1 :
                                                                                                            Fin (2 : ℕ))
                                                                                                          (0 :
                                                                                                            Fin
                                                                                                              (2 : ℕ)),
                                                                                                      (↑(List.prod
                                                                                                              (List.map
                                                                                                                δM
                                                                                                                (Finset.toList
                                                                                                                  Finset.univ))) :
                                                                                                          Matrix
                                                                                                            (Fin
                                                                                                              (2 : ℕ))
                                                                                                            (Fin
                                                                                                              (2 : ℕ))
                                                                                                            ℤ)
                                                                                                        (1 :
                                                                                                          Fin (2 : ℕ))
                                                                                                        (1 :
                                                                                                          Fin
                                                                                                            (2 : ℕ))] =
                                                                                                (1 : ℤ)),
                                                                                            -(starRingEnd ℂ : ℂ → ℂ)
                                                                                                    (↑(List.prod
                                                                                                            (List.map δM
                                                                                                              (Finset.toList
                                                                                                                Finset.univ)) •
                                                                                                          UpperHalfPlane.I) :
                                                                                                      ℂ) =
                                                                                                (↑((have this :
                                                                                                        Matrix.SpecialLinearGroup
                                                                                                          (Fin (2 : ℕ))
                                                                                                          ℤ :=
                                                                                                        ⟨!![(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ)),
                                                                                                              -(↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ));
                                                                                                            -(↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ)),
                                                                                                              (↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))],
                                                                                                          pf_4⟩;
                                                                                                      this) •
                                                                                                      UpperHalfPlane.I) :
                                                                                                  ℂ) →
                                                                                              (starRingEnd ℂ : ℂ → ℂ)
                                                                                                    (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                      f
                                                                                                      (List.prod
                                                                                                        (List.map δM
                                                                                                          (Finset.toList
                                                                                                            Finset.univ)))) =
                                                                                                  OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                    f
                                                                                                    (have this :
                                                                                                      Matrix.SpecialLinearGroup
                                                                                                        (Fin (2 : ℕ))
                                                                                                        ℤ :=
                                                                                                      ⟨!![(↑(List.prod
                                                                                                                    (List.map
                                                                                                                      δM
                                                                                                                      (Finset.toList
                                                                                                                        Finset.univ))) :
                                                                                                                Matrix
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ)
                                                                                                              (0 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                              (0 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ)),
                                                                                                            -(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ));
                                                                                                          -(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ)),
                                                                                                            (↑(List.prod
                                                                                                                    (List.map
                                                                                                                      δM
                                                                                                                      (Finset.toList
                                                                                                                        Finset.univ))) :
                                                                                                                Matrix
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ)
                                                                                                              (1 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                              (1 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))],
                                                                                                        pf_4⟩;
                                                                                                    this) →
                                                                                                (have this :
                                                                                                      Matrix.SpecialLinearGroup
                                                                                                        (Fin (2 : ℕ))
                                                                                                        ℤ :=
                                                                                                      ⟨!![(↑(List.prod
                                                                                                                    (List.map
                                                                                                                      δM
                                                                                                                      (Finset.toList
                                                                                                                        Finset.univ))) :
                                                                                                                Matrix
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ)
                                                                                                              (0 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                              (0 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ)),
                                                                                                            -(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ));
                                                                                                          -(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ)),
                                                                                                            (↑(List.prod
                                                                                                                    (List.map
                                                                                                                      δM
                                                                                                                      (Finset.toList
                                                                                                                        Finset.univ))) :
                                                                                                                Matrix
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ)
                                                                                                              (1 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                              (1 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))],
                                                                                                        pf_4⟩;
                                                                                                    this) ∈
                                                                                                    CongruenceSubgroup.Gamma1
                                                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                                        f) →
                                                                                                  OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                          f
                                                                                                          (List.prod
                                                                                                            (List.map δM
                                                                                                              (Finset.toList
                                                                                                                Finset.univ))) +
                                                                                                        OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                          f
                                                                                                          (have this :
                                                                                                            Matrix.SpecialLinearGroup
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ :=
                                                                                                            ⟨!![(↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ)),
                                                                                                                  -(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ));
                                                                                                                -(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ)),
                                                                                                                  (↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))],
                                                                                                              pf_4⟩;
                                                                                                          this) =
                                                                                                      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                        f
                                                                                                        ((have this :
                                                                                                            Matrix.SpecialLinearGroup
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ :=
                                                                                                            ⟨!![(↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ)),
                                                                                                                  -(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ));
                                                                                                                -(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ)),
                                                                                                                  (↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))],
                                                                                                              pf_4⟩;
                                                                                                          this) *
                                                                                                          List.prod
                                                                                                            (List.map δM
                                                                                                              (Finset.toList
                                                                                                                Finset.univ))) →
                                                                                                    Complex.re
                                                                                                          (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                            f
                                                                                                            ((have
                                                                                                                this :
                                                                                                                Matrix.SpecialLinearGroup
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ :=
                                                                                                                ⟨!![(↑(List.prod
                                                                                                                              (List.map
                                                                                                                                δM
                                                                                                                                (Finset.toList
                                                                                                                                  Finset.univ))) :
                                                                                                                          Matrix
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            ℤ)
                                                                                                                        (0 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                        (0 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ)),
                                                                                                                      -(↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ));
                                                                                                                    -(↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ)),
                                                                                                                      (↑(List.prod
                                                                                                                              (List.map
                                                                                                                                δM
                                                                                                                                (Finset.toList
                                                                                                                                  Finset.univ))) :
                                                                                                                          Matrix
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            ℤ)
                                                                                                                        (1 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                        (1 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))],
                                                                                                                  pf_4⟩;
                                                                                                              this) *
                                                                                                              List.prod
                                                                                                                (List.map
                                                                                                                  δM
                                                                                                                  (Finset.toList
                                                                                                                    Finset.univ)))) =
                                                                                                        (2 : ℝ) *
                                                                                                          (Complex.re
                                                                                                              (L
                                                                                                                (1 :
                                                                                                                  ℂ)) *
                                                                                                            Complex.re
                                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                                                  f pM -
                                                                                                                ((↑pM :
                                                                                                                    ℂ) +
                                                                                                                  (1 :
                                                                                                                    ℂ)))) →
                                                                                                      Complex.im
                                                                                                            (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                              f
                                                                                                              ((have
                                                                                                                  this :
                                                                                                                  Matrix.SpecialLinearGroup
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ :=
                                                                                                                  ⟨!![(↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ)),
                                                                                                                        -(↑(List.prod
                                                                                                                                  (List.map
                                                                                                                                    δM
                                                                                                                                    (Finset.toList
                                                                                                                                      Finset.univ))) :
                                                                                                                              Matrix
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                ℤ)
                                                                                                                            (0 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                            (1 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ));
                                                                                                                      -(↑(List.prod
                                                                                                                                  (List.map
                                                                                                                                    δM
                                                                                                                                    (Finset.toList
                                                                                                                                      Finset.univ))) :
                                                                                                                              Matrix
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                ℤ)
                                                                                                                            (1 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                            (0 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ)),
                                                                                                                        (↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))],
                                                                                                                    pf_4⟩;
                                                                                                                this) *
                                                                                                                List.prod
                                                                                                                  (List.map
                                                                                                                    δM
                                                                                                                    (Finset.toList
                                                                                                                      Finset.univ)))) =
                                                                                                          (0 : ℝ) →
                                                                                                        ∀
                                                                                                          X ∈
                                                                                                            CongruenceSubgroup.Gamma1
                                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                                                f),
                                                                                                          Complex.re
                                                                                                                (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                                  f X) =
                                                                                                              (2 : ℝ) *
                                                                                                                (Complex.re
                                                                                                                    (L
                                                                                                                      (1 :
                                                                                                                        ℂ)) *
                                                                                                                  Complex.re
                                                                                                                    (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                                                        f
                                                                                                                        pM -
                                                                                                                      ((↑pM :
                                                                                                                          ℂ) +
                                                                                                                        (1 :
                                                                                                                          ℂ)))) →
                                                                                                            ∃ (qa1 : ℚ),
                                                                                                              Complex.re
                                                                                                                  ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                                                        X :
                                                                                                                      (UpperHalfPlane →
                                                                                                                          ℂ) →
                                                                                                                        ℂ)
                                                                                                                    (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                                                          f) :
                                                                                                                      UpperHalfPlane →
                                                                                                                        ℂ)) =
                                                                                                                (↑qa1 :
                                                                                                                    ℝ) *
                                                                                                                  ((2 :
                                                                                                                      ℝ) *
                                                                                                                    ∫ (x :
                                                                                                                      ℝ),
                                                                                                                      realPeriodIntegrand
                                                                                                                        (map
                                                                                                                          E
                                                                                                                          (NumberField.InfinitePlace.embedding_of_isReal
                                                                                                                            Rat.isReal_infinitePlace))
                                                                                                                        x) := by
  intros
  apply FullBSDQ.S5Period.loop_rat_of_anchor (hanchor := FullBSDQ.S5Period.anchor_of_witness _ _ _ (by assumption) ?Q5_curve_period_witness) <;> first | assumption | exact CongruenceSubgroup.Gamma1_in_Gamma0 _ (by assumption) | skip


theorem one_Q5_loop_real_period_rational_4 (E : Affine ℚ) [inst : WeierstrassCurve.IsElliptic E]
  (hrank :
    ∀ (L : ℂ → ℂ),
      OAI.NumberTheory.EllipticRank.IsLFunction E L →
        ∃ (a : ℕ),
          analyticOrderAt L (1 : ℂ) = (↑a : ℕ∞) ∧ OAI.NumberTheory.EllipticRank.pointRank E = (↑a : Cardinal.{0}))
  (L : ℂ → ℂ) (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L) (hL : HasMeromorphicContinuation E L)
  (hord : meromorphicOrderAt L (1 : ℂ) = (↑(Module.finrank ℤ (Affine.Point E)) : WithTop ℤ))
  (pf : IsTopologicalGroup (Field.absoluteGaloisGroup ℚ)) (hSha : Finite ↥(Affine.tateShafarevich E))
  (this : Finite ↥(AddCommGroup.torsion (Affine.Point E)))
  (htors : (0 : ℕ) < Nat.card ↥(AddCommGroup.torsion (Affine.Point E)))
  (hShaPos : (0 : ℕ) < Nat.card ↥(Affine.tateShafarevich E)) :
  let R : ℚ :=
    (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) * (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
      (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
  (0 : ℚ) < R →
    (∀ (s : ℂ), (1 : ℝ) < Complex.re s → L s ≠ (0 : ℂ)) →
      (∀ (σ : ℝ), (1 : ℝ) < σ → Complex.im (L (↑σ : ℂ)) = (0 : ℝ)) →
        (∃ (σ₀ : ℝ), (1 : ℝ) < σ₀ ∧ (0 : ℝ) < Complex.re (L (↑σ₀ : ℂ))) →
          ContinuousOn (fun (σ : ℝ) => Complex.re (L (↑σ : ℂ))) (Set.Ioi (1 : ℝ)) →
            (∀ (σ : ℝ), (1 : ℝ) < σ → (0 : ℝ) < Complex.re (L (↑σ : ℂ))) →
              (0 : ℝ) ≤ Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                meromorphicTrailingCoeffAt L (1 : ℂ) ≠ (0 : ℂ) →
                  Complex.im (meromorphicTrailingCoeffAt L (1 : ℂ)) = (0 : ℝ) →
                    (0 : ℝ) < period E →
                      ∀ (pf_1 : Module.Finite ℤ (Affine.Point E ⧸ Submodule.torsion ℤ (Affine.Point E))),
                        (0 : ℝ) < Affine.Point.regulator E →
                          (0 : ℝ) < Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                            (0 : ℝ) <
                                Complex.re (iteratedDeriv (Module.finrank ℤ (Affine.Point E)) L (1 : ℂ)) /
                                  (↑(Nat.factorial (Module.finrank ℤ (Affine.Point E))) : ℝ) →
                              let q_1 : ℚ :=
                                (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                    (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                  (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
                              R = q_1 →
                                q_1 =
                                    (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                        (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                      (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ) →
                                  Complex.re (iteratedDeriv (Module.finrank ℤ (Affine.Point E)) L (1 : ℂ)) /
                                        (↑(Nat.factorial (Module.finrank ℤ (Affine.Point E))) : ℝ) =
                                      (↑q_1 : ℝ) * period E * Affine.Point.regulator E →
                                    Module.finrank ℤ (Affine.Point E) = (0 : ℕ) →
                                      Module.finrank ℤ (Affine.Point E ⧸ Submodule.torsion ℤ (Affine.Point E)) =
                                          (0 : ℕ) →
                                        Affine.Point.regulator E = (1 : ℝ) →
                                          ∀ (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform),
                                            OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eps f =
                                                (1 :
                                                  DirichletCharacter ℂ
                                                    (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                      f)) →
                                              (∀ (n : ℕ),
                                                  OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a f n =
                                                    (↑((LFunction E : ℕ → ℤ) n) : ℂ)) →
                                                ∀ (pf_2 : Nat.AtLeastTwo (nat_lit 2)),
                                                  (2 : ℝ) *
                                                        ∫ (x : ℝ),
                                                          realPeriodIntegrand
                                                            (map E
                                                              (NumberField.InfinitePlace.embedding_of_isReal
                                                                Rat.isReal_infinitePlace))
                                                            x ≠
                                                      (0 : ℝ) →
                                                    (∀ (p : Nat.Primes),
                                                        |(↑((LFunction E : ℕ → ℤ) (↑p : ℕ)) : ℝ)| <
                                                          (↑(↑p : ℕ) : ℝ) + (1 : ℝ)) →
                                                      (↑(2 : ℕ) : ℝ) + (1 : ℝ) -
                                                            (↑((LFunction E : ℕ → ℤ) (2 : ℕ)) : ℝ) ≠
                                                          (0 : ℝ) →
                                                        ∀ (pM : ℕ),
                                                          Nat.Prime pM →
                                                            pM ≡ (1 : ℕ) [MOD
                                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                  f] →
                                                              ∀
                                                                (δM :
                                                                  OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                      pM →
                                                                    Matrix.SpecialLinearGroup (Fin (2 : ℕ)) ℤ),
                                                                (∀
                                                                    (i :
                                                                      OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                        pM),
                                                                    δM i ∈
                                                                      CongruenceSubgroup.Gamma1
                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                          f)) →
                                                                  (∀
                                                                      (f_1 :
                                                                        OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform),
                                                                      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                            f_1 ∣
                                                                          OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                            f →
                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                f_1 pM -
                                                                              ((↑pM : ℂ) + (1 : ℂ))) *
                                                                            (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                  ModularGroup.S :
                                                                                (UpperHalfPlane → ℂ) → ℂ)
                                                                              (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                    f_1) :
                                                                                UpperHalfPlane → ℂ) =
                                                                          ∑ i :
                                                                            OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                              pM,
                                                                            (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                  (δM i) :
                                                                                (UpperHalfPlane → ℂ) → ℂ)
                                                                              (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                    f_1) :
                                                                                UpperHalfPlane → ℂ)) →
                                                                    (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                              f pM -
                                                                            ((↑pM : ℂ) + (1 : ℂ))) *
                                                                          (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                ModularGroup.S :
                                                                              (UpperHalfPlane → ℂ) → ℂ)
                                                                            (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                  f) :
                                                                              UpperHalfPlane → ℂ) =
                                                                        ∑ i :
                                                                          OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                            pM,
                                                                          (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                (δM i) :
                                                                              (UpperHalfPlane → ℂ) → ℂ)
                                                                            (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                  f) :
                                                                              UpperHalfPlane → ℂ) →
                                                                      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                              f pM -
                                                                            ((↑pM : ℂ) + (1 : ℂ)) ≠
                                                                          (0 : ℂ) →
                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                  ModularGroup.S :
                                                                                (UpperHalfPlane → ℂ) → ℂ)
                                                                              (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                    f) :
                                                                                UpperHalfPlane → ℂ) =
                                                                            (∑ i :
                                                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                                  pM,
                                                                                (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                      (δM i) :
                                                                                    (UpperHalfPlane → ℂ) → ℂ)
                                                                                  (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                        f) :
                                                                                    UpperHalfPlane → ℂ)) /
                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                  f pM -
                                                                                ((↑pM : ℂ) + (1 : ℂ))) →
                                                                          (∀ (n : ℕ),
                                                                              ∃ (q : ℚ),
                                                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                    f n =
                                                                                  (↑q : ℂ)) →
                                                                            Complex.re (L (1 : ℂ)) =
                                                                                Complex.re
                                                                                  ((∑ i :
                                                                                      OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                                        pM,
                                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                            (δM i) :
                                                                                          (UpperHalfPlane → ℂ) → ℂ)
                                                                                        (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                              f) :
                                                                                          UpperHalfPlane → ℂ)) /
                                                                                    (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                        f pM -
                                                                                      ((↑pM : ℂ) + (1 : ℂ)))) →
                                                                              ∀ (q : ℚ),
                                                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                      f pM =
                                                                                    (↑q : ℂ) →
                                                                                  (∀
                                                                                      (l :
                                                                                        List
                                                                                          (Matrix.SpecialLinearGroup
                                                                                            (Fin (2 : ℕ)) ℤ)),
                                                                                      (∀ g ∈ l,
                                                                                          g ∈
                                                                                            CongruenceSubgroup.Gamma1
                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                                f)) →
                                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                                (List.prod l) :
                                                                                              (UpperHalfPlane → ℂ) → ℂ)
                                                                                            (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                                  f) :
                                                                                              UpperHalfPlane → ℂ) =
                                                                                          List.sum
                                                                                            (List.map
                                                                                              (fun
                                                                                                  (g :
                                                                                                    Matrix.SpecialLinearGroup
                                                                                                      (Fin (2 : ℕ))
                                                                                                      ℤ) =>
                                                                                                (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                                      g :
                                                                                                    (UpperHalfPlane →
                                                                                                        ℂ) →
                                                                                                      ℂ)
                                                                                                  (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                                        f) :
                                                                                                    UpperHalfPlane → ℂ))
                                                                                              l)) →
                                                                                    List.prod
                                                                                          (List.map δM
                                                                                            (Finset.toList
                                                                                              Finset.univ)) ∈
                                                                                        CongruenceSubgroup.Gamma1
                                                                                          (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                            f) →
                                                                                      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar
                                                                                            f =
                                                                                          f →
                                                                                        (∀ (z : ℂ),
                                                                                            (starRingEnd ℂ : ℂ → ℂ)
                                                                                                (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                  f z) =
                                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar
                                                                                                  f)
                                                                                                (-(starRingEnd ℂ :
                                                                                                      ℂ → ℂ)
                                                                                                    z)) →
                                                                                          (starRingEnd ℂ : ℂ → ℂ)
                                                                                                (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                  f
                                                                                                  (List.prod
                                                                                                    (List.map δM
                                                                                                      (Finset.toList
                                                                                                        Finset.univ)))) =
                                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                  f
                                                                                                  (-(starRingEnd ℂ :
                                                                                                        ℂ → ℂ)
                                                                                                      (↑(List.prod
                                                                                                              (List.map
                                                                                                                δM
                                                                                                                (Finset.toList
                                                                                                                  Finset.univ)) •
                                                                                                            UpperHalfPlane.I) :
                                                                                                        ℂ)) -
                                                                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                  f
                                                                                                  (↑UpperHalfPlane.I :
                                                                                                    ℂ) →
                                                                                            ∀ (pf_3 : NeZero (2 : ℕ))
                                                                                              (pf_4 :
                                                                                                Matrix.det
                                                                                                    !![(↑(List.prod
                                                                                                                (List.map
                                                                                                                  δM
                                                                                                                  (Finset.toList
                                                                                                                    Finset.univ))) :
                                                                                                            Matrix
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ)
                                                                                                          (0 :
                                                                                                            Fin (2 : ℕ))
                                                                                                          (0 :
                                                                                                            Fin
                                                                                                              (2 : ℕ)),
                                                                                                        -(↑(List.prod
                                                                                                                  (List.map
                                                                                                                    δM
                                                                                                                    (Finset.toList
                                                                                                                      Finset.univ))) :
                                                                                                              Matrix
                                                                                                                (Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                                (Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                                ℤ)
                                                                                                            (0 :
                                                                                                              Fin
                                                                                                                (2 : ℕ))
                                                                                                            (1 :
                                                                                                              Fin
                                                                                                                (2 :
                                                                                                                  ℕ));
                                                                                                      -(↑(List.prod
                                                                                                                  (List.map
                                                                                                                    δM
                                                                                                                    (Finset.toList
                                                                                                                      Finset.univ))) :
                                                                                                              Matrix
                                                                                                                (Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                                (Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                                ℤ)
                                                                                                            (1 :
                                                                                                              Fin
                                                                                                                (2 : ℕ))
                                                                                                            (0 :
                                                                                                              Fin
                                                                                                                (2 :
                                                                                                                  ℕ)),
                                                                                                        (↑(List.prod
                                                                                                                (List.map
                                                                                                                  δM
                                                                                                                  (Finset.toList
                                                                                                                    Finset.univ))) :
                                                                                                            Matrix
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ)
                                                                                                          (1 :
                                                                                                            Fin (2 : ℕ))
                                                                                                          (1 :
                                                                                                            Fin
                                                                                                              (2 :
                                                                                                                ℕ))] =
                                                                                                  (1 : ℤ)),
                                                                                              -(starRingEnd ℂ : ℂ → ℂ)
                                                                                                      (↑(List.prod
                                                                                                              (List.map
                                                                                                                δM
                                                                                                                (Finset.toList
                                                                                                                  Finset.univ)) •
                                                                                                            UpperHalfPlane.I) :
                                                                                                        ℂ) =
                                                                                                  (↑((have this :
                                                                                                          Matrix.SpecialLinearGroup
                                                                                                            (Fin
                                                                                                              (2 : ℕ))
                                                                                                            ℤ :=
                                                                                                          ⟨!![(↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ)),
                                                                                                                -(↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ));
                                                                                                              -(↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ)),
                                                                                                                (↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))],
                                                                                                            pf_4⟩;
                                                                                                        this) •
                                                                                                        UpperHalfPlane.I) :
                                                                                                    ℂ) →
                                                                                                (starRingEnd ℂ : ℂ → ℂ)
                                                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                        f
                                                                                                        (List.prod
                                                                                                          (List.map δM
                                                                                                            (Finset.toList
                                                                                                              Finset.univ)))) =
                                                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                      f
                                                                                                      (have this :
                                                                                                        Matrix.SpecialLinearGroup
                                                                                                          (Fin (2 : ℕ))
                                                                                                          ℤ :=
                                                                                                        ⟨!![(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ)),
                                                                                                              -(↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ));
                                                                                                            -(↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ)),
                                                                                                              (↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))],
                                                                                                          pf_4⟩;
                                                                                                      this) →
                                                                                                  (have this :
                                                                                                        Matrix.SpecialLinearGroup
                                                                                                          (Fin (2 : ℕ))
                                                                                                          ℤ :=
                                                                                                        ⟨!![(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ)),
                                                                                                              -(↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ));
                                                                                                            -(↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ)),
                                                                                                              (↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))],
                                                                                                          pf_4⟩;
                                                                                                      this) ∈
                                                                                                      CongruenceSubgroup.Gamma1
                                                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                                          f) →
                                                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                            f
                                                                                                            (List.prod
                                                                                                              (List.map
                                                                                                                δM
                                                                                                                (Finset.toList
                                                                                                                  Finset.univ))) +
                                                                                                          OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                            f
                                                                                                            (have this :
                                                                                                              Matrix.SpecialLinearGroup
                                                                                                                (Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                                ℤ :=
                                                                                                              ⟨!![(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ)),
                                                                                                                    -(↑(List.prod
                                                                                                                              (List.map
                                                                                                                                δM
                                                                                                                                (Finset.toList
                                                                                                                                  Finset.univ))) :
                                                                                                                          Matrix
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            ℤ)
                                                                                                                        (0 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                        (1 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ));
                                                                                                                  -(↑(List.prod
                                                                                                                              (List.map
                                                                                                                                δM
                                                                                                                                (Finset.toList
                                                                                                                                  Finset.univ))) :
                                                                                                                          Matrix
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            ℤ)
                                                                                                                        (1 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                        (0 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ)),
                                                                                                                    (↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))],
                                                                                                                pf_4⟩;
                                                                                                            this) =
                                                                                                        OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                          f
                                                                                                          ((have this :
                                                                                                              Matrix.SpecialLinearGroup
                                                                                                                (Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                                ℤ :=
                                                                                                              ⟨!![(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ)),
                                                                                                                    -(↑(List.prod
                                                                                                                              (List.map
                                                                                                                                δM
                                                                                                                                (Finset.toList
                                                                                                                                  Finset.univ))) :
                                                                                                                          Matrix
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            ℤ)
                                                                                                                        (0 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                        (1 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ));
                                                                                                                  -(↑(List.prod
                                                                                                                              (List.map
                                                                                                                                δM
                                                                                                                                (Finset.toList
                                                                                                                                  Finset.univ))) :
                                                                                                                          Matrix
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            ℤ)
                                                                                                                        (1 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                        (0 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ)),
                                                                                                                    (↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))],
                                                                                                                pf_4⟩;
                                                                                                            this) *
                                                                                                            List.prod
                                                                                                              (List.map
                                                                                                                δM
                                                                                                                (Finset.toList
                                                                                                                  Finset.univ))) →
                                                                                                      Complex.re
                                                                                                            (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                              f
                                                                                                              ((have
                                                                                                                  this :
                                                                                                                  Matrix.SpecialLinearGroup
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ :=
                                                                                                                  ⟨!![(↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ)),
                                                                                                                        -(↑(List.prod
                                                                                                                                  (List.map
                                                                                                                                    δM
                                                                                                                                    (Finset.toList
                                                                                                                                      Finset.univ))) :
                                                                                                                              Matrix
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                ℤ)
                                                                                                                            (0 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                            (1 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ));
                                                                                                                      -(↑(List.prod
                                                                                                                                  (List.map
                                                                                                                                    δM
                                                                                                                                    (Finset.toList
                                                                                                                                      Finset.univ))) :
                                                                                                                              Matrix
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                ℤ)
                                                                                                                            (1 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                            (0 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ)),
                                                                                                                        (↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))],
                                                                                                                    pf_4⟩;
                                                                                                                this) *
                                                                                                                List.prod
                                                                                                                  (List.map
                                                                                                                    δM
                                                                                                                    (Finset.toList
                                                                                                                      Finset.univ)))) =
                                                                                                          (2 : ℝ) *
                                                                                                            (Complex.re
                                                                                                                (L
                                                                                                                  (1 :
                                                                                                                    ℂ)) *
                                                                                                              Complex.re
                                                                                                                (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                                                    f
                                                                                                                    pM -
                                                                                                                  ((↑pM :
                                                                                                                      ℂ) +
                                                                                                                    (1 :
                                                                                                                      ℂ)))) →
                                                                                                        Complex.im
                                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                                f
                                                                                                                ((have
                                                                                                                    this :
                                                                                                                    Matrix.SpecialLinearGroup
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ :=
                                                                                                                    ⟨!![(↑(List.prod
                                                                                                                                  (List.map
                                                                                                                                    δM
                                                                                                                                    (Finset.toList
                                                                                                                                      Finset.univ))) :
                                                                                                                              Matrix
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                ℤ)
                                                                                                                            (0 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                            (0 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ)),
                                                                                                                          -(↑(List.prod
                                                                                                                                    (List.map
                                                                                                                                      δM
                                                                                                                                      (Finset.toList
                                                                                                                                        Finset.univ))) :
                                                                                                                                Matrix
                                                                                                                                  (Fin
                                                                                                                                    (2 :
                                                                                                                                      ℕ))
                                                                                                                                  (Fin
                                                                                                                                    (2 :
                                                                                                                                      ℕ))
                                                                                                                                  ℤ)
                                                                                                                              (0 :
                                                                                                                                Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                              (1 :
                                                                                                                                Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ));
                                                                                                                        -(↑(List.prod
                                                                                                                                    (List.map
                                                                                                                                      δM
                                                                                                                                      (Finset.toList
                                                                                                                                        Finset.univ))) :
                                                                                                                                Matrix
                                                                                                                                  (Fin
                                                                                                                                    (2 :
                                                                                                                                      ℕ))
                                                                                                                                  (Fin
                                                                                                                                    (2 :
                                                                                                                                      ℕ))
                                                                                                                                  ℤ)
                                                                                                                              (1 :
                                                                                                                                Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                              (0 :
                                                                                                                                Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ)),
                                                                                                                          (↑(List.prod
                                                                                                                                  (List.map
                                                                                                                                    δM
                                                                                                                                    (Finset.toList
                                                                                                                                      Finset.univ))) :
                                                                                                                              Matrix
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                ℤ)
                                                                                                                            (1 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                            (1 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))],
                                                                                                                      pf_4⟩;
                                                                                                                  this) *
                                                                                                                  List.prod
                                                                                                                    (List.map
                                                                                                                      δM
                                                                                                                      (Finset.toList
                                                                                                                        Finset.univ)))) =
                                                                                                            (0 : ℝ) →
                                                                                                          ∀
                                                                                                            X ∈
                                                                                                              CongruenceSubgroup.Gamma1
                                                                                                                (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                                                  f),
                                                                                                            Complex.re
                                                                                                                  (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                                    f
                                                                                                                    X) =
                                                                                                                (2 :
                                                                                                                    ℝ) *
                                                                                                                  (Complex.re
                                                                                                                      (L
                                                                                                                        (1 :
                                                                                                                          ℂ)) *
                                                                                                                    Complex.re
                                                                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                                                          f
                                                                                                                          pM -
                                                                                                                        ((↑pM :
                                                                                                                            ℂ) +
                                                                                                                          (1 :
                                                                                                                            ℂ)))) →
                                                                                                              ∃ (qa1 :
                                                                                                                ℚ),
                                                                                                                Complex.re
                                                                                                                    ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                                                          X :
                                                                                                                        (UpperHalfPlane →
                                                                                                                            ℂ) →
                                                                                                                          ℂ)
                                                                                                                      (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                                                            f) :
                                                                                                                        UpperHalfPlane →
                                                                                                                          ℂ)) =
                                                                                                                  (↑qa1 :
                                                                                                                      ℝ) *
                                                                                                                    ((2 :
                                                                                                                        ℝ) *
                                                                                                                      ∫ (x :
                                                                                                                        ℝ),
                                                                                                                        realPeriodIntegrand
                                                                                                                          (map
                                                                                                                            E
                                                                                                                            (NumberField.InfinitePlace.embedding_of_isReal
                                                                                                                              Rat.isReal_infinitePlace))
                                                                                                                          x) := by
  intros
  refine (by (try generalize_proofs at *); apply one_Q5_loop_real_period_rational_n <;> first | assumption | infer_instance)

theorem one_Q5_loop_real_period_rational (E : Affine ℚ) [inst : WeierstrassCurve.IsElliptic E]
  (hrank :
    ∀ (L : ℂ → ℂ),
      OAI.NumberTheory.EllipticRank.IsLFunction E L →
        ∃ (a : ℕ),
          analyticOrderAt L (1 : ℂ) = (↑a : ℕ∞) ∧ OAI.NumberTheory.EllipticRank.pointRank E = (↑a : Cardinal.{0}))
  (L : ℂ → ℂ) (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L) (hL : HasMeromorphicContinuation E L)
  (hord : meromorphicOrderAt L (1 : ℂ) = (↑(Module.finrank ℤ (Affine.Point E)) : WithTop ℤ))
  (pf : IsTopologicalGroup (Field.absoluteGaloisGroup ℚ)) (hSha : Finite ↥(Affine.tateShafarevich E))
  (this : Finite ↥(AddCommGroup.torsion (Affine.Point E)))
  (htors : (0 : ℕ) < Nat.card ↥(AddCommGroup.torsion (Affine.Point E)))
  (hShaPos : (0 : ℕ) < Nat.card ↥(Affine.tateShafarevich E)) :
  let R : ℚ :=
    (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) * (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
      (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
  (0 : ℚ) < R →
    (∀ (s : ℂ), (1 : ℝ) < Complex.re s → L s ≠ (0 : ℂ)) →
      (∀ (σ : ℝ), (1 : ℝ) < σ → Complex.im (L (↑σ : ℂ)) = (0 : ℝ)) →
        (∃ (σ₀ : ℝ), (1 : ℝ) < σ₀ ∧ (0 : ℝ) < Complex.re (L (↑σ₀ : ℂ))) →
          ContinuousOn (fun (σ : ℝ) => Complex.re (L (↑σ : ℂ))) (Set.Ioi (1 : ℝ)) →
            (∀ (σ : ℝ), (1 : ℝ) < σ → (0 : ℝ) < Complex.re (L (↑σ : ℂ))) →
              (0 : ℝ) ≤ Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                meromorphicTrailingCoeffAt L (1 : ℂ) ≠ (0 : ℂ) →
                  Complex.im (meromorphicTrailingCoeffAt L (1 : ℂ)) = (0 : ℝ) →
                    (0 : ℝ) < period E →
                      ∀ (pf_1 : Module.Finite ℤ (Affine.Point E ⧸ Submodule.torsion ℤ (Affine.Point E))),
                        (0 : ℝ) < Affine.Point.regulator E →
                          (0 : ℝ) < Complex.re (meromorphicTrailingCoeffAt L (1 : ℂ)) →
                            (0 : ℝ) <
                                Complex.re (iteratedDeriv (Module.finrank ℤ (Affine.Point E)) L (1 : ℂ)) /
                                  (↑(Nat.factorial (Module.finrank ℤ (Affine.Point E))) : ℝ) →
                              let q_1 : ℚ :=
                                (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                    (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                  (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ);
                              R = q_1 →
                                q_1 =
                                    (↑(Nat.card ↥(Affine.tateShafarevich E)) : ℚ) *
                                        (↑(Projective.tamagawaProduct (toProjective E)) : ℚ) /
                                      (↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ) →
                                  Module.finrank ℤ (Affine.Point E) = (0 : ℕ) →
                                    Module.finrank ℤ (Affine.Point E ⧸ Submodule.torsion ℤ (Affine.Point E)) = (0 : ℕ) →
                                      Affine.Point.regulator E = (1 : ℝ) →
                                        ∀ (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform),
                                          OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eps f =
                                              (1 :
                                                DirichletCharacter ℂ
                                                  (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level f)) →
                                            (∀ (n : ℕ),
                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a f n =
                                                  (↑((LFunction E : ℕ → ℤ) n) : ℂ)) →
                                              ∀ (pf_2 : Nat.AtLeastTwo (nat_lit 2)),
                                                (2 : ℝ) *
                                                      ∫ (x : ℝ),
                                                        realPeriodIntegrand
                                                          (map E
                                                            (NumberField.InfinitePlace.embedding_of_isReal
                                                              Rat.isReal_infinitePlace))
                                                          x ≠
                                                    (0 : ℝ) →
                                                  (∀ (p : Nat.Primes),
                                                      |(↑((LFunction E : ℕ → ℤ) (↑p : ℕ)) : ℝ)| <
                                                        (↑(↑p : ℕ) : ℝ) + (1 : ℝ)) →
                                                    (↑(2 : ℕ) : ℝ) + (1 : ℝ) - (↑((LFunction E : ℕ → ℤ) (2 : ℕ)) : ℝ) ≠
                                                        (0 : ℝ) →
                                                      ∀ (pM : ℕ),
                                                        Nat.Prime pM →
                                                          pM ≡ (1 : ℕ) [MOD
                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                f] →
                                                            ∀
                                                              (δM :
                                                                OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                    pM →
                                                                  Matrix.SpecialLinearGroup (Fin (2 : ℕ)) ℤ),
                                                              (∀
                                                                  (i :
                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                      pM),
                                                                  δM i ∈
                                                                    CongruenceSubgroup.Gamma1
                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                        f)) →
                                                                (∀
                                                                    (f_1 :
                                                                      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform),
                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                          f_1 ∣
                                                                        OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                          f →
                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                              f_1 pM -
                                                                            ((↑pM : ℂ) + (1 : ℂ))) *
                                                                          (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                ModularGroup.S :
                                                                              (UpperHalfPlane → ℂ) → ℂ)
                                                                            (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                  f_1) :
                                                                              UpperHalfPlane → ℂ) =
                                                                        ∑ i :
                                                                          OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                            pM,
                                                                          (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                (δM i) :
                                                                              (UpperHalfPlane → ℂ) → ℂ)
                                                                            (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                  f_1) :
                                                                              UpperHalfPlane → ℂ)) →
                                                                  (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                            f pM -
                                                                          ((↑pM : ℂ) + (1 : ℂ))) *
                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                              ModularGroup.S :
                                                                            (UpperHalfPlane → ℂ) → ℂ)
                                                                          (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                f) :
                                                                            UpperHalfPlane → ℂ) =
                                                                      ∑ i :
                                                                        OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                          pM,
                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                              (δM i) :
                                                                            (UpperHalfPlane → ℂ) → ℂ)
                                                                          (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                f) :
                                                                            UpperHalfPlane → ℂ) →
                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                            f pM -
                                                                          ((↑pM : ℂ) + (1 : ℂ)) ≠
                                                                        (0 : ℂ) →
                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                ModularGroup.S :
                                                                              (UpperHalfPlane → ℂ) → ℂ)
                                                                            (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                  f) :
                                                                              UpperHalfPlane → ℂ) =
                                                                          (∑ i :
                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                                pM,
                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                    (δM i) :
                                                                                  (UpperHalfPlane → ℂ) → ℂ)
                                                                                (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                      f) :
                                                                                  UpperHalfPlane → ℂ)) /
                                                                            (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                f pM -
                                                                              ((↑pM : ℂ) + (1 : ℂ))) →
                                                                        (∀ (n : ℕ),
                                                                            ∃ (q : ℚ),
                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                  f n =
                                                                                (↑q : ℂ)) →
                                                                          Complex.re (L (1 : ℂ)) =
                                                                              Complex.re
                                                                                ((∑ i :
                                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Index
                                                                                      pM,
                                                                                    (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                          (δM i) :
                                                                                        (UpperHalfPlane → ℂ) → ℂ)
                                                                                      (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                            f) :
                                                                                        UpperHalfPlane → ℂ)) /
                                                                                  (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                      f pM -
                                                                                    ((↑pM : ℂ) + (1 : ℂ)))) →
                                                                            ∀ (q : ℚ),
                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                    f pM =
                                                                                  (↑q : ℂ) →
                                                                                (∀
                                                                                    (l :
                                                                                      List
                                                                                        (Matrix.SpecialLinearGroup
                                                                                          (Fin (2 : ℕ)) ℤ)),
                                                                                    (∀ g ∈ l,
                                                                                        g ∈
                                                                                          CongruenceSubgroup.Gamma1
                                                                                            (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                              f)) →
                                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                              (List.prod l) :
                                                                                            (UpperHalfPlane → ℂ) → ℂ)
                                                                                          (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                                f) :
                                                                                            UpperHalfPlane → ℂ) =
                                                                                        List.sum
                                                                                          (List.map
                                                                                            (fun
                                                                                                (g :
                                                                                                  Matrix.SpecialLinearGroup
                                                                                                    (Fin (2 : ℕ)) ℤ) =>
                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                                    g :
                                                                                                  (UpperHalfPlane → ℂ) →
                                                                                                    ℂ)
                                                                                                (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                                      f) :
                                                                                                  UpperHalfPlane → ℂ))
                                                                                            l)) →
                                                                                  List.prod
                                                                                        (List.map δM
                                                                                          (Finset.toList Finset.univ)) ∈
                                                                                      CongruenceSubgroup.Gamma1
                                                                                        (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                          f) →
                                                                                    OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar
                                                                                          f =
                                                                                        f →
                                                                                      (∀ (z : ℂ),
                                                                                          (starRingEnd ℂ : ℂ → ℂ)
                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                f z) =
                                                                                            OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar
                                                                                                f)
                                                                                              (-(starRingEnd ℂ : ℂ → ℂ)
                                                                                                  z)) →
                                                                                        (starRingEnd ℂ : ℂ → ℂ)
                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                f
                                                                                                (List.prod
                                                                                                  (List.map δM
                                                                                                    (Finset.toList
                                                                                                      Finset.univ)))) =
                                                                                            OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                f
                                                                                                (-(starRingEnd ℂ :
                                                                                                      ℂ → ℂ)
                                                                                                    (↑(List.prod
                                                                                                            (List.map δM
                                                                                                              (Finset.toList
                                                                                                                Finset.univ)) •
                                                                                                          UpperHalfPlane.I) :
                                                                                                      ℂ)) -
                                                                                              OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler
                                                                                                f
                                                                                                (↑UpperHalfPlane.I :
                                                                                                  ℂ) →
                                                                                          ∀ (pf_3 : NeZero (2 : ℕ))
                                                                                            (pf_4 :
                                                                                              Matrix.det
                                                                                                  !![(↑(List.prod
                                                                                                              (List.map
                                                                                                                δM
                                                                                                                (Finset.toList
                                                                                                                  Finset.univ))) :
                                                                                                          Matrix
                                                                                                            (Fin
                                                                                                              (2 : ℕ))
                                                                                                            (Fin
                                                                                                              (2 : ℕ))
                                                                                                            ℤ)
                                                                                                        (0 :
                                                                                                          Fin (2 : ℕ))
                                                                                                        (0 :
                                                                                                          Fin (2 : ℕ)),
                                                                                                      -(↑(List.prod
                                                                                                                (List.map
                                                                                                                  δM
                                                                                                                  (Finset.toList
                                                                                                                    Finset.univ))) :
                                                                                                            Matrix
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ)
                                                                                                          (0 :
                                                                                                            Fin (2 : ℕ))
                                                                                                          (1 :
                                                                                                            Fin
                                                                                                              (2 : ℕ));
                                                                                                    -(↑(List.prod
                                                                                                                (List.map
                                                                                                                  δM
                                                                                                                  (Finset.toList
                                                                                                                    Finset.univ))) :
                                                                                                            Matrix
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ)
                                                                                                          (1 :
                                                                                                            Fin (2 : ℕ))
                                                                                                          (0 :
                                                                                                            Fin
                                                                                                              (2 : ℕ)),
                                                                                                      (↑(List.prod
                                                                                                              (List.map
                                                                                                                δM
                                                                                                                (Finset.toList
                                                                                                                  Finset.univ))) :
                                                                                                          Matrix
                                                                                                            (Fin
                                                                                                              (2 : ℕ))
                                                                                                            (Fin
                                                                                                              (2 : ℕ))
                                                                                                            ℤ)
                                                                                                        (1 :
                                                                                                          Fin (2 : ℕ))
                                                                                                        (1 :
                                                                                                          Fin
                                                                                                            (2 : ℕ))] =
                                                                                                (1 : ℤ)),
                                                                                            -(starRingEnd ℂ : ℂ → ℂ)
                                                                                                    (↑(List.prod
                                                                                                            (List.map δM
                                                                                                              (Finset.toList
                                                                                                                Finset.univ)) •
                                                                                                          UpperHalfPlane.I) :
                                                                                                      ℂ) =
                                                                                                (↑((have this :
                                                                                                        Matrix.SpecialLinearGroup
                                                                                                          (Fin (2 : ℕ))
                                                                                                          ℤ :=
                                                                                                        ⟨!![(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ)),
                                                                                                              -(↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ));
                                                                                                            -(↑(List.prod
                                                                                                                        (List.map
                                                                                                                          δM
                                                                                                                          (Finset.toList
                                                                                                                            Finset.univ))) :
                                                                                                                    Matrix
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      (Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                      ℤ)
                                                                                                                  (1 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                  (0 :
                                                                                                                    Fin
                                                                                                                      (2 :
                                                                                                                        ℕ)),
                                                                                                              (↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))],
                                                                                                          pf_4⟩;
                                                                                                      this) •
                                                                                                      UpperHalfPlane.I) :
                                                                                                  ℂ) →
                                                                                              (starRingEnd ℂ : ℂ → ℂ)
                                                                                                    (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                      f
                                                                                                      (List.prod
                                                                                                        (List.map δM
                                                                                                          (Finset.toList
                                                                                                            Finset.univ)))) =
                                                                                                  OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                    f
                                                                                                    (have this :
                                                                                                      Matrix.SpecialLinearGroup
                                                                                                        (Fin (2 : ℕ))
                                                                                                        ℤ :=
                                                                                                      ⟨!![(↑(List.prod
                                                                                                                    (List.map
                                                                                                                      δM
                                                                                                                      (Finset.toList
                                                                                                                        Finset.univ))) :
                                                                                                                Matrix
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ)
                                                                                                              (0 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                              (0 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ)),
                                                                                                            -(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ));
                                                                                                          -(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ)),
                                                                                                            (↑(List.prod
                                                                                                                    (List.map
                                                                                                                      δM
                                                                                                                      (Finset.toList
                                                                                                                        Finset.univ))) :
                                                                                                                Matrix
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ)
                                                                                                              (1 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                              (1 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))],
                                                                                                        pf_4⟩;
                                                                                                    this) →
                                                                                                (have this :
                                                                                                      Matrix.SpecialLinearGroup
                                                                                                        (Fin (2 : ℕ))
                                                                                                        ℤ :=
                                                                                                      ⟨!![(↑(List.prod
                                                                                                                    (List.map
                                                                                                                      δM
                                                                                                                      (Finset.toList
                                                                                                                        Finset.univ))) :
                                                                                                                Matrix
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ)
                                                                                                              (0 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                              (0 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ)),
                                                                                                            -(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ));
                                                                                                          -(↑(List.prod
                                                                                                                      (List.map
                                                                                                                        δM
                                                                                                                        (Finset.toList
                                                                                                                          Finset.univ))) :
                                                                                                                  Matrix
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ)
                                                                                                                (1 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                (0 :
                                                                                                                  Fin
                                                                                                                    (2 :
                                                                                                                      ℕ)),
                                                                                                            (↑(List.prod
                                                                                                                    (List.map
                                                                                                                      δM
                                                                                                                      (Finset.toList
                                                                                                                        Finset.univ))) :
                                                                                                                Matrix
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ)
                                                                                                              (1 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))
                                                                                                              (1 :
                                                                                                                Fin
                                                                                                                  (2 :
                                                                                                                    ℕ))],
                                                                                                        pf_4⟩;
                                                                                                    this) ∈
                                                                                                    CongruenceSubgroup.Gamma1
                                                                                                      (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                                        f) →
                                                                                                  OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                          f
                                                                                                          (List.prod
                                                                                                            (List.map δM
                                                                                                              (Finset.toList
                                                                                                                Finset.univ))) +
                                                                                                        OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                          f
                                                                                                          (have this :
                                                                                                            Matrix.SpecialLinearGroup
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ :=
                                                                                                            ⟨!![(↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ)),
                                                                                                                  -(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ));
                                                                                                                -(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ)),
                                                                                                                  (↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))],
                                                                                                              pf_4⟩;
                                                                                                          this) =
                                                                                                      OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                        f
                                                                                                        ((have this :
                                                                                                            Matrix.SpecialLinearGroup
                                                                                                              (Fin
                                                                                                                (2 : ℕ))
                                                                                                              ℤ :=
                                                                                                            ⟨!![(↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (0 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ)),
                                                                                                                  -(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ));
                                                                                                                -(↑(List.prod
                                                                                                                            (List.map
                                                                                                                              δM
                                                                                                                              (Finset.toList
                                                                                                                                Finset.univ))) :
                                                                                                                        Matrix
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          (Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                          ℤ)
                                                                                                                      (1 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                      (0 :
                                                                                                                        Fin
                                                                                                                          (2 :
                                                                                                                            ℕ)),
                                                                                                                  (↑(List.prod
                                                                                                                          (List.map
                                                                                                                            δM
                                                                                                                            (Finset.toList
                                                                                                                              Finset.univ))) :
                                                                                                                      Matrix
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        (Fin
                                                                                                                          (2 :
                                                                                                                            ℕ))
                                                                                                                        ℤ)
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))
                                                                                                                    (1 :
                                                                                                                      Fin
                                                                                                                        (2 :
                                                                                                                          ℕ))],
                                                                                                              pf_4⟩;
                                                                                                          this) *
                                                                                                          List.prod
                                                                                                            (List.map δM
                                                                                                              (Finset.toList
                                                                                                                Finset.univ))) →
                                                                                                    Complex.re
                                                                                                          (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                            f
                                                                                                            ((have
                                                                                                                this :
                                                                                                                Matrix.SpecialLinearGroup
                                                                                                                  (Fin
                                                                                                                    (2 :
                                                                                                                      ℕ))
                                                                                                                  ℤ :=
                                                                                                                ⟨!![(↑(List.prod
                                                                                                                              (List.map
                                                                                                                                δM
                                                                                                                                (Finset.toList
                                                                                                                                  Finset.univ))) :
                                                                                                                          Matrix
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            ℤ)
                                                                                                                        (0 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                        (0 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ)),
                                                                                                                      -(↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ));
                                                                                                                    -(↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ)),
                                                                                                                      (↑(List.prod
                                                                                                                              (List.map
                                                                                                                                δM
                                                                                                                                (Finset.toList
                                                                                                                                  Finset.univ))) :
                                                                                                                          Matrix
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            (Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                            ℤ)
                                                                                                                        (1 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))
                                                                                                                        (1 :
                                                                                                                          Fin
                                                                                                                            (2 :
                                                                                                                              ℕ))],
                                                                                                                  pf_4⟩;
                                                                                                              this) *
                                                                                                              List.prod
                                                                                                                (List.map
                                                                                                                  δM
                                                                                                                  (Finset.toList
                                                                                                                    Finset.univ)))) =
                                                                                                        (2 : ℝ) *
                                                                                                          (Complex.re
                                                                                                              (L
                                                                                                                (1 :
                                                                                                                  ℂ)) *
                                                                                                            Complex.re
                                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                                                  f pM -
                                                                                                                ((↑pM :
                                                                                                                    ℂ) +
                                                                                                                  (1 :
                                                                                                                    ℂ)))) →
                                                                                                      Complex.im
                                                                                                            (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                              f
                                                                                                              ((have
                                                                                                                  this :
                                                                                                                  Matrix.SpecialLinearGroup
                                                                                                                    (Fin
                                                                                                                      (2 :
                                                                                                                        ℕ))
                                                                                                                    ℤ :=
                                                                                                                  ⟨!![(↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (0 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ)),
                                                                                                                        -(↑(List.prod
                                                                                                                                  (List.map
                                                                                                                                    δM
                                                                                                                                    (Finset.toList
                                                                                                                                      Finset.univ))) :
                                                                                                                              Matrix
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                ℤ)
                                                                                                                            (0 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                            (1 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ));
                                                                                                                      -(↑(List.prod
                                                                                                                                  (List.map
                                                                                                                                    δM
                                                                                                                                    (Finset.toList
                                                                                                                                      Finset.univ))) :
                                                                                                                              Matrix
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                (Fin
                                                                                                                                  (2 :
                                                                                                                                    ℕ))
                                                                                                                                ℤ)
                                                                                                                            (1 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                            (0 :
                                                                                                                              Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ)),
                                                                                                                        (↑(List.prod
                                                                                                                                (List.map
                                                                                                                                  δM
                                                                                                                                  (Finset.toList
                                                                                                                                    Finset.univ))) :
                                                                                                                            Matrix
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              (Fin
                                                                                                                                (2 :
                                                                                                                                  ℕ))
                                                                                                                              ℤ)
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))
                                                                                                                          (1 :
                                                                                                                            Fin
                                                                                                                              (2 :
                                                                                                                                ℕ))],
                                                                                                                    pf_4⟩;
                                                                                                                this) *
                                                                                                                List.prod
                                                                                                                  (List.map
                                                                                                                    δM
                                                                                                                    (Finset.toList
                                                                                                                      Finset.univ)))) =
                                                                                                          (0 : ℝ) →
                                                                                                        ∀
                                                                                                          X ∈
                                                                                                            CongruenceSubgroup.Gamma1
                                                                                                              (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level
                                                                                                                f),
                                                                                                          Complex.re
                                                                                                                (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period
                                                                                                                  f X) =
                                                                                                              (2 : ℝ) *
                                                                                                                (Complex.re
                                                                                                                    (L
                                                                                                                      (1 :
                                                                                                                        ℂ)) *
                                                                                                                  Complex.re
                                                                                                                    (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.a
                                                                                                                        f
                                                                                                                        pM -
                                                                                                                      ((↑pM :
                                                                                                                          ℂ) +
                                                                                                                        (1 :
                                                                                                                          ℂ)))) →
                                                                                                            ∃ (qa1 : ℚ),
                                                                                                              Complex.re
                                                                                                                  ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol
                                                                                                                        X :
                                                                                                                      (UpperHalfPlane →
                                                                                                                          ℂ) →
                                                                                                                        ℂ)
                                                                                                                    (⇑(OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.form
                                                                                                                          f) :
                                                                                                                      UpperHalfPlane →
                                                                                                                        ℂ)) =
                                                                                                                (↑qa1 :
                                                                                                                    ℝ) *
                                                                                                                  ((2 :
                                                                                                                      ℝ) *
                                                                                                                    ∫ (x :
                                                                                                                      ℝ),
                                                                                                                      realPeriodIntegrand
                                                                                                                        (map
                                                                                                                          E
                                                                                                                          (NumberField.InfinitePlace.embedding_of_isReal
                                                                                                                            Rat.isReal_infinitePlace))
                                                                                                                        x) := by
  intros
  refine (by (try generalize_proofs at *); apply one_Q5_loop_real_period_rational_n <;> first | assumption | infer_instance)

set_option maxHeartbeats 1600000 in
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  -- OM179a (MSL CS13): anchor := anchor_of_witness ; the nonvanishing loop comes from the witness itself (one hole fewer)
  -- OM178a (MSL CS12): the comparison wall takes its live disjunct (Or.inr): ∃ δ ∈ Γ0, ∃ q : ℚ, Ω = q · Re sym δ f
  -- OM177a (MSL CS10): anchor := anchor_of_comparison ; the period wall is the vault's R0 shape (curve_period_rational_loop)
  -- OM176a (MSL CS8): the lattice scale c moved inside the lattice wall (∃ c : ℚ), so G5 is one Prop hole
  -- OM175a (MSL CS5): anchor loop := anchor_of_period_lattice (period lattice of the Gamma0 real loop symbols + one nonzero loop symbol)
  -- OM174a (loop tick 44): loop rationality reduced by re_ratio_rat to one anchor loop (?Q5_anchor_loop: a Gamma0 loop whose real symbol is a nonzero rational multiple of the real period)
  -- OM171a (Formalizer loop tick 27): OM168a carved by the Formalizer (carve_1, carve_2 x3, carve_5 x3; kernel 325 s -> 192 s), now the OM head
  -- OM168a (Formalizer loop tick 17): the loop anchor (gamma1 = X, Re{X} != 0 kernel-checked) at every anchor place; the anchor collapses to the loop's real-period rationality
  -- OM167b (base of OM168a): Newform.period_eq f hX1 (loop implicit), as the file calls it elsewhere
  -- OM167a (base of OM167b): real-period anchor at place 1 with gamma1 = the Gamma1 loop X: Re{X} != 0 from hlinkX (L(E,1) > 0, multiplier != 0); only the loop's real-period rationality stays open
  -- OM166a (base of OM167a): the good- and bad-prime goals named (refine in place of exact) so the Formalizer's lift can write them as standalone statements
  -- OM165a (base of OM166a): tM = q proved by the OM line's kernel-checked per-prime chain (closure + good/bad prime split): owed only v_p(tM) = 0 at good primes and the bad-prime identity
  -- OM164a (base of OM165a): the grafted rationality proof no longer reads the BSD formula: each real-period anchor (exists gamma in Gamma0(N), Re{gamma}_f != 0 and = qa*Omega, Eichler-Shimura) is its own named input
  -- OM163b (base of OM164a): hr0 bound to the rank-0 branch hypothesis hr0' so the grafted rationality proof elaborates
  -- OM163a (base of OM163b): rank-0 rationality filled by grafting the S line's own proof of exists t : Q, L(E,1) = t*Omega (hlink + Galois descent, 159k chars, hole-free)
  -- OM162c (base of OM163a): refine in place of exact so the rationality and t = q holes become named goals
  -- OM162b (base of OM162c): rank-0 split written as a term (Exists.elim + congrArg) so both holes sit in term position
  -- OM162a (base of OM162b): rank-0 value L(E,1) = q*Omega split into rationality (exists tM : Q) and the rational identity tM = q
  -- OM161b (base of OM162a): rank-0 regulator = 1 grafted from the OM line's kernel-checked proof (torsion quotient rank 0, det of empty matrix); rank-0 value via refine
  -- OM161a (base of OM161b, on the S5_125a head = 1 hole): the hoisted BSD formula split by rank: rank 0 (Reg = 1, L^(0)/0! = L(1)) -> L(E,1) = q*Omega; rank >= 1 -> its own hole
  -- S5_124b: anchor copies + p-adic hole derived from the hoisted BSD formula at rank 0 (period scale u lifted to a lemma)
  -- S5_122c (period chain, imports for GaloisTheory/EichlerTheory/conj_eichler grafted onto the OM rationality hole): Q2a_rank0_manin_rational filled from hlink + Galois descent; one anchor hole left
  -- OM155a (thinkbigger step 30): honest split - the rank-0 site needs only Manin rationality (exists cL : Q, L(E,1) = cL * Omega); the BSD formula lives only at t = q
  -- OM153c (base of OM155): bad-prime branch by simp after ring_nf
  -- OM152a (base of OM153): the rank-0 Manin existential gets its own hole name (it shared Q2a with 7 sites of 3 different types)
  -- OM151a (thinkbigger step 28 repair): the split as a term-level if-then-else so the good-prime branch is no longer swallowed by a one-line bullet
  -- OM150a (thinkbigger step 28 idea 1): per-prime identity split at p | #Sha*Tam*#tors; off that set the BSD side vanishes term by term (padicValNat.eq_zero_of_not_dvd)
  -- OM149a (jspace step 27, the omega goal argued): from c.num*R.den = R.num*c.den and coprimality (Rat.reduced) num | num both ways, dens cancel, positive nums agree
  -- OM148a (jspace step 27 top shot, sign thesis): c > 0 from L(E,1) > 0 (hvpos at rank 0) and Omega > 0, then the factorization closure
  -- OM147a (jspace step 27 idea 1): c = R by unique factorization of the cross products c.num*R.den and R.num*c.den
  -- OM145a (base of OM147): per-prime split with its side conditions proved: #Sha != 0, Tamagawa != 0 (from R > 0), #tors^2 != 0
  -- OM144a (base of OM145a): per-prime goal written out: v_p(R) split by padicValRat.div/mul/pow (the OM125 bad-prime split), then ring_nf
  -- OM143a (base of OM144a): capsule split into Manin rationality c and the prime-by-prime valuation identity c = R
  -- OM136a (base of OM143): rank-0 capsule restated on the true BSD ratio R (q there was shadowed by a_pM), shared hole name
  -- OM135a (base of OM136): default place of Q rewritten to Rat.infinitePlace (Unique.eq_default) before dif_pos
  -- OM134b (impossible step 19 avenue 2, base of OM135): rank-0 witness cL = q * u, period E rewritten by one simp only set
  -- OM130a (thinkbigger step 16 idea 1): rank-0 p-adic route read straight off the ONE capsule (t = q by cancelling Omega) - no bad primes left
  -- OM129a (jspace 1): ONE capsule for every rank - rank-0 formula filed under the positive-rank formula's name
  -- OM128e (thinkbigger step 14 idea 5): torsion-prime case given v_p(#Sha * prod c_p) = v_p(#Sha) + v_p(prod c_p), tested by linarith over Q
  -- OM128d (thinkbigger step 14 idea 4): both merges together - the whole proof asks for exactly TWO statements
  -- OM128a (thinkbigger step 14 idea 1): the three rank-0 BSD formula copies share ONE hole name
  -- OM127d (kbk rapid r1, shot into p | #tors): p <= #tors and v_p(#tors) >= 1 in context, then test whether the identity is linear in them
  -- OM127c (kbk rapid r1): bad-prime parts moved to natural valuations (padicValRat.of_nat) of #Sha, prod c_p, #tors
  -- OM127b (kbk rapid r1): at bad primes not dividing #tors, v_p(#tors) = 0 removes the torsion term
  -- OM127a (kbk rapid r1): padicValRat.pow takes the rational explicitly (q : ℚ) {k}, no nonzero hypothesis
  -- OM126e (idea 5): hR is already 0 < q after rw [hRdef]; the ← hqdef rewrite dropped
  -- OM126d (thinkbigger step 12 idea 4): Tamagawa nonzero via q = 0 contradicting R > 0 (R and q share one body)
  -- OM126a (thinkbigger step 12 idea 1): split nonzeros from hShaPos, htors and R > 0 (Tamagawa factor), then ring
  -- OM125c (kbk process r1): Fact (Nat.Prime p) supplied by Fact.mk hp before the padicValRat split
  -- OM125b (shot into the bad primes): v_p(q) = v_p(#Sha) + v_p(prod c_p) - 2 v_p(#tors) by padicValRat.div/mul/pow
  -- OM125a (shot into the rank-0 formula): per prime, v_p(t) = v_p(q) = 0 off the finite set dividing num/den of t and q; bad primes = the finite residue
  -- OM124h (thinkbigger step 10 idea 8): positive-rank ratio supplied as q too - every capsule is now the BSD formula itself
  -- OM124g (thinkbigger step 10 idea 7): positive-rank p-adic legs derived: t = q from L^(r)(E,1)/r! = q Omega Reg by cancelling Omega Reg > 0
  -- OM124f (thinkbigger step 10 idea 6): t = q derived from L(E,1) = q Omega by cancelling Omega > 0 - rank 0 is ONE statement
  -- OM124e (thinkbigger step 10 idea 5): the L-value ratio supplied as q = #Sha prod c_p / #tors^2 itself - rank 0 hole = the BSD formula L(E,1) = q Omega
  -- OM124d (thinkbigger step 10 idea 4): after push_cast the goal is S + S = 2 (S Y / (Y Y) Y), Y = q0 - (p+1) nonzero, field_simp; ring
  -- OM124b (thinkbigger step 10 idea 2): push_cast the goal into real casts first, then the free-variable identity
  -- OM123a (jspace idea 1): link algebra proved once for free variables (S a b), field_simp; ring, then instantiated
  -- OM122e: multiplier X generalized to an atom (hXd), closed by linear_combination (-2S)(X X⁻¹ = 1) + (-2S X⁻¹)(hXd)
  -- OM122d: S * 2 = 2 S X⁻¹ (q0 - p - 1) closed by linear_combination (-2 S) * (X * X⁻¹ = 1) on the generalized S
  -- OM122c (thinkbigger step 8 idea 3): link algebra with the symbol sum generalized to S before field_simp
  -- OM122b (thinkbigger step 8): via the link, the rank-0 lattice capsule IS L(E,1)/Omega in Q - no lattice, no loop left in the hole
  -- OM121e: link algebra by explicit factoring S*2*(X*X⁻¹) and mul_inv_cancel₀ on the nonzero multiplier
  -- OM121d: link closer: Function.comp unfolded, field_simp told q0 - p - 1 is nonzero
  -- OM121c: link finished: period(Delta) = sum of Gamma1 symbols (period_eq + hlist), multiplier q0 - p - 1 nonzero, field_simp
  -- OM121b (jspace, shot into the hole): Re period(real loop) = 2 L(E,1) (a_p - p - 1), via conjugation, hL1 and rational a_p
  -- OM121a (jspace, shot into the hole): the real loop period is REAL (im = period Delta + conj(period Delta) has im 0), hole stated in C
  -- OM120e (jspace idea 9): rank-0 p-adic capsule sharpened to the value itself, t = q (L(E,1)/Omega = Sha * prod c_p / tors^2)
  -- OM120c (jspace idea 7): the factor 2 absorbed into c, capsule = Re period(one real loop) = c * Omega with c in Q
  -- OM120b (jspace idea 6): eps Delta eps in Gamma1(N); cocycle folds the two loops into ONE real loop period(eps Delta eps * Delta)
  -- OM120a (jspace idea 5): conj(period Delta) = period(eps Delta eps), so Re period Delta = (period Delta + period eps Delta eps)/2: a real two-loop period
  -- OM119d (jspace idea 4): both Mobius actions rewritten by coe_specialLinearGroup_apply BEFORE i is unfolded, then componentwise
  -- OM119b (jspace idea 2): reflection by Complex.ext componentwise, Mobius action unfolded per component
  -- OM118f: both sides of the reflection unfolded (reflected matrix action, Matrix.of entries), then ring
  -- OM118e: Mobius real part: normSq(-cI+d) = c^2+d^2 = normSq(cI+d), expanded by normSq_apply then ring
  -- OM118d: reflection element typed by `show SpecialLinearGroup from` so its upper-half-plane action resolves
  -- OM118c (thinkbigger step 6): reflection -conj(Delta i) = (eps Delta eps) i, so Re period(Delta) is half a loop period
  -- OM118b (thinkbigger step 6): on the one loop, conj(period) = eichler(-conj(Delta i)) - eichler(i) for the real newform (f.bar = f)
  -- OM118a (thinkbigger step 6): one-loop nil case closed: symbol 1 f = 0 from Global.pow_period at n = 0
  -- OM117b (thinkbigger step 6): one-loop collapse with Finset.sum_map_toList, twists removed
  -- OM115c (impossible step 5): one-loop collapse, subgroup K explicit, membership by rw [← hi]
  -- OM114a (thinkbigger step 4): one-loop collapse, list membership typed so the Prop elimination goes through
  -- OM113a (kbk process r1): one-loop collapse with the true invariance witness Modular.invAt and explicit list membership
  -- OM112a: one-loop collapse repaired (List.rec motive, SpecialLinearGroup spelled out)
  -- OM111a (thinkbigger step 2): one-loop collapse: Gamma1 cocycle (Global.mul_period) folds the Manin sum to the period of ONE loop
  -- OM110a (solve step 1): Gamma1(N) symbols rewritten as newform periods via OAI Newform.period_eq; capsule = period lattice vs Omega
  -- OM109b (winner): the integral itself nonzero (right factor of Omega = 2 * integral)
  -- OM109a (winner): h1's proof closed in parentheses so the cast step runs after it
  -- OM108b: nonzero multiplier proof without the redundant ring, field_simp with both nonzero facts
  -- OM107b: the rational multiplier q - p - 1 shown nonzero, field_simp given both nonzero facts
  -- OM107a: capsule reduced to the Gamma1(N)-period statement Re(sum of symbols) = c * Omega with c in Q
  -- OM106a: the Manin multiplier made rational (q - p - 1 from hQ) and pulled out of the real part
  -- OM105a: Twists.Symbols olean is not built on the box, so its import is dropped; the inputs it needs are built here
  -- OM104a (thinkbigger, OAI's Manin-Drinfeld symbol_span brought into reach of the rationality capsule): Manin-Drinfeld inputs: rational newform coefficients (hQ) and L(E,1) = Re of the Gamma1(N) symbol expression (hL1 by rw)
  -- OM103a: symbol_S f = (sum of Gamma1(N) symbols)/(a_p - p - 1), and L(E,1) rewritten into it
  -- OM102a (kbk rapid r1 refire): multiplier nonzero: a_p = p+1 cast to the reals contradicts |a_p| < p+1
  -- OM101a: manin lives in namespace Transport
  -- OM100a: header gains MixedTate.Modular.Detection so OAI's manin is in scope
  -- OM99a (kbk rapid r1, OAI's Manin trick wired into the rationality capsule): Manin-Drinfeld relation (a_p - (p+1)) * symbol_S f = sum of Gamma1(N) symbols, from OAI's manin at a prime p = 1 mod N (Dirichlet)
  -- OM98b (thinkbigger): a_p bound and p+1-a_2 != 0 above the ratio obtain; term-position hole, one name per copy
  -- OM97e (jspace): Manin-Drinfeld a_p bound: bridge as in a, then p + 1 - a_p != 0 derived at p = 2
  -- OM95a: Manin-Drinfeld opened: for every prime p, |a_p| < p + 1 (local bound |a_p| <= #k_v = p), so p + 1 - a_p kills the cusp difference
  -- OM94d (thinkbigger refire): lattice capsule rebuilt as the pure ratio L(E,1)/Omega = r in Q, with cE = den r and m = num r
  -- OM94a (thinkbigger, the lattice capsule down to the Manin-Drinfeld ratio alone): Omega_real != 0 from the file's own realPeriod_pos (integrable integrand, Delta != 0)
  -- OM93b: bullet removed so the non-zero branch receives the Omega != 0 step
  -- OM93a (kbk process r1, every hole copy closed together per graph/hole_copies.py): zero case of the lattice split closed by simp [h0], in all three copies at once
  -- OM92p: lattice capsule split: L(E,1) = 0 closed with m = 0; nonzero case needs Omega_real != 0 then the Manin-Drinfeld ratio
  -- OM92n: real lattice step: cE = 1 and the modular symbol replaced by L(E,1) through the vault period_link
  -- OM92m: the closed twelve_dvd proof placed in all three copies of the chain
  -- OM92k (thinkbigger refire): hgen applied; the goal's own existential unified first-order via exists_isMinimal _ _
  -- OM92i (thinkbigger refire): same hgen, applied with apply then exact
  -- OM91i (jspace refire): the two Algebra Q instances on the completion identified: convert h2 using 4, Subsingleton.elim
  -- OM91a (jspace, eight closers fired at once for the last line of twelve_dvd): twelve_dvd last exact: convert using 2, then Delta of the integral-model identity by simpa
  -- OM90f: final exact with K and the height-one prime given explicitly
  -- OM90e (thinkbigger refire): integral model by simp only [hW', baseChange, map_Δ]
  -- OM90a (thinkbigger, the first Frontier Formalizer capsule closed whole: n004 with no hole): twelve_dvd last goal: beta-reduce then destructure the integral model
  -- OM89d (kbk rapid r1 refire): nonnegative exponent: the minimal model is integral, so v(Delta_min) <= 1 (obtain the integral model)
  -- OM89a (kbk rapid r1, aim: twelve_dvd closed so n004 has no hole left): den term matched through hmul at the integer cast of den; closed by ring
  -- OM88e: hmul written out: n = q^k m, m a unit in O_v (padicIntEquiv), max ideal = span{q} (q irreducible), multiplicity_pow_self_of_prime
  -- OM88d (thinkbigger refire): multiplicities of the completed maximal ideal matched with p-adic valuations of num and den
  -- OM88c (thinkbigger): the bridge down to ideal multiplicities (intValuation_eq_exp_neg_multiplicity, log_exp)
  -- OM87a (impossible, miracle = CLEAN: every capsule attacked in one volley): twelve_dvd: primality of absNorm p supplied by the new helper FullBSDQ.ffAbsNormPrime
  -- OM86d: bridge split over num/den (padicValRat.div, map_div0, WithZero.log_div)
  -- OM86a (thinkbigger, the whole n004 capsule aimed at closure: twelve_dvd through the valuation bridge): twelve_dvd: the twelve multiple peeled off; the bridge opened through the definition of the maximal-ideal valuation
  -- OM85a (kbk process r1 refire): 12 | v + (12 A + B) reduced to the valuation bridge v_p(Delta) + log v(Delta) = 0
  -- OM84d (kbk process r1): twelve_dvd side proof: Delta of the base change by simpa through baseChange and map_Δ; then toNat of the nonnegative log
  -- OM83c: twelve_dvd: log of u^-12 * Delta splits as 12 log u + log Delta (WithZero.log_mul, log_pow)
  -- OM83b: twelve_dvd opened: the minimal model is a variable change of the base change, so Delta_min = u^-12 Delta
  -- OM83a: cast_e_prod by map_finprod (Rat.castHom) with the support read off the ideal-level finite support
  -- OM82a (thinkbigger): generator by comap + map_symm; factorization by finprod_cond over primeFactors; supports by preimage
  -- OM80a (thinkbigger: the discriminant-scale leaf down to the integer factorization, at the top level): the conv block closed after its one rewrite, so the denominator clearing and the factorization run at the top level
  -- OM79f: the cleared identity typed: |num| = (prod p^v_p(Delta)) * den
  -- OM79e: div_eq_iff applied by refine (unification up to defeq) instead of rw
  -- OM79d: after field_simp the goal is |num| / den = prod p^v_p; clear den (div_eq_iff): |num| = prod p^v_p * den
  -- OM79b: clear the denominator by field_simp
  -- OM78a: finite support of p^e_p over Q: it lies in {p^e != 1}, which is the bad-prime set hfin (prime ideal: p^e = 1 forces e = 0)
  -- OM78e: factorization of Delta: |num| = (prod_p p^v_p(Delta)) * den (clear the denominator, den != 0)
  -- OM78d: the v_p(Delta) support reuses the kernel-proved finiteness (primes dividing Delta.num * Delta.den)
  -- OM78c: support of p^(v_p - e_p) lies in {e_p != 0} u {v_p(Delta) != 0}; off both the factor is p^0 = 1
  -- OM78b: h beta-reduced (simp only [] at h) before rewriting the ideal power to 1
  -- OM78a: speaks at the open support goal of the merge, not past it
  -- OM77a: |Delta| = |num| / den: the rational factorization the prime product has to equal (Rat.num_div_den, abs_div)
  -- OM77a (thinkbigger: the whole discriminant-scale identity down to prime factorization in one file)
  -- OM76a: absNorm p != 0 because p is not bot (Ideal.absNorm_eq_zero_iff, p.ne_bot); then p^(v-e) * p^e = p^v (zpow_add0, sub_add_cancel)
  -- OM75b: the same merge with the two finite supports as explicit arguments, then the exponents add (zpow_add0)
  -- OM74a: both products as casts of rationals; the identity becomes |Delta| = prod p^(v-e) * prod p^e over Q
  -- (fired through graph/om_variants.py, the one-call variant tool)
  -- OM72i: the 12th power arrives as the cast (12 : N) -> Z; Nat.cast_ofNat first, then ediv_mul_cancel
  -- OM70i: 12 | v_p(Delta) - e_p at every prime (the model-change law Delta(C.W) = u^-12 Delta(W)), so
  --        (v - e)/12 * 12 = v - e (Int.ediv_mul_cancel) and the identity is |Delta| = prod p^(v-e) * prod p^e
  -- OM70h: (p^k)^12 = p^(k*12) (zpow_mul), so the identity reads |Delta| = prod p^(12k_p) * prod p^e_p
  -- OM70g: p | num (or den) puts num*den in the prime ideal: absNorm p is in p (Ideal.absNorm_mem), mem_of_dvd
  -- OM70f: the finiteness term carries its set type, so the union keeps the {v_p(Delta) != 0} membership
  -- OM70e: v_p(Delta) != 0 only where p divides Delta.num * Delta.den: those are the factors of one nonzero ideal
  -- OM70d: p^e = 1 for a prime ideal forces e = 0 (p^e <= p < top), then the factor is p^0 = 1
  -- OM70c: off the support both exponents vanish; the factor is p^0 = 1 by simp [hno.1, hno.2]
  -- OM70b: support of p^k_p lies in {e_p != 0} u {v_p(Delta) != 0}: off both, k_p = (0 - 0)/12 = 0
  -- OM70a (thinkbigger: every capsule moved in one shot, not one rewrite)
  -- OM70a: all three p-adic capsules reduced to their main-conjecture legs (Lp = t), the real lattice opened, and
  --        u^12 distributed over the primes forward (finprod_pow, finite support of k_p as its own statement)
  -- OM68g: ideas a + f together (the RHS cast collapsed; the real-period capsule opened to its integral)
  -- OM67c: clear the denominator: |Delta| = u^12 * prod_p p^e_p (the product is positive)
  -- OM67b: u > 0: finprod_induction over positive factors p^k (p != 0 since the prime is not bot)
  -- OM67b: thinkbigger re-aim - close the whole discriminant-scale capsule, not one positivity side condition
  -- OM67a: u = prod_p p^((v_p(Delta) - e_p)/12): the minimal model at p is C_p . W with Delta(C_p . W) = u_p^-12 Delta(W)
  --        (variableChange_Δ), so v_p(Delta) - e_p = 12 v_p(u_p) and |Delta| / prod p^e_p = u^12
  -- OM66e: hfin typed (only the three bad-prime copies), cast moved through the product by HasFiniteMulSupport.fun_comp
  -- OM66e: local_twelfth_primes is now |Delta| / prod_p (absNorm p)^e_p = u^12 over the reals (next: variableChange_Δ)
  -- OM66b: the N->R cast moves inside the product over primes using the bad-prime finiteness (map_finprod castRingHom, HasFiniteMulSupport.fun_comp)
  -- OM64n: the residual goal is instAlgebraAdicCompletion = DivisionRing.toRatAlgebra; Algebra Q structures are a Subsingleton
  -- OM64m: the two minimal-model choices differ only through the Algebra Q instance on the completion (Subsingleton): congr!
  -- OM64l: the convert leftover (choice . W).Delta = (C0 . W).Delta closed by rfl / hC0
  -- OM64k: C0 introduced by set (not generalize), so the minimal-model choice in the goal and in hM is the same C0
  -- OM64j: heartbeat budget raised for the whole theorem (the discriminant-unit argument tripped whnf at 200000)
  -- OM64j: Delta is a unit of the completion's integers at every good prime (integral model + v(num) = 1 + isUnit_iff_valued_eq_one)
  -- OM64g: (NumberField.RingOfIntegers ℚ) parenthesized as the explicit R
  -- OM64d: explicit (R K v) for mem_adicCompletionIntegers; unit from adicCompletionIntegers.isUnit_iff_valued_eq_one (probe logs/ProbeUnit.out)
  -- OM64a: delta unit: integral model's Delta, v(Delta.num)=1, v(den)<=1 and v(Delta)<=1 force v(Delta)=1
  -- OM63b: local twelfth power opened: absNorm(p^e) = absNorm(p)^e (map_pow), so the ratio is |Delta| / prod p^e_p
  -- (kbk process r1: fired through om_fire.sh, which now prints the ready KERNEL line of the last file)
  -- OM63a: denominators are v-units at a good prime: den in v would put v over Delta.num * prod dens (Dvd.intro, mem_of_dvd)
  -- OM62e: the two Algebra Q structures on the completion agree on q: both are ring maps from Q (eq_ratCast),
  --        the completion's own one is the WithVal form (algebraMap_adicCompletion)
  -- OM62c: helper ffValCompletion by convert e using 2 (the two Algebra Q instances on the completion agree by subsingleton congruence)
  -- OM62a: Frontier-Formalizer leaf 'coefficient v-integral at a good prime': completion valuation of a rational
  --        (FullBSDQ.ffValCompletion = valuedAdicCompletion_eq_valuation' at the algebraMap form)
  --        via a helper stated in the file's own instance context, then val(num)/val(den) <= 1
  -- OM59d: each coefficient a_i = num/den is v-integral: val(num) <= 1 (valuation_le_one) and val(den) = 1 at a good v
  -- OM59c: both good-prime statements together (unit discriminant + coefficient-wise integral model)
  -- OM58e: the field valuation enters through the hypothesis (rw [hMv] at hx), not the goal
  -- OM58d: 1 <= val(Delta_min) by hW1.symm.trans_le; log monotone from log 1 = 0 (WithZero.log_one, log_le_log)
  -- OM58c: Delta of the base change is the image of Delta(E) in the completion (map_Δ); the unit statement becomes
  --        one about the rational Delta(E) at a prime v not dividing its numerator or the coefficient denominators
  -- OM58b: convert for the valuation conversion (instance-tolerant)
  -- OM57i: the maximality step is beta-reduced by simp only [inv_smul_smul, one_smul] (rw cannot see under the lambda)
  -- OM57h: Z^m0 spelled WithZero (Multiplicative ℤ) (the notation is scoped)
  -- OM57g: maximality of the minimal discriminant valuation: W is v-integral, so val(Delta_W) <= val(Delta_min)
  --        (IsMinimal.val_Delta_maximal at j = C0^-1); val(Delta_W) = 1 at a good prime, so log val(Delta_min) >= 0
  -- OM57f: minimal model unfolded to C0 . W (Mathlib: exists_isMinimal); val_Delta_maximal then gives
  --        val(Delta_W) <= val(Delta_min) for the v-integral model W with unit discriminant
  -- OM57e: at v not dividing Delta.num * dens the model is v-integral with unit discriminant, so the minimal model's
  --        discriminant is a v-unit: e_v = toNat(-log val Delta_min) = 0 <-> 0 <= log val Delta_min
  -- OM57d: bad primes finite: e_v != 0 only where v divides Delta.num * (denominators of a1..a6); those are the factors
  --        of one nonzero ideal (Ideal.finite_factors)
  -- OM57c: norm_self as in disc_factor_pos; finiteness of the bad primes left as its own statement inside map_finprod
  -- OM57b: twelfth power opened: norm over Q is the identity; |Delta_min| = prod over primes of p^e_p (absNorm of the
  --        finprod), so |Delta|/|Delta_min| = prod p^(v_p(Delta) - e_p) and each exponent is 12 k_p (change of model)
  -- OM57a: minimal scale: |Delta|/|Delta_min| = u^12 with u a positive rational, so its 12th root is u
  --        (Real.pow_rpow_inv_natCast); u = prod p^k_p with v_p(Delta) - v_p(Delta_min) = 12 k_p
  -- OM56c: split n004: the prefactor (|Delta|/|Delta_min|)^(1/12) is a positive rational u (change of model to the
  --        minimal one), and c_E * Re{0,i inf}_f = m * Omega_R; then c = u * c_E
  -- OM56a: n004 opened: Omega_E over Q = (|Delta|/|Delta_min|)^(1/12) * real period of E/R (one real place, rw route)
  -- the pullback c_E * Re{0,i inf}_f = m * Omega_E is then a statement about the real period integral of E/R alone
  -- OM55e: twist e1 = rw [h1, Rat.cast_def]; field_simp (no reassociation)
  -- OM55c: both Formalizer compositions together: every remaining hole is a Formalizer capsule
  -- (p-adic: lem:cmp + prop:mc; twist pairs: prop:tht / lem:gz + lem:twistmd; Manin: lem:pullback)
  -- OM54d: nested `by` parenthesized so it does not swallow the rest of the line
  -- OM54c: the Manin ratio is now an in-kernel argument: pullback lattice relation + L(E,1) != 0 at rank 0
  -- OM54c: capsule n007 proved from capsule n004 (pullback: c_E * Re{0,i inf}_f = m * Omega_E, m an integer) and rank 0:
  --        Re{0,i inf}_f = L(E,1) > 0 by period_link, so m != 0 and c = c_E / m
  -- OM54b: the ported coefficient-match block opens its namespaces absolutely (it sits inside namespace FullBSDQ here)
  -- OM54a: rank-0 Hecke step = the vault's period_link (L(E,1) = symbol_S f for the modularity newform, every E/Q);
  --        Manin step = Frontier Formalizer capsule n007; the whole OM Hecke chain collapses to these two lines
  -- OM53e: Manin step without rewriting the period: c^-1 * period = Omega_f  <->  period = c * Omega_f (c != 0), which is capsule n007
  -- OM53d: Manin's ratio from the Frontier Formalizer's lattice-comparison capsule n007 (formalizer/lattice-reduced,
  --        0 residual obligations): Re{0,i inf}_f = r Omega_E with r a nonzero rational; c, c != 0 and the period
  --        equation are its witness and its two halves
  classical
  -- OM52j: Atlas.coeff_mul takes the atlas explicitly
  -- OM52i: the m = 0 and n = 0 cases closed in parentheses so the main case keeps its own tactics
  -- OM52h: Euler-product terms are multiplicative on coprime m, n: term(mn) = a(mn)/(mn)^z = a(m)a(n)/(m^z n^z) (Atlas.coeff_mul)
  -- OM52g: the Atlas coefficient at 1 is 1 for every atlas (Atlas.coeff_one: coeff 1 = empty Euler product = 1)
  -- OM52d: OM52a refine + OM52b f 1 = 1 + OM52c period by uniqueness of limits, joined
  classical
  -- OM25f fired: unit discriminant read through dif_pos
  -- (kbk process r1: gated timed om_fire.sh; OM24c = shot at the unit-discriminant goal)
  -- OM25f: unit_disc via dif_pos on valuation_Δ_aux (no instance search); OM25e: integer relation by linear_combination; OM25d: cast repair; OM25b: Manin-Drinfeld form: n*L(1) = m*Omega from L(1)/Omega_f in Q and Omega_f/Omega_E in Q; OM24c: unit_disc argued: v(Delta(j.W)) = v(u^-1)^12 * v(Delta W); OM24a: good reduction from minimality: a unit-discriminant integral model forces v(Delta_min)=1
  -- OM23a: trace match argued: L(q) = coeff 1 of local series = a_q of the good local polynomial = q+1-#E'(F_q)
  -- OM22a: A, B written as explicit integers (no .num/.den=1 step), cast identity route a
  -- OM21b: disc of the constructed short model = -78732*1728*Δ*u^12 != 0, integrality route b
  -- OM20a (step 10 shot at the model goal): C constructed from E's c4, c6
  -- OM20a: short model C = (-27 c4 u^4, -54 c6 u^6) built from E, u = ((E : WeierstrassCurve ℚ).c₄.den : ℤ) * (E : WeierstrassCurve ℚ).c₆.den
  -- OM19a idea 1: good prime chosen for the model C (OAI eventually_good), ℤ→ℂ trace cast
  -- OM19a (/thinkbigger step 10): model C first, good prime for C from OAI Curve.eventually_good, then Hasse
  -- OM18 (/jspace step 9): OAI modularity assembly with Chebotarev, Good, Weighted, Tate, Pair, Weak from built proofs
  -- OM18: + Weighted, TateCurveTheory, PairTheory, WeakTheorem from OAI's built proofs
  -- OM17c: modularity assembly + GoodProof.assemblyStepGood with FiniteInput
  -- OM16c idea 3: Chebotarev FrobeniusDensity chain alone, the three theories named
  -- OM16c: Chebotarev chain isolated, theories named
  -- OM16 (/thinkbigger step 8): modularity of E through OAI's own built assembly, inputs named
  -- OM16: modularity wired from built OAI: FrobeniusDensity (Chebotarev), GoodTheory, PairTheory, WeakTheorem<-Outlier; named: Packets, GLq.Theory, DelTwo, OutlierTheorem
  -- OM14: modularity via OAI GalEC.assemblyStepComplete (built), its three inputs named until ZetaAndCurvePeriods lands
  -- OM13c: both twist transfers (rank 1 and rank >= 2) in one whole proof
  -- OM13c (/jspace 12-22): twist transfer at rank1/rank_ge2 - rational leading ratio of L from L·L_D and the rank-0 twist L_D(1)
  -- OM12c: idea 2b's own shot (the Hasse positivity n = p+1-a_p > 0, h2 parenthesised)
  -- OM12b (h2's `by` parenthesised so nlinarith runs in hn's block); OM12 (/solve 12-22 step 6): Manin's n = #E(F_p) > 0 via Hasse, before the modularity line
  -- OM12: + #E(F_p) = p+1-a_p > 0 from OAI's Hasse bound (tr^2 <= 4p, p >= 2)
  -- OM11b /impossible shot at the rank-0 goal itself (Manin's Hecke trick, written out; hgood's `by` parenthesised)
  -- OM11: rank 0 by Manin's Hecke trick - good prime p > |num Δ| (proved), E's newform f (OAI modularity), n = #E(F_p) = p+1-a_p >= 1, (T_p-(p+1)){0,i∞} = closed Γ₀(N) loops
  -- OM10 impossible step: every rank's rationality hole is now one integer relation n·value = m·Ω·Reg (rank 0: Reg = 1)
  -- OM10 (/solve 12-22 step 5 impossible): ranks 1 and >=2 ratio rational reduced to the integer relation n*value = m*Omega*Reg (the form Gross-Zagier / height pairings output)
  -- OM9b: OM9 + the inner Exists.elim ascribed + hn0's `by` parenthesised (the kernel's two in-attempt errors)
  -- OM9 (/solve 12-22 step 4): rank-0 rationality reduced to the Manin-Drinfeld modular-symbol torsion relation n·L(E,1) = m·Ω
  -- ((0) - (∞) is torsion in J₀(N); the modular parametrization sends it to a torsion point; t = m/n is then algebra)
  -- OM8 (/solve 12-22 step 4): 0 < t argued at every rank: t·Ω·Reg = L^(r)(1)/r! = Re c > 0 with Ω > 0, Reg > 0
  -- OM7 (/solve 12-22 step 4): every rank's t = q is now 0 < t + the p-part at every prime p (literature form);
  -- Q4aProof.rat_eq_of_pos_padic banked above; set R + hRpos (Tamagawa product > 0) moved ahead of hq
  -- kbk process round 1 (12-22): fired through the race-retry om_fire.sh after fire_gate NESTED-HOLE check
  -- OM6C refine form; OM6A (/solve 12-22): OM5 + RS59a rank-0 Reg = 1 -> Manin rational . p-parts; OM5 (/solve 12-22 step 2): 1 kernel error = the 6 frontier goals (rank 0 | 1 | >=2: ratio rational, p-parts)
  -- RS34e IMPOSSIBLE route 5: the leading formula c = R·Ω·Reg as ONE statement; q := R, p-part by rfl
  -- RS32a: good reduction wired with W, K, H read off the goal (finite_E0_quotient _ _ (fun P => Iff.rfl))
  -- RS27g JSPACE 7: combine 2 + 3 + 6 (every tangent-case ingredient in one file)
  -- RS26b (refire, scope restored) THINK BIGGER idea 2: third point on the tangent from the primitive integral chord (third_on_tangent_of_chord)
  -- RS25c idea 3: + third chord point on the integral chord (dot3_chord_primitive) carried in the tangent branch
  -- RS24b (refire: projective scope opened for ≈): + the integral chord carries the negated primitive sum (dot3_chord_primitive, identity in sympy)
  -- RS24a: tangent case of VII.2.1 packaged in nonsingular_third_of_tangent; the reduced sum on the cubic
  -- (wPoly_of_addXYZ_eq_smul) and nonzero (unit coordinate) are proved; open: third point on the tangent
  -- RS22a: chord point nonzero, nonsingularity over K read off P and Q (one-line blocks)
  -- RS19b: primitive factorisation over the DVR, nonempty step repaired
  -- RS19a: the chord point's primitive part exists over the DVR (proved), chord point nonzero named
  -- RS18a: RS16a with kernel receipts for every new local lemma
  -- RS16a: tangent case K-side via the chord point's primitive part (visible hole), convert closer
  -- RS15c: tangent case over K_v closed by the chord point's primitive part
  -- RS14a: tangent case split off before the witness is chosen; no false hole remains
  -- RS13a: K-equivalence of primitive integral representatives descends to the residue field
  -- RS11a: literature-form frontier; the two Algebra ℚ K_v instances agree (Subsingleton)
  -- RS10c: literature-form frontier; local addition closed through congr (instances are subsingletons)
  -- RS9c: literature-form frontier, local addition rewritten with the generic lemmas directly
  -- RS8b: literature-form frontier; local addition via the K-witness with the integral model passed explicitly
  -- RS7b: frontier in literature form, local addition by the K-equivalence witness
  -- RS5g: rank-0 formula reduced to its real part (imaginary part closed by pow_two)
  -- RS5f: imaginary part of the rank-0 formula closed directly
  -- RS5e: rank-0 formula on the reals (imaginary part closed), positive rank on OpenAI's points
  -- RS5d: rank-0 formula on the reals + positive-rank formula on OpenAI's points + K_v coordinate step
  -- RS4a: the Q4a coordinate step over K_v now reduces to equivalence reflection only
  -- step 29 r1: Tamagawa algebra inside the proof, gradient under negation
  -- step 26: one twist-decoupling mechanism at every positive rank
  -- step 25 round 1: Q2a pinned to the leading-term formula
  -- step 24: rank one with the regulator cancelled by the index identity
  -- step 23: leading coefficients as cofactor values, L''(1) = 2g(1)
  -- step 22: rank-0 ratio as a real number
  -- step 22: rank-2 classical inputs from the analytic order library
  -- step 21: rank 2 through the twisted second-derivative decoupling
  -- step 20: L(E,1) real, the quotient real, the imaginary half closed
  -- step 20: L(E,1) real by the identity theorem on the reflected L-function
  -- step 19: L(E,1) split into its real value and its vanishing imaginary part
  -- step 19 /impossible: every wall fired as a whole-proof route
  -- step 18: E₀ negation lemma in the projective namespace
  -- step 18: E₀ negation from the generic lemma E0_neg_mem
  -- step 18 refire: model coefficients through instance uniqueness
  -- step 18: Tamagawa finiteness taken as a whole local theorem: E₀ a subgroup (O, −, +)
  -- step 17: the rank-0 goal reduced to the period ratio, Ω ≠ 0 checked
  -- step 17 r1: baseChange = map, coefficient by coefficient
  -- step 17 r1: negY through reduction by convert
  -- step 17 r1: E₀ closed under negation, negY commutes with reduction
  -- step 17: speaking at the rank-0 goal
  -- step 17 r1: every hole visible to the kernel (lint clean)
  -- step 17: rank 0 regulator is the empty determinant
  -- step 17 round 1 refire: 403 seam by congr! to instances
  -- step 17 round 1: classical layer, every seam closed; only the four frontier inputs remain
  -- step 16: Tamagawa finiteness written as mathematics (cosets of E₀), not renamed
  -- T46a: rank-2 call site chains hr2 (OpenAI's points are Fin 2)
  -- T45a: gram_change_of_basis proved (torsion-blind pairing, P = M·Q mod tors, Gram(P) = M G Mᵀ, det M ≠ 0 from independence)
  -- T44a: gram_det_nonneg proved (Gram symmetric; x^T G x >= 0 by rounding K x; PosSemidef.det_nonneg)
  -- T43a: any-rank Gram lemma placed above the rank-1 lemma's docstring
  -- T42a: one any-rank Gram lemma (assembly proved; (A) change of basis, (B) PSD named) wired at r2 and r3
  -- T41a: tangent case as refine so the kernel names it (exact ?h hid it)
  -- T40a: apply add_map_of_reflect at the Q4a hole (rw comp_apply + key)
  -- T39a: generic add_map_of_reflect (any ring map); Q4a reduction closed in the chord and doubling cases, tangent case named
  -- T36a: c*dot3 from h1 by linear_combination (rw [← h1] hit every 0)
  -- T35a: c*dot3 by unfolding l = c*grad; grad_Z = x^3/z by clearing z and Y = lam X, X = kappa Z
  -- T34a: case-split elims in the right order; shiftVec_inv specialised at (-a) in case (b)
  -- T33a: p'xq' = 0 => pxq = 0 with derived components (c0 = e0, c2 = e2 - a e0 - b e1)
  -- T32a: Or-shaped hypotheses + v1 = lam*v0 by cancelling l'1 (no inverse atoms)
  -- T31a: tower-qualified rank-1 lemma; torsion -> IsOfFinAddOrder via mem_torsion_iff + zsmul
  -- T30a (post-winner): dead h0 stub removed, shiftVec_inv at (-a), Gram_index_sq_r1 wired (master fill (torsion_int rewrite))
  -- W1w (step 31 winner): wGrad_map casts f 3 = 3 via map_ofNat
  -- S4 (step 30): every positive rank's leading identity on OpenAI's RADCOM points
  -- S1b (step 30 refire): AnalyticAt at the point 1
  -- S1 (step 30 thinkbigger): rank 1 leading identity re-aimed onto OpenAI's RADCOM points
  -- R3 (step 29 r1c): cross-product elimination as nine explicit cases with derived minors
  -- R1c (step 29 r1 refire): first-alternatives on their own lines
  -- R1 (step 29 kbk rapid r1): negation keeps the gradient nonzero (a1, a3 corrections derived)
  -- Q1 (step 28 /thinkbigger): master's Gemini v2 algebra section (cross/dot, eq_smul_ne, Bezout core) inside the spine
  -- P14 (step 27 /jspace): P3 + P12 + P11
  -- N4 (step 26 /thinkbigger): ranks 1 and >= 3 by one twist-decoupling mechanism
  -- M1 (step 25 kbk process r1): Q2a = the explicit leading-term formula; q = R recovered by cancellation
  -- L4 (step 24): torsion has rank 0, so the quotient has rank 1
  -- L2 (step 24 /thinkbigger): L1 + quotient rank one from rank one
  -- K13 (step 23): + R1 rank-one pairing block only
  -- K11 (step 23): trailing simp closes the first derivative
  -- K10 (step 23): second derivative by HasDerivAt + convert
  -- K5 (step 23 /jspace): K1 + K3 + K4: every rank's leading coefficient as a cofactor value
  -- J1 (step 22): rank-0 ratio moved into ℝ using L(E,1) real
  -- H3 (step 22 /thinkbigger): H1 + H2
  -- I9 (step 21 r1 refire): R2 twist decoupling wired into rank exactly 2
  -- I8 (step 21 kbk rapid r1): rank 0 re-cut to rationality alone; L(E,1) real kept as a proved fact
  -- X4 (step 20): imaginary part of the rational BSD quotient is 0 (ratCast_im)
  -- X1 (step 20 /thinkbigger): L(E,1) is real, by reflection + identity theorem
  -- I7 (step 19): rank-0 value split into real part (BSD value) and imaginary part (= 0)
  -- I6 (step 19): I1 + I3 + I5 together
  -- I1 (step 19 /impossible): finite index from compact group + open E0 (quotient_finite_of_isOpen)
  -- T6 (step 18): lemma inside namespace Projective so W⁄K is the projective base change
  -- T5 (step 18): negation closure proved once, generically in W (no spelling seam)
  -- T4 (step 18): model coefficients matched through the ℚ-algebra instance (Subsingleton)
  -- T3 (step 18 /thinkbigger): T1 + E0 closed under addition: chord-tangent witness, point equation by add_point
  -- Z14 (step 17): Ω ≠ 0 in the rank-0 block; goal is the ratio L(E,1)/Ω ∈ ℚ
  -- Z13: curve equality baseChange = map closed by ext
  -- Z12: negY by convert map_negY, instance seams by Subsingleton
  -- Z11a: heartbeat budget for the negation defeq
  -- Z10 (step 17 process r1): Y5 spine + E0 subgroup (O, negation via map_negY) + M8b cut at rank 2
  -- Y5 (step 17 r1): M8a argued: c = L(E,1) ≠ 0, then the modular symbol {0,∞}
  -- Y4c (step 17 r1): M8a hole made visible (have, not obtain)
  -- Y4b (step 17 r1 third fire): rank-0 regulator = 1, M8a = L(E,1)/Ω rational
  -- Y3a (step 17 kbk process r1 refire): 403 seam route
  -- Y2 (step 17 kbk process r1): seam instance goal by uniqueness of the ℚ-algebra
  -- Y1 (step 17 kbk process r1): 397 seam + Q3b2a + Q3e2 filled via shot.py
  -- X (step 16 /thinkbigger): Q4a proved from compact group + open subgroup E0
  -- step 15: the classical layer of strong BSD over ℚ, complete, in one file
  -- W1 (step 15 /jspace): U2 + helper order fixed: classical layer complete
  -- step 14 /thinkbigger: whole Tower closure in one pass
  -- U2 (step 14): closure + e'_6 closed by uniqueness of the ℚ-algebra structure
  -- R5 fire (step 13): Ω_ℝ integrability with all its Tower helpers present
  -- step 13 /kbk rapid r1 (R5: + Tower helpers rpow_neg_half_of_neg, three_prod_bound, intervalIntegrable_rsub_rpow)
  -- R4 (step 13 r1): Tower realPeriodIntegrand_integrable + 3 helpers restored; height-set finiteness via naiveHeight_eq_mw
  -- R3b (step 12): + S21's final-assembly fix (all_goals norm_num)
  -- R1: Tower heights restored (mwNaiveHeight = logHeight₁ of x)
  -- R3: heights + Q3c2a + Reg > 0 from Tower regulator_ne_zero
  -- S23: Tower port with the ℚ-algebra instance gap closed (convert / congr! by subsingleton)
  -- S22: the Obligation Master's NEXT_candidate — Jared's Tower ports fill M7a/b/c, M5a, Q3g2
  -- step 10 /thinkbigger: the whole frontier in one file
  -- S20 (step 10): S19 + N1 + N2 + M5 + M7 + M8 consolidated: every closure of steps 5-7 in one whole proof
  -- S19: consolidated — Q3g1 closed (J1+J3), Q3b via identity theorem (J2+K2+J5), Q3e via limit (J8), Q2 split (T2+K3+J7)
  -- J1: Q3g1 proved: |N(Δ)| = |Δ| ≠ 0 (elliptic) and absNorm(𝔇_min) ≠ 0 (𝔇_min ≠ ⊥)
  -- S18b: best whole file — Ω > 0 reduced by `refine` to its two named inputs; abscissa to the coefficient bound
  -- S17r: Q3c1a1 proved: 𝓞_ℚ/v is finite (v ≠ ⊥, 𝓞_ℚ free of finite rank over ℤ) and TauCeti's
  --   residueFieldEquivAdicCompletionIntegers carries it to the completion's residue field
  -- S16r: L := OpenAI's ENTIRE Hasse–Weil L-function (RADCOM.main), not an arbitrary continuation:
  --   an arbitrary continuation can be changed at an isolated point, which would falsify Q3a/Q3b/Q3d.
  -- S15c: Q3c1a proved: a finite residue field of characteristic p has p^n elements (FiniteField.card)
  -- S15a: Mordell–Weil is TauCeti's fg_point_of_numberField (TauCeti ported to OpenAI's Mathlib pin, 3 patches)
  -- S15b: repairs S14r_fullBSD_Q.lean:161:16 (typeclass instance problem is stuck): ring and index explicit
  -- S14: Q3c1 (a₁ = 1) proved: the L-function is an Euler product of multiplicative local factors
  -- S13: Q3c proved from the L-series limit a₁ (Mathlib LSeries.tendsto_atTop), not assumed
  -- ① ② order = rank: OpenAI's kernel-checked weak BSD over ℚ
  obtain ⟨⟨L, hLf, -⟩, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance
  have hL : HasMeromorphicContinuation E L :=
    ⟨fun z => (hLf.1.analyticAt z).meromorphicAt, OAI.NumberTheory.BSD.lSeries_eq E hLf⟩
  have hord : meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
    obtain ⟨a, ha, hr⟩ := hrank L hLf
    change Module.rank ℤ E.Point = (a : Cardinal) at hr
    have hf := Module.finrank_eq_of_rank_eq hr
    rw [(hLf.1.analyticAt 1).meromorphicOrderAt_eq, ha, ENat.map_natCast, hf]
    rfl
  -- ③ Sha finite: OpenAI's kernel-checked finiteness over ℚ
  have hSha : Finite E.tateShafarevich := WeierstrassCurve.Affine.Rat.finite_tateShafarevich E
  refine ⟨L, hL, hord, hSha, ?_⟩
  -- ④ leading coefficient, stated on c := the trailing coefficient itself (never on the value L 1)
  haveI : Finite (AddCommGroup.torsion E.Point) := by
    haveI : Module.Finite ℤ (AddCommGroup.torsion E.Point) :=
      Module.Finite.of_injective (AddSubgroup.subtype _).toIntLinearMap Subtype.val_injective
    apply Module.finite_of_fg_torsion
    intro x
    obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((AddCommGroup.mem_torsion _).mp x.2)
    exact ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩,
      by ext; simpa [natCast_zsmul] using hx⟩
  have htors : 0 < Nat.card (AddCommGroup.torsion E.Point) := Nat.card_pos
  have hShaPos : 0 < Nat.card E.tateShafarevich := Nat.card_pos
  -- ROUTE Q (every rank at once): c = q·Ω·Reg with q ∈ ℚ, and v_p(q) = v_p(|Sha|·∏c_p/|E_tors|²) ∀ p
  -- RS2a: the exact leading formula c = R·Ω·Reg (every rank at once) already gives the rational q
  -- RS6b: the frontier in the literature's own form: c/(Ω·Reg) ∈ ℚ at every rank ...
  set R : ℚ := (Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct : ℚ) /
    (Nat.card (AddCommGroup.torsion E.Point) : ℚ) ^ 2 with hRdef
  have hRpos : 0 < R := by
    have htam : 0 < E.toProjective.tamagawaProduct := by
      -- Q4: a finprod of naturals is positive when every factor is (infinite support gives 1);
      -- each factor is Nat.card of the set of E₀-translates, nonempty and finite
      -- (E(K_v)/E₀(K_v) is the finite component group of the Néron model).
      have key : ∀ {ι : Type} (f : ι → ℕ), (∀ i, 0 < f i) → 0 < ∏ᶠ i, f i := by
        intro ι f hf
        by_cases hs : (Function.mulSupport f).Finite
        · rw [finprod_eq_prod f hs]
          exact Finset.prod_pos fun i _ => hf i
        · rw [finprod_of_infinite_mulSupport hs]
          exact Nat.one_pos
      unfold WeierstrassCurve.Projective.tamagawaProduct
      apply key
      intro v
      unfold WeierstrassCurve.Projective.tamagawaNumber
      apply Nat.card_pos_iff.mpr
      refine ⟨(Set.range_nonempty _).to_subtype, (finite_translates_of_set _ ⟨AddSubgroup.mk (AddSubmonoid.mk (AddSubsemigroup.mk _
          (fun {P Q} hP hQ => by
            obtain ⟨q1, h1, n1⟩ := hP
            obtain ⟨q2, h2, n2⟩ := hQ
            -- P + Q = [add(q1, q2)]: the chord-tangent formula over 𝒪_v; its reduction is the sum of
            -- the reductions on the smooth locus of the reduced cubic (Silverman VII.2.1)
            open scoped WeierstrassCurve.Projective in
            by_cases htan : ((IsLocalRing.residue _) ∘ q1) ≈ ((IsLocalRing.residue _) ∘ q2) ∧ ¬ (((algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) ∘ q1) ≈ ((algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) ∘ q2))
            · -- tangent case: distinct over K_v, equal mod π. The sum's primitive representative
              -- (π-rescaled third chord point) reduces to the k-sum (Silverman VII.2.1)
              have hprim : ∃ (d : (v.adicCompletionIntegers ℚ)) (w : Fin 3 → (v.adicCompletionIntegers ℚ)), d ≠ 0 ∧ (∃ i, IsUnit (w i)) ∧
                  WeierstrassCurve.Projective.addXYZ (W' := WeierstrassCurve.integralModel (v.adicCompletionIntegers ℚ)
                (WeierstrassCurve.minimal (v.adicCompletionIntegers ℚ)
                  (WeierstrassCurve.Projective.baseChange E.toProjective (v.adicCompletion ℚ)))) q1 q2 = d • w :=
                Q4aProof.exists_primitive_factor _
                  (Q4aProof.addXYZ_ne_zero_of_map _ (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) q1 q2 (by have hP := P.nonsingular; rw [h1] at hP; convert (WeierstrassCurve.Projective.nonsingularLift_iff _).mp hP using 2 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip) (by have hQ := Q.nonsingular; rw [h2] at hQ; convert (WeierstrassCurve.Projective.nonsingularLift_iff _).mp hQ using 2 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip) htan.2)
              obtain ⟨d, w, hd0, hwp, hdw⟩ := hprim
              refine ⟨w, ?_, ?_⟩
              · rw [WeierstrassCurve.Projective.Point.add_point, h1, h2, WeierstrassCurve.Projective.addMap_eq]
                apply Quotient.sound
                have key := Q4aProof.add_eq_smul_of_not_equiv _ (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) (FaithfulSMul.algebraMap_injective _ _)
                  q1 q2 w d hd0 htan.2 hdw
                convert key using 1
                all_goals (try simp only [Function.comp_def])
                all_goals (try congr)
                all_goals first | exact Subsingleton.elim _ _ | skip
              · -- VII.2.1, tangent case: the reduced sum is on the reduced cubic, nonzero, and its negation
                -- (the third point) lies on the tangent at the common reduction of q1, q2
                have hwK := Q4aProof.wPoly_of_addXYZ_eq_smul _ (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))
                  (FaithfulSMul.algebraMap_injective _ _) q1 q2 w d hd0
                  (by have hP := P.nonsingular; rw [h1] at hP; convert (WeierstrassCurve.Projective.nonsingularLift_iff _).mp hP using 2 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip)
                  (by have hQ := Q.nonsingular; rw [h2] at hQ; convert (WeierstrassCurve.Projective.nonsingularLift_iff _).mp hQ using 2 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip)
                  htan.2 hdw
                -- the integral chord through q1, q2 carries the negated primitive sum (polynomial identity)
                have hchord := Q4aProof.dot3_chord_primitive _ q1 q2 w d hd0 hdw
                have hdres := Q4aProof.residue_d_eq_zero_of_tangent _ q1 q2 w d hwp hdw htan.1
                refine Q4aProof.nonsingular_third_of_tangent _ n1 n2 htan.1 ?_ ?_
                  (Q4aProof.third_on_tangent_of_chord _ q1 q2 w (by convert hchord using 3 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip) (Q4aProof.cross3_ne_zero_of_map _ (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) q1 q2 (by have hP := P.nonsingular; rw [h1] at hP; convert (WeierstrassCurve.Projective.nonsingularLift_iff _).mp hP using 2 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip) (by have hQ := Q.nonsingular; rw [h2] at hQ; convert (WeierstrassCurve.Projective.nonsingularLift_iff _).mp hQ using 2 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip) htan.2) (fun ℓ0 e he0 hℓ0 hce => Q4aProof.reduced_chord_is_tangent _ q1 q2 n1 (Q4aProof.wPoly_of_map_nonsingular _ (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) (FaithfulSMul.algebraMap_injective _ _) q1 (by have hP := P.nonsingular; rw [h1] at hP; convert (WeierstrassCurve.Projective.nonsingularLift_iff _).mp hP using 2 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip)) (Q4aProof.wPoly_of_map_nonsingular _ (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) (FaithfulSMul.algebraMap_injective _ _) q2 (by have hQ := Q.nonsingular; rw [h2] at hQ; convert (WeierstrassCurve.Projective.nonsingularLift_iff _).mp hQ using 2 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip)) htan.1 ℓ0 e he0 hℓ0 hce))
                · first
                    | (have hr := Q4aProof.wPoly_map_eq_zero _ (IsLocalRing.residue _) w hwK; convert hr using 2 <;> (try simp only [Function.comp_def]) <;> (try congr) <;> first | exact Subsingleton.elim _ _ | skip)
                    | exact Q4aProof.wPoly_map_eq_zero _ (IsLocalRing.residue _) w hwK
                    | (convert Q4aProof.wPoly_map_eq_zero _ (IsLocalRing.residue _) w hwK using 3 <;> first | exact Subsingleton.elim _ _ | rfl)
                    | (rw [Q4aProof.wPoly_map, hwK, map_zero])
                    | (rw [Q4aProof.wPoly_map]; convert congrArg (IsLocalRing.residue _) hwK using 2 <;> first | exact Subsingleton.elim _ _ | simp)
                · obtain ⟨i, hi⟩ := hwp
                  intro h0
                  have h1 : (IsLocalRing.residue _) (w i) = 0 := congrFun h0 i
                  exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h1) hi
            · open scoped WeierstrassCurve.Projective in
              refine ⟨(if ((algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) ∘ q1) ≈ ((algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) ∘ q2) then WeierstrassCurve.Projective.dblXYZ (W' := WeierstrassCurve.integralModel (v.adicCompletionIntegers ℚ)
                (WeierstrassCurve.minimal (v.adicCompletionIntegers ℚ)
                  (WeierstrassCurve.Projective.baseChange E.toProjective (v.adicCompletion ℚ)))) q1 else WeierstrassCurve.Projective.addXYZ (W' := WeierstrassCurve.integralModel (v.adicCompletionIntegers ℚ)
                (WeierstrassCurve.minimal (v.adicCompletionIntegers ℚ)
                  (WeierstrassCurve.Projective.baseChange E.toProjective (v.adicCompletion ℚ)))) q1 q2), ?_, ?_⟩
              · rw [WeierstrassCurve.Projective.Point.add_point, h1, h2, WeierstrassCurve.Projective.addMap_eq]
                congr 1; funext i
                rw [← Function.comp_apply (f := (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))), Q4aProof.add_map_by_equiv]
                simp only [Function.comp_def]
                congr
                all_goals first | exact Subsingleton.elim _ _ | skip
              · convert WeierstrassCurve.Projective.nonsingular_add n1 n2 using 2
                rw [← Function.comp_apply (f := (IsLocalRing.residue _)),
                  Q4aProof.add_map_by_equiv_second (h1 := fun hK => Q4aProof.equiv_map_of_field_equiv (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) (FaithfulSMul.algebraMap_injective _ _) (IsLocalRing.residue _) q1 q2
                    (Q4aProof.exists_isUnit_of_nonsingular_residue _ q1 n1)
                    (Q4aProof.exists_isUnit_of_nonsingular_residue _ q2 n2) hK) (h2 := fun hK hr => htan ⟨hr, hK⟩)]
                simp only [Function.comp_def]
                congr
                all_goals first | exact Subsingleton.elim _ _ | skip))
          (by
            refine ⟨![0, 1, 0], ?_, ?_⟩
            · have hm : (fun x => algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
                  ((![0, 1, 0] : Fin 3 → v.adicCompletionIntegers ℚ) x)) = ![0, 1, 0] := by
                funext i; fin_cases i <;> simp
              first
              | (rw [hm]; rfl)
              | (simp only [hm]; rfl)
              | (rw [hm]; simp [WeierstrassCurve.Projective.Point.point])
            · convert WeierstrassCurve.Projective.nonsingular_zero using 1
              all_goals first | infer_instance | (funext i; fin_cases i <;> simp)))
          (fun hP => WeierstrassCurve.Projective.E0_neg_mem' _ _ hP),
          rfl, (by refine Q4aProof.finite_E0_quotient _ _ (fun P => by first | exact Iff.rfl | exact ⟨fun h => h, fun h => h⟩) (fun _ => by haveI : Fact (Nat.Prime ↑(Rat.HeightOneSpectrum.primesEquiv v)) := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩; haveI : CompactSpace ↥(IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v) := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace; haveI : Finite (IsLocalRing.ResidueField ↥(IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v)) := (Finite.of_equiv (ZMod _) ((IsLocalRing.ResidueField.mapEquiv (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans PadicInt.residueField).symm.toEquiv); refine Q4aProof.finite_E0_quotient_bad3 (by first | (convert Valued.isOpen_integer (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) using 1; exact Subtype.range_coe) | (convert Valued.isOpen_integer (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v) using 1; ext x; simp) | refine ?Q4a_Zp_open) (by first | exact Topology.IsInducing.subtypeVal | refine ?Q4a_Zp_inducing) _ (by show WeierstrassCurve.IsElliptic (WeierstrassCurve.baseChange (WeierstrassCurve.integralModel _ _) _); rw [WeierstrassCurve.baseChange_integralModel_eq]; unfold WeierstrassCurve.minimal; rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]; refine ((Units.isUnit _).pow 12).mul ?_; simp only [WeierstrassCurve.Projective.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; exact ‹E.IsElliptic›.isUnit.map _) _ (Q4aProof.preimage_E0_open _ _)))⟩)⟩
    rw [hRdef]; positivity
  -- OM8: positivity facts hoisted from hqpos (they use only L and E), so every rank proves 0 < t
  have hnz : ∀ s : ℂ, 1 < s.re → L s ≠ 0 := fun s hs =>
    OAI.NumberTheory.RankCircuits.HW.Radial.nonzero
      ((OAI.NumberTheory.EllipticRank.arithmetic E inferInstance).2.2)
      ⟨hLf.2, fun _ => hLf.1.differentiableAt⟩ hs
  have hreal : ∀ σ : ℝ, 1 < σ → (L σ).im = 0 := by
    set M : ℂ → ℂ := fun s => starRingEnd ℂ (L (starRingEnd ℂ s)) with hMdef
    have hM : Differentiable ℂ M := fun z => by simpa [hMdef, Function.comp_def] using (hLf.1 (starRingEnd ℂ z)).conj_conj
    have hagree : ∀ s : ℂ, 3 / 2 < s.re → M s = L s := (by
      intro s hs
      have hs' : 3 / 2 < (starRingEnd ℂ s).re := by simpa using hs
      simp only [hMdef]
      rw [hL.2 _ hs', hL.2 _ hs]
      simp only [WeierstrassCurve.LSeries]
      exact (by
        rw [LSeries, LSeries, Complex.conj_tsum]
        congr 1; funext n
        simp only [LSeries.term]
        split_ifs with hn
        · simp
        · have harg : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_pos.ne
          rw [map_div₀, Complex.cpow_conj _ _ harg]
          simp [Function.comp_def, Complex.conj_conj, map_intCast]))
    have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : M =ᶠ[nhds (2 : ℂ)] L :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds (by norm_num)) fun s hs => hagree s hs
    have heq : Set.EqOn M L Set.univ :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hM.analyticAt z)
        (fun z _ => hLf.1.analyticAt z) isPreconnected_univ (Set.mem_univ 2) hev
    intro σ _
    have h1 := heq (Set.mem_univ (σ : ℂ))
    simp only [hMdef, Complex.conj_ofReal] at h1
    exact Complex.conj_eq_iff_im.mp h1
  have hbig : ∃ σ₀ : ℝ, 1 < σ₀ ∧ 0 < (L σ₀).re := by
    -- for real σ > 3/2, L σ = E.LSeries σ = LSeries a σ, and LSeries a σ → a 1 as σ → ∞
    have ha1 : (((↑) ∘ E.LFunction : ℕ → ℂ) 1) = 1 := by
      have hmul : (WeierstrassCurve.LFunction (E : WeierstrassCurve ℚ)).IsMultiplicative := by
        unfold WeierstrassCurve.LFunction
        refine ArithmeticFunction.isMultiplicative_eulerProduct (R := ℤ)
          (ι := IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) _
          fun p => ?_
        unfold WeierstrassCurve.localEulerFactor
        exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow (R := ℤ) _
          (by
            haveI : Finite (_root_.NumberField.RingOfIntegers ℚ ⧸ p.asIdeal) :=
              Ideal.finiteQuotientOfFreeOfNeBot p.asIdeal p.ne_bot
            haveI : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
              IsDedekindDomain.HeightOneSpectrum.finite_residueField_adicCompletionIntegers p
            letI := Fintype.ofFinite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
            obtain ⟨n, hp, hcard⟩ := FiniteField.card
              (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
              (ringChar (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)))
            rw [Nat.card_eq_fintype_card, hcard]
            exact ⟨_, n, hp.prime, n.pos, rfl⟩)
          _ (by
            -- localPowerSeries = invOfUnit (localPolynomial) 1, whose constant term is 1⁻¹ = 1
            unfold WeierstrassCurve.localPowerSeries
            rw [PowerSeries.constantCoeff_invOfUnit]
            simp)
      simp [Function.comp, hmul.map_one]
    have habs : LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction : ℕ → ℂ) < ⊤ := by
      -- |a_n| ≤ C n², so σ_a ≤ 3 < ⊤
      have hbound : ∃ C : ℝ, ∀ n ≠ 0, ‖((↑) ∘ E.LFunction : ℕ → ℂ) n‖ ≤ C * (n : ℝ) ^ (2 : ℝ) :=
        ⟨1, fun n _ => by
        have h := FullBSDTower.abs_LFunction_le_sq (E : WeierstrassCurve ℚ) n
        simpa [Function.comp, Complex.norm_intCast, Real.rpow_two] using h⟩
      obtain ⟨C, hC⟩ := hbound
      have h := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := 2) ⟨C, hC⟩
      exact lt_of_le_of_lt h (EReal.coe_lt_top _)
    have hlimit : Filter.Tendsto (fun σ : ℝ => E.LSeries σ) Filter.atTop (nhds 1) := by
      have h := LSeries.tendsto_atTop habs
      rw [ha1] at h
      exact h
    have hev := hlimit.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max N 2, by linarith [le_max_right N 2], ?_⟩
    have hb := hN (max N 2) (le_max_left _ _)
    rw [hL.2 _ (by simp only [Complex.ofReal_re]; linarith [le_max_right N 2])]
    rw [Complex.dist_eq] at hb
    have h2 := (Complex.abs_re_le_norm (E.LSeries ((max N 2 : ℝ) : ℂ) - 1)).trans hb.le
    have h3 := abs_le.mp h2
    simp only [Complex.sub_re, Complex.one_re] at h3
    linarith [h3.1]
  have hcontR : ContinuousOn (fun σ : ℝ => (L σ).re) (Set.Ioi 1) :=
    (Complex.continuous_re.comp (hLf.1.continuous.comp Complex.continuous_ofReal)).continuousOn
  have hposR : ∀ σ : ℝ, 1 < σ → 0 < (L σ).re := by
    obtain ⟨σ₀, hσ₀, hpos₀⟩ := hbig
    intro σ hσ
    by_contra hle
    push_neg at hle
    -- the whole real segment between σ and σ₀ lies in (1, ∞)
    have hsub : Set.uIcc σ σ₀ ⊆ Set.Ioi 1 := by
      intro x hx
      rcases Set.mem_uIcc.mp hx with h | h
      · exact lt_of_lt_of_le hσ h.1
      · exact lt_of_lt_of_le hσ₀ h.1
    -- a sign change between σ and σ₀ forces a real zero τ in (1, ∞)
    obtain ⟨τ, hτ, hτ0⟩ := isPreconnected_uIcc.intermediate_value Set.left_mem_uIcc
      Set.right_mem_uIcc (hcontR.mono hsub)
      (show (0 : ℝ) ∈ Set.Icc ((L σ).re) ((L σ₀).re) from ⟨hle, hpos₀.le⟩)
    exact hnz τ (by simpa using hsub hτ) (Complex.ext hτ0 (hreal τ (hsub hτ)))
  -- c is the limit of the positive reals L(σ)/(σ-1)^r, so c.re ≥ 0, c.im = 0, and c ≠ 0
  have hc_nonneg : 0 ≤ (meromorphicTrailingCoeffAt L 1).re := (by
    -- c = lim_{σ↓1} L(σ)/(σ-1)^r along reals, each value has re > 0, so re c ≥ 0
    have htend : Filter.Tendsto (fun σ : ℝ => (L σ / ((σ : ℂ) - 1) ^ Module.finrank ℤ E.Point).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (meromorphicTrailingCoeffAt L 1).re) :=
      (by
      have htC : Filter.Tendsto (fun s : ℂ => L s / (s - 1) ^ Module.finrank ℤ E.Point)
          (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (meromorphicTrailingCoeffAt L 1)) := by
        have h := (hL.1 1).tendsto_nhds_meromorphicTrailingCoeffAt
        rw [hord] at h
        convert h using 2 with s
        simp [div_eq_inv_mul, smul_eq_mul]
      have hR : Filter.Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
          (nhdsWithin (1 : ℂ) {1}ᶜ) := (by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with σ hσ
          simpa [Complex.ofReal_eq_one] using ne_of_gt (Set.mem_Ioi.mp hσ))
      exact (Complex.continuous_re.tendsto _).comp (htC.comp hR))
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (by
      have h1 : (1 : ℝ) < σ := Set.mem_Ioi.mp hσ
      have hLr : L σ = ((L σ).re : ℂ) := Complex.ext (by simp) (by simp [hreal σ h1])
      have hden : ((σ : ℂ) - 1) ^ Module.finrank ℤ E.Point =
          (((σ - 1) ^ Module.finrank ℤ E.Point : ℝ) : ℂ) := by push_cast; ring
      rw [hLr, hden, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_nonneg (hposR σ h1).le (pow_nonneg (by linarith) _)))
  have hc_ne : meromorphicTrailingCoeffAt L 1 ≠ 0 :=
    (hL.1 1).meromorphicTrailingCoeffAt_ne_zero (by rw [hord]; exact WithTop.coe_ne_top)
  have hc_im : (meromorphicTrailingCoeffAt L 1).im = 0 := (by
      have htC : Filter.Tendsto (fun s : ℂ => L s / (s - 1) ^ Module.finrank ℤ E.Point)
          (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (meromorphicTrailingCoeffAt L 1)) := by
        have h := (hL.1 1).tendsto_nhds_meromorphicTrailingCoeffAt
        rw [hord] at h
        convert h using 2 with s
        simp [div_eq_inv_mul, smul_eq_mul]
      have hR : Filter.Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
          (nhdsWithin (1 : ℂ) {1}ᶜ) := (by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with σ hσ
          simpa [Complex.ofReal_eq_one] using ne_of_gt (Set.mem_Ioi.mp hσ))
      have him := (Complex.continuous_im.tendsto _).comp (htC.comp hR)
      have hzero : Filter.Tendsto (fun σ : ℝ => (L σ / ((σ : ℂ) - 1) ^ Module.finrank ℤ E.Point).im)
          (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := (by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        have hσ' : 1 < σ := Set.mem_Ioi.mp hσ
        have hLσ : L σ = ((L σ).re : ℂ) := Complex.ext (by simp) (by simp [hreal σ hσ'])
        rw [hLσ]
        have hden : ((σ : ℂ) - 1) ^ Module.finrank ℤ E.Point =
            (((σ - 1) ^ Module.finrank ℤ E.Point : ℝ) : ℂ) := by push_cast; ring
        rw [hden, ← Complex.ofReal_div, Complex.ofReal_im])
      exact tendsto_nhds_unique him hzero)
  have hΩ : 0 < E.period := by
    -- Ω = (|N(Δ)|/N(𝔇_min))^(1/12) · ∏_{v | ∞} Ω_v, every factor positive
    unfold WeierstrassCurve.period
    refine mul_pos (Real.rpow_pos_of_pos (div_pos ?_ ?_) _)
      (Finset.prod_pos fun v _ => (by
        have hv : v.IsReal := Subsingleton.elim Rat.infinitePlace v ▸ Rat.isReal_infinitePlace
        rw [dif_pos hv]
        exact FullBSDTower.realPeriod_pos _ (FullBSDTower.realPeriodIntegrand_integrable _ (by
          rw [WeierstrassCurve.map_Δ]
          exact (map_ne_zero _).mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))))
    · apply abs_pos.mpr
      have hΔ : (E : WeierstrassCurve ℚ).Δ ≠ 0 := (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero
      simpa [Algebra.norm_self] using hΔ
    · have hne : (E : WeierstrassCurve ℚ).minimalDiscriminant ≠ ⊥ := (by
        unfold WeierstrassCurve.minimalDiscriminant
        refine finprod_induction (p := fun I => I ≠ ⊥) (by simp) ?_ ?_
        · intro a b ha hb h
          exact (Ideal.mul_eq_bot.mp h).elim ha hb
        · intro v h
          have hv : v.asIdeal ^ (E : WeierstrassCurve ℚ).minimalDiscriminantExponent v = 0 := by
            rwa [Ideal.zero_eq_bot]
          exact v.ne_bot (by simpa [Ideal.zero_eq_bot] using pow_eq_zero_iff'.mp hv |>.1))
      have h0 : Ideal.absNorm (E : WeierstrassCurve ℚ).minimalDiscriminant ≠ 0 :=
        fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast Nat.pos_of_ne_zero h0
  have hReg : 0 < Affine.Point.regulator E := by
    -- Reg = |det| ≥ 0, and Tower's regulator_ne_zero (Northcott + lattice argument) gives Reg ≠ 0
    have hne := FullBSDTower.regulator_ne_zero E
    have hnn : 0 ≤ Affine.Point.regulator E := by unfold Affine.Point.regulator; exact abs_nonneg _
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hcpos : 0 < (meromorphicTrailingCoeffAt L 1).re := by
    rcases hc_nonneg.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext h.symm hc_im) hc_ne
  -- OM8: the leading value is positive (c > 0 above, c = L^(r)(1)/r! by trailing_eq_iteratedDeriv)
  have hvpos : 0 < (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) := by
    have h := hcpos
    rw [Q4aProof.trailing_eq_iteratedDeriv L hLf.1 _ hord, Complex.div_natCast_re] at h
    exact h
  set q : ℚ := (Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct : ℚ) /
    (Nat.card (AddCommGroup.torsion E.Point) : ℚ) ^ 2 with hqdef
  have hq : meromorphicTrailingCoeffAt L 1 =
  -- OM180a (wave2 good-primes striker, installed): tM = q from the one value statement (L 1).re = q * period E; both per-prime walls (bad primes, good primes) are this one statement (two holes fewer, one new)
      (q : ℂ) * (E.period : ℂ) * (Affine.Point.regulator E : ℂ) := (by rw [Q4aProof.trailing_eq_iteratedDeriv L hLf.1 _ hord, Q4aProof.iteratedDeriv_real_of_LSeries hLf.1 (fun n => WeierstrassCurve.LFunction (E : WeierstrassCurve ℚ) n) (fun s hs => by rw [hL.2 s hs]; rfl) (Module.finrank ℤ E.Point)]; have hreal : (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) = (q : ℝ) * E.period * Affine.Point.regulator E := (have hHoist1 : ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) = (q : ℝ) * E.period * Affine.Point.regulator E := (if hr0' : Module.finrank ℤ E.Point = 0 then (by have hq0 : Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = 0 := (finrank_quotient_eq_of_le_torsion le_rfl).trans hr0'; have hreg1 : Affine.Point.regulator E = 1 := (by haveI : IsEmpty (Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))) := (by rw [hq0]; infer_instance); unfold Affine.Point.regulator; rw [Matrix.det_isEmpty, abs_one]); rw [hreg1, mul_one]; simp only [hr0', iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]; have hr0 : Module.finrank ℤ E.Point = 0 := hr0'; refine Exists.elim (((Exists.elim ((by obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled (E : WeierstrassCurve ℚ); obtain ⟨Ωf, r1, h1, r2, h2⟩ : ∃ Ωf : ℝ, ∃ r1 : ℚ, (L 1).re = (r1 : ℝ) * Ωf ∧ ∃ r2 : ℚ, Ωf = (r2 : ℝ) * E.period := ⟨(OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re, 1, (by rw [Rat.cast_one, one_mul, FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf]), (Classical.choose (show ∃ c : ℚ, c ≠ 0 ∧ E.period = (c : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) from by refine (fun hpb => ?_) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * E.period from by unfold WeierstrassCurve.period; rw [Fintype.prod_subsingleton _ Rat.infinitePlace, dif_pos Rat.isReal_infinitePlace]; refine (fun hu hl => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) ^ (1 / 12 : ℝ) = (u : ℝ) from by refine (fun h12 => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) = (u : ℝ) ^ 12 from by rw [Algebra.norm_self, MonoidHom.id_apply]; unfold WeierstrassCurve.minimalDiscriminant; have hfin : Function.HasFiniteMulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.asIdeal ^ WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v) := (Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {(((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((E : WeierstrassCurve ℚ).a₁.den * (E : WeierstrassCurve ℚ).a₂.den * (E : WeierstrassCurve ℚ).a₃.den * (E : WeierstrassCurve ℚ).a₄.den * (E : WeierstrassCurve ℚ).a₆.den : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by positivity))) (fun v hv => (carve_2 E hrank L hLf hL hord hSha this htors hShaPos hRpos hnz hreal hbig hcontR hposR hc_nonneg hc_ne hc_im hΩ hReg hcpos hvpos hRdef hqdef hr0' hq0 hreg1 hr0 f hf1 hfa v hv))); rw [map_finprod Ideal.absNorm hfin]; have hc := map_finprod (Nat.castRingHom ℝ) (hfin.fun_comp (map_one Ideal.absNorm)); simp only [Nat.coe_castRingHom] at hc; rw [hc]; simp only [map_pow]; refine ⟨(∏ᶠ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm p.asIdeal : ℚ) ^ ((padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ)) / 12))), (finprod_induction (fun x : ℚ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => zpow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)), ?_⟩; push_cast; rw [div_eq_iff (ne_of_gt (finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)))]; rw [← Rat.cast_pow, finprod_pow (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2]))]; simp only [← zpow_natCast, ← zpow_mul]; refine (fun h12 => ?_) (((fun p => by unfold WeierstrassCurve.minimalDiscriminantExponent; rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ]; rw [map_mul, map_pow, WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), WithZero.log_pow]; rw [Int.toNat_of_nonneg (by rw [neg_nonneg, ← WithZero.log_pow, ← WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), ← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, WithZero.log_le_iff_le_exp ((map_ne_zero _).mpr (by rw [WeierstrassCurve.variableChange_Δ]; exact mul_ne_zero (by simp) (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))), WithZero.exp_zero]; have hgen : ∀ (W0 : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (C : WeierstrassCurve.VariableChange (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), WeierstrassCurve.IsMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (C • W0) → (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))) (C • W0).Δ ≤ 1 := (fun W0 C hmin => by have hi := hmin.val_Δ_maximal.1; simp only [one_smul] at hi; obtain ⟨⟨W', hW'⟩⟩ := hi; have h2 := congrArg WeierstrassCurve.Δ hW'; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h2; rw [h2]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) W'.Δ); apply hgen; exact (WeierstrassCurve.exists_isMinimal _ _).choose_spec)]; rw [sub_neg_eq_add, add_left_comm, nsmul_eq_mul, Nat.cast_ofNat]; refine (Int.dvd_add_right (dvd_mul_right 12 _)).mpr ?_; convert dvd_zero (12 : ℤ) using 1; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; haveI : Fact (Nat.Prime (Ideal.absNorm p.asIdeal)) := ⟨FullBSDQ.ffAbsNormPrime p⟩; rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), map_div₀, map_div₀, WithZero.log_div (by simp [Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero]) (by simp [(WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz])]; simp only [map_intCast, map_natCast]; rw [← map_intCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), ← map_natCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), WithZero.log_exp, WithZero.log_exp, padicValRat.of_int, padicValRat.of_nat]; have hmul : ∀ n : ℤ, n ≠ 0 → (multiplicity (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal (Ideal.span {((n : ℤ) : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)}) : ℤ) = padicValInt (Ideal.absNorm p.asIdeal) n := (fun n hn => by rw [padicValInt, Nat.cast_inj, FullBSDQ.ffAbsNormEq p]; obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) (Rat.HeightOneSpectrum.primesEquiv p).2.one_lt.ne'; haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv p).2⟩; have hv : padicValNat ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) n.natAbs = k := (by rw [hnm, padicValNat.mul (pow_ne_zero _ (Rat.HeightOneSpectrum.primesEquiv p).2.ne_zero) (by rintro rfl; exact hm (dvd_zero _)), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]); have hirr : Irreducible (((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (MulEquiv.irreducible_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv.toMulEquiv).mp (by simpa using PadicInt.irreducible_p); have hmu : IsUnit (((m : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (isUnit_map_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv _).mp (by rw [map_natCast]; exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (Rat.HeightOneSpectrum.primesEquiv p).2).mpr hm))); have hmax : (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal = Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} := hirr.maximalIdeal_eq; have ha := (Int.associated_natAbs n).map (Int.castRingHom (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)); simp only [eq_intCast, Int.cast_natCast] at ha; have hspan : Ideal.span {((n : ℤ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} = (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal ^ k := (by rw [Ideal.span_singleton_eq_span_singleton.mpr ha, hnm, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, Ideal.span_singleton_eq_top.mpr hmu, Ideal.mul_top, hmax]); rw [hspan, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).ne_bot (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).isPrime) k, hv]); rw [hmul _ (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) = (((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℤ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) from (Int.cast_natCast _).symm, hmul _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), padicValInt.of_nat]; ring)) : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), (12 : ℤ) ∣ (padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ))); simp only [Nat.cast_ofNat, Int.ediv_mul_cancel (h12 _)]; rw [show (∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℝ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))) = ((∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ)) : ℚ) : ℝ) from (by have hQfin : (Function.mulSupport fun i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))).Finite := Set.Finite.subset hfin (fun v hv => (by rw [Function.mem_mulSupport] at hv ⊢; intro h1; apply hv; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v = 0 := (by by_contra hne; have htop : (⊤ : Ideal (NumberField.RingOfIntegers ℚ)) ≤ v.asIdeal := (by rw [← Ideal.one_eq_top, ← h1]; exact Ideal.pow_le_self hne); exact v.isPrime.ne_top (top_le_iff.mp htop)); rw [he]; simp)); rw [← Rat.coe_castHom, map_finprod (Rat.castHom ℝ) hQfin]; simp only [Rat.coe_castHom, Rat.cast_zpow, Rat.cast_natCast]), ← Rat.cast_mul, ← Rat.cast_abs, Rat.cast_inj]; rw [← finprod_mul_distrib (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2])) (Set.Finite.subset hfin (fun p hp => fun h => hp (by have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; simp only [] at h; rw [h, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he])))]; have hnz : ∀ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℕ) : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (fun h => i.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)); simp_rw [← zpow_add₀ (hnz _), sub_add_cancel]; (conv_lhs => rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ))]); rw [abs_div, Nat.abs_cast]; field_simp; exact FullBSDQ.ffProdFormula _ (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero); obtain ⟨u, hu0, hu⟩ := h12; refine ⟨u, hu0, ?_⟩; rw [hu, show (1 / 12 : ℝ) = ((12 : ℕ) : ℝ)⁻¹ by norm_num]; exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriod from by unfold WeierstrassCurve.realPeriod; have hΩ : (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) ≠ 0 := (FullBSDTower.realPeriod_pos _ (FullBSDTower.realPeriodIntegrand_integrable _ (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))).ne'; have hap : ∀ p : Nat.Primes, |(((E : WeierstrassCurve ℚ)).LFunction (p : ℕ) : ℝ)| < (p : ℝ) + 1 := (fun p => by have h1 := FullBSDTower.abs_local_ap_le (E : WeierstrassCurve ℚ) ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p); rw [FullBSDTower.residueField_card_symm p] at h1; have h3 := FullBSDTower.LFunction_prime_pow (E : WeierstrassCurve ℚ) p 1; simp only [pow_one] at h3; rw [h3]; linarith [h1]); have h2p : ((((2 : ℕ) : ℝ)) + 1 - (((E : WeierstrassCurve ℚ).LFunction 2 : ℤ) : ℝ)) ≠ 0 := (by have := hap ⟨2, Nat.prime_two⟩; have := abs_lt.mp this; simp only at this; linarith [this.2]); obtain ⟨pM, hpM, -, hmodM⟩ := Nat.exists_prime_gt_modEq_one 1 (show f.level ≠ 0 by have := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level_ge_five f; omega); obtain ⟨δM, hδM, hrelM⟩ := OAI.NumberTheory.Transcendence.MixedTate.Modular.Transport.manin (N := f.level) hpM (by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hmodM) ModularGroup.S; have hMD := hrelM f dvd_rfl; have hne : (f.a pM - ((pM : ℂ) + 1)) ≠ 0 := (by rw [hfa]; intro h0; have h1 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℂ) = (pM : ℂ) + 1 := sub_eq_zero.mp h0; have h2 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℝ) = (pM : ℝ) + 1 := (by exact_mod_cast h1); have h3 := abs_lt.mp (hap ⟨pM, hpM⟩); simp only at h3; linarith [h3.2]); have hsym : OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S f = (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1)) := (eq_div_iff hne).mpr (by rw [mul_comm]; exact hMD); have hQ : ∀ n, ∃ q : ℚ, f.a n = q := (fun n => ⟨(((E : WeierstrassCurve ℚ).LFunction n : ℤ) : ℚ), by rw [hfa]; push_cast; rfl⟩); have hL1 : (L 1).re = ((∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1))).re := (by rw [FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf, hsym]); obtain ⟨r, hr⟩ : ∃ r : ℚ, (L 1).re / (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) = (r : ℝ) := (by rw [hL1]; obtain ⟨q, hq⟩ := hQ pM; rw [hq, show ((q : ℂ) - ((pM : ℂ) + 1)) = (((q - (pM + 1) : ℚ) : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]; have hlist : ∀ l : List (Matrix.SpecialLinearGroup (Fin 2) ℤ), (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum := (fun l => List.rec (motive := fun l => (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum) (fun _ => by have h0 := f.global.pow_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (Subgroup.one_mem (CongruenceSubgroup.Gamma1 f.level)) 0; simpa [OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol] using h0) (fun g l ih h => by rw [List.prod_cons, f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (h g List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; simp [add_comm]) l); have hΔ : ((Finset.univ.toList.map δM).prod) ∈ CongruenceSubgroup.Gamma1 f.level := Subgroup.list_prod_mem (K := CongruenceSubgroup.Gamma1 f.level) (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)); haveI : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois.assembled; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory := OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assemblyStep; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.assemblyStep; have hbar : f.bar = f := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.a_injective (funext fun n => by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a]; obtain ⟨q, hq⟩ := hQ n; rw [hq]; exact map_ratCast _ q); have hconjE : ∀ z : ℂ, (starRingEnd ℂ) (f.eichler z) = f.bar.eichler (-(starRingEnd ℂ) z) := (fun z => by simp [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler, Complex.conj_tsum, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a, ← Complex.exp_conj, map_ofNat]); have hperconj : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = f.eichler (-(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) - f.eichler (UpperHalfPlane.I : ℂ) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period, map_sub, hconjE, hconjE, hbar]; congr 2; simp [Complex.ext_iff]); have hrefl : -(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = (((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) := (by rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]; apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, UpperHalfPlane.coe_specialLinearGroup_apply] <;> ring); have hconjP : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) := (by rw [hperconj, hrefl]; rfl); have hε : (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) ∈ CongruenceSubgroup.Gamma1 f.level := (by rw [CongruenceSubgroup.Gamma1_mem] at hΔ ⊢; simpa using hΔ); have hsum : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod)) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hε, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (Subgroup.mul_mem _ hε hΔ), f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) hε]); obtain ⟨c, hc3⟩ : ∃ c : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have hlink : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := (by rw [← hsum, Complex.add_re, ← hconjP, Complex.conj_re, hL1]; obtain ⟨q0, hq0⟩ := hQ pM; have hnz : (-1 + (q0 : ℝ) - (pM : ℝ)) ≠ 0 := (by intro h0; apply hne; rw [hq0]; have h1 : (q0 : ℂ) = (pM : ℂ) + 1 := (by exact_mod_cast (show (q0 : ℝ) = (pM : ℝ) + 1 by linarith)); rw [h1]; ring); rw [hq0]; simp [Complex.div_re, Complex.normSq_apply]; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList, Complex.re_sum]; simp only [Function.comp_apply]; generalize (∑ x, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM x) f).re) = S; have key : ∀ (S a b : ℝ), (-1 + a - b) ≠ 0 → S * 2 = S * a * (-1 + a - b)⁻¹ * 2 - S * b * (-1 + a - b)⁻¹ * 2 - S * (-1 + a - b)⁻¹ * 2 := (fun S a b h => by field_simp; ring); push_cast; have hY : ((q0 : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by intro h; apply hnz; linarith); field_simp; ring); have him : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).im = 0 := (by rw [← hsum, ← hconjP, Complex.add_im, Complex.conj_im, add_neg_cancel]); obtain ⟨c', hc'⟩ : ∃ c' : ℚ, (((OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re : ℝ) : ℂ) = ((c' : ℝ) : ℂ) * (((2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) : ℝ) : ℂ) := (by obtain ⟨cL, hcL⟩ : ∃ cL : ℚ, (L 1).re = (cL : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by obtain ⟨X, hX1, hlinkX⟩ : ∃ X ∈ CongruenceSubgroup.Gamma1 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := ⟨_, Subgroup.mul_mem _ hε hΔ, hlink⟩; obtain ⟨γ1, hγ1, h0, qa1, hre1⟩ : ∃ γ1 ∈ CongruenceSubgroup.Gamma0 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re ≠ 0 ∧ ∃ qa1 : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re = qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by refine ⟨X, CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1, ?_, (by (try generalize_proofs at *); apply one_Q5_loop_real_period_rational <;> first | assumption | infer_instance)⟩; rw [← OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1, hlinkX]; have hL1p : 0 < (L 1).re := (by have h := hvpos; rw [hr0] at h; simpa using h); obtain ⟨q1, hq1⟩ := hQ pM; have hm : (f.a pM - ((pM : ℂ) + 1)).re ≠ 0 := (by intro h0; apply hne; exact Complex.ext h0 (by simp [hq1])); exact mul_ne_zero two_ne_zero (mul_ne_zero hL1p.ne' hm)); obtain ⟨qr, hqr⟩ := FullBSDQ.S5Period.re_ratio_rat f _ hfa hf1 X γ1 (CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1) hγ1 h0; have hper : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol X f := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1; have hd : (q - ((pM : ℚ) + 1)) ≠ 0 := (fun h => hne (by rw [hq]; exact_mod_cast h)); have hd' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hd); have hre_a : (f.a pM - ((pM : ℂ) + 1)).re = (q : ℝ) - ((pM : ℝ) + 1) := (by rw [hq]; simp); have key : 2 * ((L 1).re * ((q : ℝ) - ((pM : ℝ) + 1))) = (qr : ℝ) * qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [← hre_a, ← hlinkX, hper, hqr, hre1]; ring); refine ⟨qr * qa1 / (2 * (q - ((pM : ℚ) + 1))), ?_⟩; rw [show (((qr * qa1 / (2 * (q - ((pM : ℚ) + 1))) : ℚ) : ℝ)) = (qr : ℝ) * qa1 / (2 * ((q : ℝ) - ((pM : ℝ) + 1))) by push_cast; ring, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hd')]; linear_combination key); obtain ⟨q1, hq1⟩ := hQ pM; refine ⟨2 * cL * (q1 - (pM + 1)), ?_⟩; rw [hlink, hcL, hq1]; push_cast; simp; ring); have hc'' : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = (c' : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by exact_mod_cast hc'); exact ⟨c' / 2, by rw [hc'']; push_cast; ring⟩); have hc2 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [hsum]; exact hc3); have hc1 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h3 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re := (by rw [← hconjP]; exact Complex.conj_re _); rw [Complex.add_re, h3] at hc2; linarith); have hc0 : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (δM i)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h1 := hc1; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList] at h1; rw [Finset.sum_congr rfl (fun i _ => OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i))]; simpa [Function.comp_def] using h1); have hc : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [Finset.sum_congr rfl (fun i _ => (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i)).symm)]; exact hc0); have hq0 : (q - (pM + 1) : ℚ) ≠ 0 := (by intro h0; apply hne; rw [hq]; have h1 : ((q - (pM + 1) : ℚ) : ℂ) = 0 := (by rw [h0]; push_cast; ring); push_cast at h1; exact h1); have hq0' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hq0); exact ⟨c / (q - (pM + 1)), by rw [hc]; push_cast; field_simp [hq0', hΩ, right_ne_zero_of_mul hΩ]⟩); refine ⟨(r.den : ℚ), by exact_mod_cast r.den_nz, r.num, ?_⟩; rw [← FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf]; rw [div_eq_iff hΩ] at hr; have h3 : ((r.den : ℚ) : ℝ) * (r : ℝ) = (r.num : ℝ) := (by exact_mod_cast (by rw [mul_comm]; exact Rat.mul_den_eq_num r)); rw [hr, ← mul_assoc, h3]); obtain ⟨u, hu0, hu⟩ := hu; obtain ⟨cE, hcE, m, hm⟩ := hl; refine ⟨u * cE, mul_ne_zero hu0.ne' hcE, m, ?_⟩; rw [hu]; push_cast; rw [mul_assoc, hm]; ring); obtain ⟨cE, hcE, m, hm⟩ := hpb; have hv := hvpos; rw [hr0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf] at hv; have hcE' : (cE : ℝ) ≠ 0 := (by exact_mod_cast hcE); have hm0 : (m : ℝ) ≠ 0 := (fun h0 => by rw [h0, zero_mul] at hm; exact (ne_of_gt hv) ((mul_eq_zero.mp hm).resolve_left hcE')); refine ⟨cE / (m : ℚ), div_ne_zero hcE (by exact_mod_cast hm0), ?_⟩; push_cast; field_simp; linarith [hm]))⁻¹, (by rw [Rat.cast_inv, eq_comm, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast (Classical.choose_spec (show ∃ c : ℚ, c ≠ 0 ∧ E.period = (c : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) from by refine (fun hpb => ?_) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * E.period from by unfold WeierstrassCurve.period; rw [Fintype.prod_subsingleton _ Rat.infinitePlace, dif_pos Rat.isReal_infinitePlace]; refine (fun hu hl => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) ^ (1 / 12 : ℝ) = (u : ℝ) from by refine (fun h12 => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) = (u : ℝ) ^ 12 from by rw [Algebra.norm_self, MonoidHom.id_apply]; unfold WeierstrassCurve.minimalDiscriminant; have hfin : Function.HasFiniteMulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.asIdeal ^ WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v) := (Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {(((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((E : WeierstrassCurve ℚ).a₁.den * (E : WeierstrassCurve ℚ).a₂.den * (E : WeierstrassCurve ℚ).a₃.den * (E : WeierstrassCurve ℚ).a₄.den * (E : WeierstrassCurve ℚ).a₆.den : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by positivity))) (fun v hv => (carve_2 E hrank L hLf hL hord hSha this htors hShaPos hRpos hnz hreal hbig hcontR hposR hc_nonneg hc_ne hc_im hΩ hReg hcpos hvpos hRdef hqdef hr0' hq0 hreg1 hr0 f hf1 hfa v hv))); rw [map_finprod Ideal.absNorm hfin]; have hc := map_finprod (Nat.castRingHom ℝ) (hfin.fun_comp (map_one Ideal.absNorm)); simp only [Nat.coe_castRingHom] at hc; rw [hc]; simp only [map_pow]; refine ⟨(∏ᶠ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm p.asIdeal : ℚ) ^ ((padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ)) / 12))), (finprod_induction (fun x : ℚ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => zpow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)), ?_⟩; push_cast; rw [div_eq_iff (ne_of_gt (finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)))]; rw [← Rat.cast_pow, finprod_pow (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2]))]; simp only [← zpow_natCast, ← zpow_mul]; refine (fun h12 => ?_) (((fun p => by unfold WeierstrassCurve.minimalDiscriminantExponent; rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ]; rw [map_mul, map_pow, WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), WithZero.log_pow]; rw [Int.toNat_of_nonneg (by rw [neg_nonneg, ← WithZero.log_pow, ← WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), ← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, WithZero.log_le_iff_le_exp ((map_ne_zero _).mpr (by rw [WeierstrassCurve.variableChange_Δ]; exact mul_ne_zero (by simp) (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))), WithZero.exp_zero]; have hgen : ∀ (W0 : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (C : WeierstrassCurve.VariableChange (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), WeierstrassCurve.IsMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (C • W0) → (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))) (C • W0).Δ ≤ 1 := (fun W0 C hmin => by have hi := hmin.val_Δ_maximal.1; simp only [one_smul] at hi; obtain ⟨⟨W', hW'⟩⟩ := hi; have h2 := congrArg WeierstrassCurve.Δ hW'; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h2; rw [h2]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) W'.Δ); apply hgen; exact (WeierstrassCurve.exists_isMinimal _ _).choose_spec)]; rw [sub_neg_eq_add, add_left_comm, nsmul_eq_mul, Nat.cast_ofNat]; refine (Int.dvd_add_right (dvd_mul_right 12 _)).mpr ?_; convert dvd_zero (12 : ℤ) using 1; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; haveI : Fact (Nat.Prime (Ideal.absNorm p.asIdeal)) := ⟨FullBSDQ.ffAbsNormPrime p⟩; rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), map_div₀, map_div₀, WithZero.log_div (by simp [Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero]) (by simp [(WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz])]; simp only [map_intCast, map_natCast]; rw [← map_intCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), ← map_natCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), WithZero.log_exp, WithZero.log_exp, padicValRat.of_int, padicValRat.of_nat]; have hmul : ∀ n : ℤ, n ≠ 0 → (multiplicity (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal (Ideal.span {((n : ℤ) : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)}) : ℤ) = padicValInt (Ideal.absNorm p.asIdeal) n := (fun n hn => by rw [padicValInt, Nat.cast_inj, FullBSDQ.ffAbsNormEq p]; obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) (Rat.HeightOneSpectrum.primesEquiv p).2.one_lt.ne'; haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv p).2⟩; have hv : padicValNat ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) n.natAbs = k := (by rw [hnm, padicValNat.mul (pow_ne_zero _ (Rat.HeightOneSpectrum.primesEquiv p).2.ne_zero) (by rintro rfl; exact hm (dvd_zero _)), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]); have hirr : Irreducible (((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (MulEquiv.irreducible_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv.toMulEquiv).mp (by simpa using PadicInt.irreducible_p); have hmu : IsUnit (((m : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (isUnit_map_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv _).mp (by rw [map_natCast]; exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (Rat.HeightOneSpectrum.primesEquiv p).2).mpr hm))); have hmax : (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal = Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} := hirr.maximalIdeal_eq; have ha := (Int.associated_natAbs n).map (Int.castRingHom (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)); simp only [eq_intCast, Int.cast_natCast] at ha; have hspan : Ideal.span {((n : ℤ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} = (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal ^ k := (by rw [Ideal.span_singleton_eq_span_singleton.mpr ha, hnm, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, Ideal.span_singleton_eq_top.mpr hmu, Ideal.mul_top, hmax]); rw [hspan, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).ne_bot (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).isPrime) k, hv]); rw [hmul _ (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) = (((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℤ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) from (Int.cast_natCast _).symm, hmul _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), padicValInt.of_nat]; ring)) : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), (12 : ℤ) ∣ (padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ))); simp only [Nat.cast_ofNat, Int.ediv_mul_cancel (h12 _)]; rw [show (∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℝ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))) = ((∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ)) : ℚ) : ℝ) from (by have hQfin : (Function.mulSupport fun i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))).Finite := Set.Finite.subset hfin (fun v hv => (by rw [Function.mem_mulSupport] at hv ⊢; intro h1; apply hv; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v = 0 := (by by_contra hne; have htop : (⊤ : Ideal (NumberField.RingOfIntegers ℚ)) ≤ v.asIdeal := (by rw [← Ideal.one_eq_top, ← h1]; exact Ideal.pow_le_self hne); exact v.isPrime.ne_top (top_le_iff.mp htop)); rw [he]; simp)); rw [← Rat.coe_castHom, map_finprod (Rat.castHom ℝ) hQfin]; simp only [Rat.coe_castHom, Rat.cast_zpow, Rat.cast_natCast]), ← Rat.cast_mul, ← Rat.cast_abs, Rat.cast_inj]; rw [← finprod_mul_distrib (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2])) (Set.Finite.subset hfin (fun p hp => fun h => hp (by have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; simp only [] at h; rw [h, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he])))]; have hnz : ∀ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℕ) : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (fun h => i.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)); simp_rw [← zpow_add₀ (hnz _), sub_add_cancel]; (conv_lhs => rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ))]); rw [abs_div, Nat.abs_cast]; field_simp; exact FullBSDQ.ffProdFormula _ (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero); obtain ⟨u, hu0, hu⟩ := h12; refine ⟨u, hu0, ?_⟩; rw [hu, show (1 / 12 : ℝ) = ((12 : ℕ) : ℝ)⁻¹ by norm_num]; exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriod from by unfold WeierstrassCurve.realPeriod; have hΩ : (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) ≠ 0 := (FullBSDTower.realPeriod_pos _ (FullBSDTower.realPeriodIntegrand_integrable _ (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))).ne'; have hap : ∀ p : Nat.Primes, |(((E : WeierstrassCurve ℚ)).LFunction (p : ℕ) : ℝ)| < (p : ℝ) + 1 := (fun p => by have h1 := FullBSDTower.abs_local_ap_le (E : WeierstrassCurve ℚ) ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p); rw [FullBSDTower.residueField_card_symm p] at h1; have h3 := FullBSDTower.LFunction_prime_pow (E : WeierstrassCurve ℚ) p 1; simp only [pow_one] at h3; rw [h3]; linarith [h1]); have h2p : ((((2 : ℕ) : ℝ)) + 1 - (((E : WeierstrassCurve ℚ).LFunction 2 : ℤ) : ℝ)) ≠ 0 := (by have := hap ⟨2, Nat.prime_two⟩; have := abs_lt.mp this; simp only at this; linarith [this.2]); obtain ⟨pM, hpM, -, hmodM⟩ := Nat.exists_prime_gt_modEq_one 1 (show f.level ≠ 0 by have := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level_ge_five f; omega); obtain ⟨δM, hδM, hrelM⟩ := OAI.NumberTheory.Transcendence.MixedTate.Modular.Transport.manin (N := f.level) hpM (by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hmodM) ModularGroup.S; have hMD := hrelM f dvd_rfl; have hne : (f.a pM - ((pM : ℂ) + 1)) ≠ 0 := (by rw [hfa]; intro h0; have h1 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℂ) = (pM : ℂ) + 1 := sub_eq_zero.mp h0; have h2 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℝ) = (pM : ℝ) + 1 := (by exact_mod_cast h1); have h3 := abs_lt.mp (hap ⟨pM, hpM⟩); simp only at h3; linarith [h3.2]); have hsym : OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S f = (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1)) := (eq_div_iff hne).mpr (by rw [mul_comm]; exact hMD); have hQ : ∀ n, ∃ q : ℚ, f.a n = q := (fun n => ⟨(((E : WeierstrassCurve ℚ).LFunction n : ℤ) : ℚ), by rw [hfa]; push_cast; rfl⟩); have hL1 : (L 1).re = ((∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1))).re := (by rw [FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf, hsym]); obtain ⟨r, hr⟩ : ∃ r : ℚ, (L 1).re / (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) = (r : ℝ) := (by rw [hL1]; obtain ⟨q, hq⟩ := hQ pM; rw [hq, show ((q : ℂ) - ((pM : ℂ) + 1)) = (((q - (pM + 1) : ℚ) : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]; have hlist : ∀ l : List (Matrix.SpecialLinearGroup (Fin 2) ℤ), (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum := (fun l => List.rec (motive := fun l => (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum) (fun _ => by have h0 := f.global.pow_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (Subgroup.one_mem (CongruenceSubgroup.Gamma1 f.level)) 0; simpa [OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol] using h0) (fun g l ih h => by rw [List.prod_cons, f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (h g List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; simp [add_comm]) l); have hΔ : ((Finset.univ.toList.map δM).prod) ∈ CongruenceSubgroup.Gamma1 f.level := Subgroup.list_prod_mem (K := CongruenceSubgroup.Gamma1 f.level) (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)); haveI : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois.assembled; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory := OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assemblyStep; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.assemblyStep; have hbar : f.bar = f := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.a_injective (funext fun n => by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a]; obtain ⟨q, hq⟩ := hQ n; rw [hq]; exact map_ratCast _ q); have hconjE : ∀ z : ℂ, (starRingEnd ℂ) (f.eichler z) = f.bar.eichler (-(starRingEnd ℂ) z) := (fun z => by simp [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler, Complex.conj_tsum, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a, ← Complex.exp_conj, map_ofNat]); have hperconj : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = f.eichler (-(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) - f.eichler (UpperHalfPlane.I : ℂ) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period, map_sub, hconjE, hconjE, hbar]; congr 2; simp [Complex.ext_iff]); have hrefl : -(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = (((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) := (by rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]; apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, UpperHalfPlane.coe_specialLinearGroup_apply] <;> ring); have hconjP : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) := (by rw [hperconj, hrefl]; rfl); have hε : (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) ∈ CongruenceSubgroup.Gamma1 f.level := (by rw [CongruenceSubgroup.Gamma1_mem] at hΔ ⊢; simpa using hΔ); have hsum : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod)) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hε, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (Subgroup.mul_mem _ hε hΔ), f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) hε]); obtain ⟨c, hc3⟩ : ∃ c : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have hlink : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := (by rw [← hsum, Complex.add_re, ← hconjP, Complex.conj_re, hL1]; obtain ⟨q0, hq0⟩ := hQ pM; have hnz : (-1 + (q0 : ℝ) - (pM : ℝ)) ≠ 0 := (by intro h0; apply hne; rw [hq0]; have h1 : (q0 : ℂ) = (pM : ℂ) + 1 := (by exact_mod_cast (show (q0 : ℝ) = (pM : ℝ) + 1 by linarith)); rw [h1]; ring); rw [hq0]; simp [Complex.div_re, Complex.normSq_apply]; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList, Complex.re_sum]; simp only [Function.comp_apply]; generalize (∑ x, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM x) f).re) = S; have key : ∀ (S a b : ℝ), (-1 + a - b) ≠ 0 → S * 2 = S * a * (-1 + a - b)⁻¹ * 2 - S * b * (-1 + a - b)⁻¹ * 2 - S * (-1 + a - b)⁻¹ * 2 := (fun S a b h => by field_simp; ring); push_cast; have hY : ((q0 : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by intro h; apply hnz; linarith); field_simp; ring); have him : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).im = 0 := (by rw [← hsum, ← hconjP, Complex.add_im, Complex.conj_im, add_neg_cancel]); obtain ⟨c', hc'⟩ : ∃ c' : ℚ, (((OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re : ℝ) : ℂ) = ((c' : ℝ) : ℂ) * (((2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) : ℝ) : ℂ) := (by obtain ⟨cL, hcL⟩ : ∃ cL : ℚ, (L 1).re = (cL : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by obtain ⟨X, hX1, hlinkX⟩ : ∃ X ∈ CongruenceSubgroup.Gamma1 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := ⟨_, Subgroup.mul_mem _ hε hΔ, hlink⟩; obtain ⟨γ1, hγ1, h0, qa1, hre1⟩ : ∃ γ1 ∈ CongruenceSubgroup.Gamma0 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re ≠ 0 ∧ ∃ qa1 : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re = qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by refine ⟨X, CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1, ?_, (by (try generalize_proofs at *); apply one_Q5_loop_real_period_rational <;> first | assumption | infer_instance)⟩; rw [← OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1, hlinkX]; have hL1p : 0 < (L 1).re := (by have h := hvpos; rw [hr0] at h; simpa using h); obtain ⟨q1, hq1⟩ := hQ pM; have hm : (f.a pM - ((pM : ℂ) + 1)).re ≠ 0 := (by intro h0; apply hne; exact Complex.ext h0 (by simp [hq1])); exact mul_ne_zero two_ne_zero (mul_ne_zero hL1p.ne' hm)); obtain ⟨qr, hqr⟩ := FullBSDQ.S5Period.re_ratio_rat f _ hfa hf1 X γ1 (CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1) hγ1 h0; have hper : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol X f := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1; have hd : (q - ((pM : ℚ) + 1)) ≠ 0 := (fun h => hne (by rw [hq]; exact_mod_cast h)); have hd' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hd); have hre_a : (f.a pM - ((pM : ℂ) + 1)).re = (q : ℝ) - ((pM : ℝ) + 1) := (by rw [hq]; simp); have key : 2 * ((L 1).re * ((q : ℝ) - ((pM : ℝ) + 1))) = (qr : ℝ) * qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [← hre_a, ← hlinkX, hper, hqr, hre1]; ring); refine ⟨qr * qa1 / (2 * (q - ((pM : ℚ) + 1))), ?_⟩; rw [show (((qr * qa1 / (2 * (q - ((pM : ℚ) + 1))) : ℚ) : ℝ)) = (qr : ℝ) * qa1 / (2 * ((q : ℝ) - ((pM : ℝ) + 1))) by push_cast; ring, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hd')]; linear_combination key); obtain ⟨q1, hq1⟩ := hQ pM; refine ⟨2 * cL * (q1 - (pM + 1)), ?_⟩; rw [hlink, hcL, hq1]; push_cast; simp; ring); have hc'' : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = (c' : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by exact_mod_cast hc'); exact ⟨c' / 2, by rw [hc'']; push_cast; ring⟩); have hc2 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [hsum]; exact hc3); have hc1 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h3 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re := (by rw [← hconjP]; exact Complex.conj_re _); rw [Complex.add_re, h3] at hc2; linarith); have hc0 : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (δM i)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h1 := hc1; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList] at h1; rw [Finset.sum_congr rfl (fun i _ => OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i))]; simpa [Function.comp_def] using h1); have hc : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [Finset.sum_congr rfl (fun i _ => (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i)).symm)]; exact hc0); have hq0 : (q - (pM + 1) : ℚ) ≠ 0 := (by intro h0; apply hne; rw [hq]; have h1 : ((q - (pM + 1) : ℚ) : ℂ) = 0 := (by rw [h0]; push_cast; ring); push_cast at h1; exact h1); have hq0' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hq0); exact ⟨c / (q - (pM + 1)), by rw [hc]; push_cast; field_simp [hq0', hΩ, right_ne_zero_of_mul hΩ]⟩); refine ⟨(r.den : ℚ), by exact_mod_cast r.den_nz, r.num, ?_⟩; rw [← FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf]; rw [div_eq_iff hΩ] at hr; have h3 : ((r.den : ℚ) : ℝ) * (r : ℝ) = (r.num : ℝ) := (by exact_mod_cast (by rw [mul_comm]; exact Rat.mul_den_eq_num r)); rw [hr, ← mul_assoc, h3]); obtain ⟨u, hu0, hu⟩ := hu; obtain ⟨cE, hcE, m, hm⟩ := hl; refine ⟨u * cE, mul_ne_zero hu0.ne' hcE, m, ?_⟩; rw [hu]; push_cast; rw [mul_assoc, hm]; ring); obtain ⟨cE, hcE, m, hm⟩ := hpb; have hv := hvpos; rw [hr0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf] at hv; have hcE' : (cE : ℝ) ≠ 0 := (by exact_mod_cast hcE); have hm0 : (m : ℝ) ≠ 0 := (fun h0 => by rw [h0, zero_mul] at hm; exact (ne_of_gt hv) ((mul_eq_zero.mp hm).resolve_left hcE')); refine ⟨cE / (m : ℚ), div_ne_zero hcE (by exact_mod_cast hm0), ?_⟩; push_cast; field_simp; linarith [hm])).1)]; exact (Classical.choose_spec (show ∃ c : ℚ, c ≠ 0 ∧ E.period = (c : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) from by refine (fun hpb => ?_) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * E.period from by unfold WeierstrassCurve.period; rw [Fintype.prod_subsingleton _ Rat.infinitePlace, dif_pos Rat.isReal_infinitePlace]; refine (fun hu hl => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) ^ (1 / 12 : ℝ) = (u : ℝ) from by refine (fun h12 => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) = (u : ℝ) ^ 12 from by rw [Algebra.norm_self, MonoidHom.id_apply]; unfold WeierstrassCurve.minimalDiscriminant; have hfin : Function.HasFiniteMulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.asIdeal ^ WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v) := (Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {(((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((E : WeierstrassCurve ℚ).a₁.den * (E : WeierstrassCurve ℚ).a₂.den * (E : WeierstrassCurve ℚ).a₃.den * (E : WeierstrassCurve ℚ).a₄.den * (E : WeierstrassCurve ℚ).a₆.den : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by positivity))) (fun v hv => (carve_2 E hrank L hLf hL hord hSha this htors hShaPos hRpos hnz hreal hbig hcontR hposR hc_nonneg hc_ne hc_im hΩ hReg hcpos hvpos hRdef hqdef hr0' hq0 hreg1 hr0 f hf1 hfa v hv))); rw [map_finprod Ideal.absNorm hfin]; have hc := map_finprod (Nat.castRingHom ℝ) (hfin.fun_comp (map_one Ideal.absNorm)); simp only [Nat.coe_castRingHom] at hc; rw [hc]; simp only [map_pow]; refine ⟨(∏ᶠ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm p.asIdeal : ℚ) ^ ((padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ)) / 12))), (finprod_induction (fun x : ℚ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => zpow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)), ?_⟩; push_cast; rw [div_eq_iff (ne_of_gt (finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)))]; rw [← Rat.cast_pow, finprod_pow (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2]))]; simp only [← zpow_natCast, ← zpow_mul]; refine (fun h12 => ?_) (((fun p => by unfold WeierstrassCurve.minimalDiscriminantExponent; rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ]; rw [map_mul, map_pow, WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), WithZero.log_pow]; rw [Int.toNat_of_nonneg (by rw [neg_nonneg, ← WithZero.log_pow, ← WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), ← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, WithZero.log_le_iff_le_exp ((map_ne_zero _).mpr (by rw [WeierstrassCurve.variableChange_Δ]; exact mul_ne_zero (by simp) (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))), WithZero.exp_zero]; have hgen : ∀ (W0 : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (C : WeierstrassCurve.VariableChange (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), WeierstrassCurve.IsMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (C • W0) → (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))) (C • W0).Δ ≤ 1 := (fun W0 C hmin => by have hi := hmin.val_Δ_maximal.1; simp only [one_smul] at hi; obtain ⟨⟨W', hW'⟩⟩ := hi; have h2 := congrArg WeierstrassCurve.Δ hW'; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h2; rw [h2]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) W'.Δ); apply hgen; exact (WeierstrassCurve.exists_isMinimal _ _).choose_spec)]; rw [sub_neg_eq_add, add_left_comm, nsmul_eq_mul, Nat.cast_ofNat]; refine (Int.dvd_add_right (dvd_mul_right 12 _)).mpr ?_; convert dvd_zero (12 : ℤ) using 1; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; haveI : Fact (Nat.Prime (Ideal.absNorm p.asIdeal)) := ⟨FullBSDQ.ffAbsNormPrime p⟩; rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), map_div₀, map_div₀, WithZero.log_div (by simp [Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero]) (by simp [(WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz])]; simp only [map_intCast, map_natCast]; rw [← map_intCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), ← map_natCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), WithZero.log_exp, WithZero.log_exp, padicValRat.of_int, padicValRat.of_nat]; have hmul : ∀ n : ℤ, n ≠ 0 → (multiplicity (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal (Ideal.span {((n : ℤ) : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)}) : ℤ) = padicValInt (Ideal.absNorm p.asIdeal) n := (fun n hn => by rw [padicValInt, Nat.cast_inj, FullBSDQ.ffAbsNormEq p]; obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) (Rat.HeightOneSpectrum.primesEquiv p).2.one_lt.ne'; haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv p).2⟩; have hv : padicValNat ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) n.natAbs = k := (by rw [hnm, padicValNat.mul (pow_ne_zero _ (Rat.HeightOneSpectrum.primesEquiv p).2.ne_zero) (by rintro rfl; exact hm (dvd_zero _)), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]); have hirr : Irreducible (((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (MulEquiv.irreducible_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv.toMulEquiv).mp (by simpa using PadicInt.irreducible_p); have hmu : IsUnit (((m : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (isUnit_map_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv _).mp (by rw [map_natCast]; exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (Rat.HeightOneSpectrum.primesEquiv p).2).mpr hm))); have hmax : (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal = Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} := hirr.maximalIdeal_eq; have ha := (Int.associated_natAbs n).map (Int.castRingHom (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)); simp only [eq_intCast, Int.cast_natCast] at ha; have hspan : Ideal.span {((n : ℤ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} = (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal ^ k := (by rw [Ideal.span_singleton_eq_span_singleton.mpr ha, hnm, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, Ideal.span_singleton_eq_top.mpr hmu, Ideal.mul_top, hmax]); rw [hspan, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).ne_bot (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).isPrime) k, hv]); rw [hmul _ (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) = (((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℤ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) from (Int.cast_natCast _).symm, hmul _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), padicValInt.of_nat]; ring)) : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), (12 : ℤ) ∣ (padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ))); simp only [Nat.cast_ofNat, Int.ediv_mul_cancel (h12 _)]; rw [show (∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℝ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))) = ((∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ)) : ℚ) : ℝ) from (by have hQfin : (Function.mulSupport fun i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))).Finite := Set.Finite.subset hfin (fun v hv => (by rw [Function.mem_mulSupport] at hv ⊢; intro h1; apply hv; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v = 0 := (by by_contra hne; have htop : (⊤ : Ideal (NumberField.RingOfIntegers ℚ)) ≤ v.asIdeal := (by rw [← Ideal.one_eq_top, ← h1]; exact Ideal.pow_le_self hne); exact v.isPrime.ne_top (top_le_iff.mp htop)); rw [he]; simp)); rw [← Rat.coe_castHom, map_finprod (Rat.castHom ℝ) hQfin]; simp only [Rat.coe_castHom, Rat.cast_zpow, Rat.cast_natCast]), ← Rat.cast_mul, ← Rat.cast_abs, Rat.cast_inj]; rw [← finprod_mul_distrib (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2])) (Set.Finite.subset hfin (fun p hp => fun h => hp (by have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; simp only [] at h; rw [h, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he])))]; have hnz : ∀ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℕ) : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (fun h => i.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)); simp_rw [← zpow_add₀ (hnz _), sub_add_cancel]; (conv_lhs => rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ))]); rw [abs_div, Nat.abs_cast]; field_simp; exact FullBSDQ.ffProdFormula _ (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero); obtain ⟨u, hu0, hu⟩ := h12; refine ⟨u, hu0, ?_⟩; rw [hu, show (1 / 12 : ℝ) = ((12 : ℕ) : ℝ)⁻¹ by norm_num]; exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriod from by unfold WeierstrassCurve.realPeriod; have hΩ : (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) ≠ 0 := (FullBSDTower.realPeriod_pos _ (FullBSDTower.realPeriodIntegrand_integrable _ (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))).ne'; have hap : ∀ p : Nat.Primes, |(((E : WeierstrassCurve ℚ)).LFunction (p : ℕ) : ℝ)| < (p : ℝ) + 1 := (fun p => by have h1 := FullBSDTower.abs_local_ap_le (E : WeierstrassCurve ℚ) ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p); rw [FullBSDTower.residueField_card_symm p] at h1; have h3 := FullBSDTower.LFunction_prime_pow (E : WeierstrassCurve ℚ) p 1; simp only [pow_one] at h3; rw [h3]; linarith [h1]); have h2p : ((((2 : ℕ) : ℝ)) + 1 - (((E : WeierstrassCurve ℚ).LFunction 2 : ℤ) : ℝ)) ≠ 0 := (by have := hap ⟨2, Nat.prime_two⟩; have := abs_lt.mp this; simp only at this; linarith [this.2]); obtain ⟨pM, hpM, -, hmodM⟩ := Nat.exists_prime_gt_modEq_one 1 (show f.level ≠ 0 by have := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level_ge_five f; omega); obtain ⟨δM, hδM, hrelM⟩ := OAI.NumberTheory.Transcendence.MixedTate.Modular.Transport.manin (N := f.level) hpM (by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hmodM) ModularGroup.S; have hMD := hrelM f dvd_rfl; have hne : (f.a pM - ((pM : ℂ) + 1)) ≠ 0 := (by rw [hfa]; intro h0; have h1 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℂ) = (pM : ℂ) + 1 := sub_eq_zero.mp h0; have h2 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℝ) = (pM : ℝ) + 1 := (by exact_mod_cast h1); have h3 := abs_lt.mp (hap ⟨pM, hpM⟩); simp only at h3; linarith [h3.2]); have hsym : OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S f = (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1)) := (eq_div_iff hne).mpr (by rw [mul_comm]; exact hMD); have hQ : ∀ n, ∃ q : ℚ, f.a n = q := (fun n => ⟨(((E : WeierstrassCurve ℚ).LFunction n : ℤ) : ℚ), by rw [hfa]; push_cast; rfl⟩); have hL1 : (L 1).re = ((∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1))).re := (by rw [FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf, hsym]); obtain ⟨r, hr⟩ : ∃ r : ℚ, (L 1).re / (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) = (r : ℝ) := (by rw [hL1]; obtain ⟨q, hq⟩ := hQ pM; rw [hq, show ((q : ℂ) - ((pM : ℂ) + 1)) = (((q - (pM + 1) : ℚ) : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]; have hlist : ∀ l : List (Matrix.SpecialLinearGroup (Fin 2) ℤ), (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum := (fun l => List.rec (motive := fun l => (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum) (fun _ => by have h0 := f.global.pow_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (Subgroup.one_mem (CongruenceSubgroup.Gamma1 f.level)) 0; simpa [OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol] using h0) (fun g l ih h => by rw [List.prod_cons, f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (h g List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; simp [add_comm]) l); have hΔ : ((Finset.univ.toList.map δM).prod) ∈ CongruenceSubgroup.Gamma1 f.level := Subgroup.list_prod_mem (K := CongruenceSubgroup.Gamma1 f.level) (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)); haveI : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois.assembled; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory := OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assemblyStep; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.assemblyStep; have hbar : f.bar = f := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.a_injective (funext fun n => by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a]; obtain ⟨q, hq⟩ := hQ n; rw [hq]; exact map_ratCast _ q); have hconjE : ∀ z : ℂ, (starRingEnd ℂ) (f.eichler z) = f.bar.eichler (-(starRingEnd ℂ) z) := (fun z => by simp [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler, Complex.conj_tsum, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a, ← Complex.exp_conj, map_ofNat]); have hperconj : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = f.eichler (-(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) - f.eichler (UpperHalfPlane.I : ℂ) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period, map_sub, hconjE, hconjE, hbar]; congr 2; simp [Complex.ext_iff]); have hrefl : -(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = (((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) := (by rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]; apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, UpperHalfPlane.coe_specialLinearGroup_apply] <;> ring); have hconjP : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) := (by rw [hperconj, hrefl]; rfl); have hε : (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) ∈ CongruenceSubgroup.Gamma1 f.level := (by rw [CongruenceSubgroup.Gamma1_mem] at hΔ ⊢; simpa using hΔ); have hsum : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod)) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hε, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (Subgroup.mul_mem _ hε hΔ), f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) hε]); obtain ⟨c, hc3⟩ : ∃ c : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have hlink : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := (by rw [← hsum, Complex.add_re, ← hconjP, Complex.conj_re, hL1]; obtain ⟨q0, hq0⟩ := hQ pM; have hnz : (-1 + (q0 : ℝ) - (pM : ℝ)) ≠ 0 := (by intro h0; apply hne; rw [hq0]; have h1 : (q0 : ℂ) = (pM : ℂ) + 1 := (by exact_mod_cast (show (q0 : ℝ) = (pM : ℝ) + 1 by linarith)); rw [h1]; ring); rw [hq0]; simp [Complex.div_re, Complex.normSq_apply]; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList, Complex.re_sum]; simp only [Function.comp_apply]; generalize (∑ x, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM x) f).re) = S; have key : ∀ (S a b : ℝ), (-1 + a - b) ≠ 0 → S * 2 = S * a * (-1 + a - b)⁻¹ * 2 - S * b * (-1 + a - b)⁻¹ * 2 - S * (-1 + a - b)⁻¹ * 2 := (fun S a b h => by field_simp; ring); push_cast; have hY : ((q0 : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by intro h; apply hnz; linarith); field_simp; ring); have him : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).im = 0 := (by rw [← hsum, ← hconjP, Complex.add_im, Complex.conj_im, add_neg_cancel]); obtain ⟨c', hc'⟩ : ∃ c' : ℚ, (((OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re : ℝ) : ℂ) = ((c' : ℝ) : ℂ) * (((2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) : ℝ) : ℂ) := (by obtain ⟨cL, hcL⟩ : ∃ cL : ℚ, (L 1).re = (cL : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by obtain ⟨X, hX1, hlinkX⟩ : ∃ X ∈ CongruenceSubgroup.Gamma1 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := ⟨_, Subgroup.mul_mem _ hε hΔ, hlink⟩; obtain ⟨γ1, hγ1, h0, qa1, hre1⟩ : ∃ γ1 ∈ CongruenceSubgroup.Gamma0 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re ≠ 0 ∧ ∃ qa1 : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re = qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by refine ⟨X, CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1, ?_, (by (try generalize_proofs at *); apply one_Q5_loop_real_period_rational <;> first | assumption | infer_instance)⟩; rw [← OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1, hlinkX]; have hL1p : 0 < (L 1).re := (by have h := hvpos; rw [hr0] at h; simpa using h); obtain ⟨q1, hq1⟩ := hQ pM; have hm : (f.a pM - ((pM : ℂ) + 1)).re ≠ 0 := (by intro h0; apply hne; exact Complex.ext h0 (by simp [hq1])); exact mul_ne_zero two_ne_zero (mul_ne_zero hL1p.ne' hm)); obtain ⟨qr, hqr⟩ := FullBSDQ.S5Period.re_ratio_rat f _ hfa hf1 X γ1 (CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1) hγ1 h0; have hper : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol X f := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1; have hd : (q - ((pM : ℚ) + 1)) ≠ 0 := (fun h => hne (by rw [hq]; exact_mod_cast h)); have hd' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hd); have hre_a : (f.a pM - ((pM : ℂ) + 1)).re = (q : ℝ) - ((pM : ℝ) + 1) := (by rw [hq]; simp); have key : 2 * ((L 1).re * ((q : ℝ) - ((pM : ℝ) + 1))) = (qr : ℝ) * qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [← hre_a, ← hlinkX, hper, hqr, hre1]; ring); refine ⟨qr * qa1 / (2 * (q - ((pM : ℚ) + 1))), ?_⟩; rw [show (((qr * qa1 / (2 * (q - ((pM : ℚ) + 1))) : ℚ) : ℝ)) = (qr : ℝ) * qa1 / (2 * ((q : ℝ) - ((pM : ℝ) + 1))) by push_cast; ring, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hd')]; linear_combination key); obtain ⟨q1, hq1⟩ := hQ pM; refine ⟨2 * cL * (q1 - (pM + 1)), ?_⟩; rw [hlink, hcL, hq1]; push_cast; simp; ring); have hc'' : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = (c' : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by exact_mod_cast hc'); exact ⟨c' / 2, by rw [hc'']; push_cast; ring⟩); have hc2 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [hsum]; exact hc3); have hc1 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h3 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re := (by rw [← hconjP]; exact Complex.conj_re _); rw [Complex.add_re, h3] at hc2; linarith); have hc0 : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (δM i)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h1 := hc1; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList] at h1; rw [Finset.sum_congr rfl (fun i _ => OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i))]; simpa [Function.comp_def] using h1); have hc : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [Finset.sum_congr rfl (fun i _ => (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i)).symm)]; exact hc0); have hq0 : (q - (pM + 1) : ℚ) ≠ 0 := (by intro h0; apply hne; rw [hq]; have h1 : ((q - (pM + 1) : ℚ) : ℂ) = 0 := (by rw [h0]; push_cast; ring); push_cast at h1; exact h1); have hq0' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hq0); exact ⟨c / (q - (pM + 1)), by rw [hc]; push_cast; field_simp [hq0', hΩ, right_ne_zero_of_mul hΩ]⟩); refine ⟨(r.den : ℚ), by exact_mod_cast r.den_nz, r.num, ?_⟩; rw [← FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf]; rw [div_eq_iff hΩ] at hr; have h3 : ((r.den : ℚ) : ℝ) * (r : ℝ) = (r.num : ℝ) := (by exact_mod_cast (by rw [mul_comm]; exact Rat.mul_den_eq_num r)); rw [hr, ← mul_assoc, h3]); obtain ⟨u, hu0, hu⟩ := hu; obtain ⟨cE, hcE, m, hm⟩ := hl; refine ⟨u * cE, mul_ne_zero hu0.ne' hcE, m, ?_⟩; rw [hu]; push_cast; rw [mul_assoc, hm]; ring); obtain ⟨cE, hcE, m, hm⟩ := hpb; have hv := hvpos; rw [hr0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf] at hv; have hcE' : (cE : ℝ) ≠ 0 := (by exact_mod_cast hcE); have hm0 : (m : ℝ) ≠ 0 := (fun h0 => by rw [h0, zero_mul] at hm; exact (ne_of_gt hv) ((mul_eq_zero.mp hm).resolve_left hcE')); refine ⟨cE / (m : ℚ), div_ne_zero hcE (by exact_mod_cast hm0), ?_⟩; push_cast; field_simp; linarith [hm])).2)⟩; refine ⟨(r1 * r2).den, (r1 * r2).den_pos, (r1 * r2).num, ?_⟩; rw [h1, h2]; have key : ((r1 : ℝ) * (r2 : ℝ)) = ((r1 * r2).num : ℝ) / ((r1 * r2).den : ℝ) := (by rw [← Rat.cast_mul, Rat.cast_def]); have hd : ((r1 * r2).den : ℝ) ≠ 0 := (by exact_mod_cast (r1 * r2).den_pos.ne'); have hk : (r1 : ℝ) * (r2 : ℝ) * ((r1 * r2).den : ℝ) = ((r1 * r2).num : ℝ) := (by rw [key]; field_simp); linear_combination E.period * hk) : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, (n : ℝ) * (L 1).re = (m : ℝ) * E.period) (fun n hn => Exists.elim hn.2 (fun m hm => ⟨(m : ℚ) / n, by have hn0 : (n : ℝ) ≠ 0 := (by exact_mod_cast hn.1.ne'); push_cast; first | (field_simp; linarith) | (rw [div_mul_eq_mul_div, eq_div_iff hn0]; linarith) | (rw [div_mul_eq_mul_div, eq_div_iff hn0]; nlinarith [hm])⟩))) : ∃ t : ℚ, (L 1).re = (t : ℝ) * E.period) : ∃ tM : ℚ, (L 1).re = (tM : ℝ) * period E) (fun tM htM => htM.trans (congrArg (fun s : ℚ => (s : ℝ) * period E) (show tM = q from (by have hLq : (L 1).re = (q : ℝ) * period E := ?Q2a_L1_value; have hΩ0 : period E ≠ 0 := (by first | exact ne_of_gt (by assumption) | exact (by positivity : (0:ℝ) < period E).ne' | assumption); have h2 : (tM : ℝ) * period E = (q : ℝ) * period E := (by rw [← htM, hLq]); exact_mod_cast mul_right_cancel₀ hΩ0 h2))))) else ?Q2a_bsd_posrank_value); if hr0 : Module.finrank ℤ E.Point = 0 then (by have hq0 : Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = 0 := (finrank_quotient_eq_of_le_torsion le_rfl).trans hr0; have hreg : Affine.Point.regulator E = 1 := (by haveI : IsEmpty (Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))) := (by rw [hq0]; infer_instance); unfold Affine.Point.regulator; rw [Matrix.det_isEmpty, abs_one]); rw [hreg, mul_one]; simp only [hr0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]; refine Exists.elim ((Exists.elim ((by obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled (E : WeierstrassCurve ℚ); obtain ⟨Ωf, r1, h1, r2, h2⟩ : ∃ Ωf : ℝ, ∃ r1 : ℚ, (L 1).re = (r1 : ℝ) * Ωf ∧ ∃ r2 : ℚ, Ωf = (r2 : ℝ) * E.period := ⟨(OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re, 1, (by rw [Rat.cast_one, one_mul, FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf]), (Classical.choose (show ∃ c : ℚ, c ≠ 0 ∧ E.period = (c : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) from by refine (fun hpb => ?_) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * E.period from by unfold WeierstrassCurve.period; rw [Fintype.prod_subsingleton _ Rat.infinitePlace, dif_pos Rat.isReal_infinitePlace]; refine (fun hu hl => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) ^ (1 / 12 : ℝ) = (u : ℝ) from by refine (fun h12 => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) = (u : ℝ) ^ 12 from by rw [Algebra.norm_self, MonoidHom.id_apply]; unfold WeierstrassCurve.minimalDiscriminant; have hfin : Function.HasFiniteMulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.asIdeal ^ WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v) := (Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {(((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((E : WeierstrassCurve ℚ).a₁.den * (E : WeierstrassCurve ℚ).a₂.den * (E : WeierstrassCurve ℚ).a₃.den * (E : WeierstrassCurve ℚ).a₄.den * (E : WeierstrassCurve ℚ).a₆.den : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by positivity))) (fun v hv => (carve_5 E hrank L hLf hL hord hSha this htors hShaPos hRpos hnz hreal hbig hcontR hposR hc_nonneg hc_ne hc_im hΩ hReg hcpos hvpos hRdef hqdef hHoist1 hr0 hq0 hreg f hf1 hfa v hv))); rw [map_finprod Ideal.absNorm hfin]; have hc := map_finprod (Nat.castRingHom ℝ) (hfin.fun_comp (map_one Ideal.absNorm)); simp only [Nat.coe_castRingHom] at hc; rw [hc]; simp only [map_pow]; refine ⟨(∏ᶠ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm p.asIdeal : ℚ) ^ ((padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ)) / 12))), (finprod_induction (fun x : ℚ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => zpow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)), ?_⟩; push_cast; rw [div_eq_iff (ne_of_gt (finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)))]; rw [← Rat.cast_pow, finprod_pow (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2]))]; simp only [← zpow_natCast, ← zpow_mul]; refine (fun h12 => ?_) (((fun p => by unfold WeierstrassCurve.minimalDiscriminantExponent; rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ]; rw [map_mul, map_pow, WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), WithZero.log_pow]; rw [Int.toNat_of_nonneg (by rw [neg_nonneg, ← WithZero.log_pow, ← WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), ← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, WithZero.log_le_iff_le_exp ((map_ne_zero _).mpr (by rw [WeierstrassCurve.variableChange_Δ]; exact mul_ne_zero (by simp) (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))), WithZero.exp_zero]; have hgen : ∀ (W0 : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (C : WeierstrassCurve.VariableChange (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), WeierstrassCurve.IsMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (C • W0) → (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))) (C • W0).Δ ≤ 1 := (fun W0 C hmin => by have hi := hmin.val_Δ_maximal.1; simp only [one_smul] at hi; obtain ⟨⟨W', hW'⟩⟩ := hi; have h2 := congrArg WeierstrassCurve.Δ hW'; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h2; rw [h2]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) W'.Δ); apply hgen; exact (WeierstrassCurve.exists_isMinimal _ _).choose_spec)]; rw [sub_neg_eq_add, add_left_comm, nsmul_eq_mul, Nat.cast_ofNat]; refine (Int.dvd_add_right (dvd_mul_right 12 _)).mpr ?_; convert dvd_zero (12 : ℤ) using 1; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; haveI : Fact (Nat.Prime (Ideal.absNorm p.asIdeal)) := ⟨FullBSDQ.ffAbsNormPrime p⟩; rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), map_div₀, map_div₀, WithZero.log_div (by simp [Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero]) (by simp [(WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz])]; simp only [map_intCast, map_natCast]; rw [← map_intCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), ← map_natCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), WithZero.log_exp, WithZero.log_exp, padicValRat.of_int, padicValRat.of_nat]; have hmul : ∀ n : ℤ, n ≠ 0 → (multiplicity (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal (Ideal.span {((n : ℤ) : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)}) : ℤ) = padicValInt (Ideal.absNorm p.asIdeal) n := (fun n hn => by rw [padicValInt, Nat.cast_inj, FullBSDQ.ffAbsNormEq p]; obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) (Rat.HeightOneSpectrum.primesEquiv p).2.one_lt.ne'; haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv p).2⟩; have hv : padicValNat ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) n.natAbs = k := (by rw [hnm, padicValNat.mul (pow_ne_zero _ (Rat.HeightOneSpectrum.primesEquiv p).2.ne_zero) (by rintro rfl; exact hm (dvd_zero _)), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]); have hirr : Irreducible (((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (MulEquiv.irreducible_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv.toMulEquiv).mp (by simpa using PadicInt.irreducible_p); have hmu : IsUnit (((m : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (isUnit_map_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv _).mp (by rw [map_natCast]; exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (Rat.HeightOneSpectrum.primesEquiv p).2).mpr hm))); have hmax : (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal = Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} := hirr.maximalIdeal_eq; have ha := (Int.associated_natAbs n).map (Int.castRingHom (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)); simp only [eq_intCast, Int.cast_natCast] at ha; have hspan : Ideal.span {((n : ℤ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} = (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal ^ k := (by rw [Ideal.span_singleton_eq_span_singleton.mpr ha, hnm, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, Ideal.span_singleton_eq_top.mpr hmu, Ideal.mul_top, hmax]); rw [hspan, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).ne_bot (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).isPrime) k, hv]); rw [hmul _ (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) = (((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℤ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) from (Int.cast_natCast _).symm, hmul _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), padicValInt.of_nat]; ring)) : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), (12 : ℤ) ∣ (padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ))); simp only [Nat.cast_ofNat, Int.ediv_mul_cancel (h12 _)]; rw [show (∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℝ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))) = ((∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ)) : ℚ) : ℝ) from (by have hQfin : (Function.mulSupport fun i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))).Finite := Set.Finite.subset hfin (fun v hv => (by rw [Function.mem_mulSupport] at hv ⊢; intro h1; apply hv; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v = 0 := (by by_contra hne; have htop : (⊤ : Ideal (NumberField.RingOfIntegers ℚ)) ≤ v.asIdeal := (by rw [← Ideal.one_eq_top, ← h1]; exact Ideal.pow_le_self hne); exact v.isPrime.ne_top (top_le_iff.mp htop)); rw [he]; simp)); rw [← Rat.coe_castHom, map_finprod (Rat.castHom ℝ) hQfin]; simp only [Rat.coe_castHom, Rat.cast_zpow, Rat.cast_natCast]), ← Rat.cast_mul, ← Rat.cast_abs, Rat.cast_inj]; rw [← finprod_mul_distrib (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2])) (Set.Finite.subset hfin (fun p hp => fun h => hp (by have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; simp only [] at h; rw [h, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he])))]; have hnz : ∀ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℕ) : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (fun h => i.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)); simp_rw [← zpow_add₀ (hnz _), sub_add_cancel]; (conv_lhs => rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ))]); rw [abs_div, Nat.abs_cast]; field_simp; exact FullBSDQ.ffProdFormula _ (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero); obtain ⟨u, hu0, hu⟩ := h12; refine ⟨u, hu0, ?_⟩; rw [hu, show (1 / 12 : ℝ) = ((12 : ℕ) : ℝ)⁻¹ by norm_num]; exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriod from by unfold WeierstrassCurve.realPeriod; have hΩ : (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) ≠ 0 := (FullBSDTower.realPeriod_pos _ (FullBSDTower.realPeriodIntegrand_integrable _ (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))).ne'; have hap : ∀ p : Nat.Primes, |(((E : WeierstrassCurve ℚ)).LFunction (p : ℕ) : ℝ)| < (p : ℝ) + 1 := (fun p => by have h1 := FullBSDTower.abs_local_ap_le (E : WeierstrassCurve ℚ) ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p); rw [FullBSDTower.residueField_card_symm p] at h1; have h3 := FullBSDTower.LFunction_prime_pow (E : WeierstrassCurve ℚ) p 1; simp only [pow_one] at h3; rw [h3]; linarith [h1]); have h2p : ((((2 : ℕ) : ℝ)) + 1 - (((E : WeierstrassCurve ℚ).LFunction 2 : ℤ) : ℝ)) ≠ 0 := (by have := hap ⟨2, Nat.prime_two⟩; have := abs_lt.mp this; simp only at this; linarith [this.2]); obtain ⟨pM, hpM, -, hmodM⟩ := Nat.exists_prime_gt_modEq_one 1 (show f.level ≠ 0 by have := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level_ge_five f; omega); obtain ⟨δM, hδM, hrelM⟩ := OAI.NumberTheory.Transcendence.MixedTate.Modular.Transport.manin (N := f.level) hpM (by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hmodM) ModularGroup.S; have hMD := hrelM f dvd_rfl; have hne : (f.a pM - ((pM : ℂ) + 1)) ≠ 0 := (by rw [hfa]; intro h0; have h1 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℂ) = (pM : ℂ) + 1 := sub_eq_zero.mp h0; have h2 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℝ) = (pM : ℝ) + 1 := (by exact_mod_cast h1); have h3 := abs_lt.mp (hap ⟨pM, hpM⟩); simp only at h3; linarith [h3.2]); have hsym : OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S f = (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1)) := (eq_div_iff hne).mpr (by rw [mul_comm]; exact hMD); have hQ : ∀ n, ∃ q : ℚ, f.a n = q := (fun n => ⟨(((E : WeierstrassCurve ℚ).LFunction n : ℤ) : ℚ), by rw [hfa]; push_cast; rfl⟩); have hL1 : (L 1).re = ((∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1))).re := (by rw [FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf, hsym]); obtain ⟨r, hr⟩ : ∃ r : ℚ, (L 1).re / (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) = (r : ℝ) := (by rw [hL1]; obtain ⟨q, hq⟩ := hQ pM; rw [hq, show ((q : ℂ) - ((pM : ℂ) + 1)) = (((q - (pM + 1) : ℚ) : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]; have hlist : ∀ l : List (Matrix.SpecialLinearGroup (Fin 2) ℤ), (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum := (fun l => List.rec (motive := fun l => (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum) (fun _ => by have h0 := f.global.pow_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (Subgroup.one_mem (CongruenceSubgroup.Gamma1 f.level)) 0; simpa [OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol] using h0) (fun g l ih h => by rw [List.prod_cons, f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (h g List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; simp [add_comm]) l); have hΔ : ((Finset.univ.toList.map δM).prod) ∈ CongruenceSubgroup.Gamma1 f.level := Subgroup.list_prod_mem (K := CongruenceSubgroup.Gamma1 f.level) (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)); haveI : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois.assembled; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory := OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assemblyStep; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.assemblyStep; have hbar : f.bar = f := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.a_injective (funext fun n => by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a]; obtain ⟨q, hq⟩ := hQ n; rw [hq]; exact map_ratCast _ q); have hconjE : ∀ z : ℂ, (starRingEnd ℂ) (f.eichler z) = f.bar.eichler (-(starRingEnd ℂ) z) := (fun z => by simp [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler, Complex.conj_tsum, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a, ← Complex.exp_conj, map_ofNat]); have hperconj : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = f.eichler (-(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) - f.eichler (UpperHalfPlane.I : ℂ) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period, map_sub, hconjE, hconjE, hbar]; congr 2; simp [Complex.ext_iff]); have hrefl : -(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = (((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) := (by rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]; apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, UpperHalfPlane.coe_specialLinearGroup_apply] <;> ring); have hconjP : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) := (by rw [hperconj, hrefl]; rfl); have hε : (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) ∈ CongruenceSubgroup.Gamma1 f.level := (by rw [CongruenceSubgroup.Gamma1_mem] at hΔ ⊢; simpa using hΔ); have hsum : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod)) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hε, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (Subgroup.mul_mem _ hε hΔ), f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) hε]); obtain ⟨c, hc3⟩ : ∃ c : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have hlink : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := (by rw [← hsum, Complex.add_re, ← hconjP, Complex.conj_re, hL1]; obtain ⟨q0, hq0⟩ := hQ pM; have hnz : (-1 + (q0 : ℝ) - (pM : ℝ)) ≠ 0 := (by intro h0; apply hne; rw [hq0]; have h1 : (q0 : ℂ) = (pM : ℂ) + 1 := (by exact_mod_cast (show (q0 : ℝ) = (pM : ℝ) + 1 by linarith)); rw [h1]; ring); rw [hq0]; simp [Complex.div_re, Complex.normSq_apply]; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList, Complex.re_sum]; simp only [Function.comp_apply]; generalize (∑ x, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM x) f).re) = S; have key : ∀ (S a b : ℝ), (-1 + a - b) ≠ 0 → S * 2 = S * a * (-1 + a - b)⁻¹ * 2 - S * b * (-1 + a - b)⁻¹ * 2 - S * (-1 + a - b)⁻¹ * 2 := (fun S a b h => by field_simp; ring); push_cast; have hY : ((q0 : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by intro h; apply hnz; linarith); field_simp; ring); have him : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).im = 0 := (by rw [← hsum, ← hconjP, Complex.add_im, Complex.conj_im, add_neg_cancel]); obtain ⟨c', hc'⟩ : ∃ c' : ℚ, (((OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re : ℝ) : ℂ) = ((c' : ℝ) : ℂ) * (((2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) : ℝ) : ℂ) := (by obtain ⟨cL, hcL⟩ : ∃ cL : ℚ, (L 1).re = (cL : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by obtain ⟨X, hX1, hlinkX⟩ : ∃ X ∈ CongruenceSubgroup.Gamma1 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := ⟨_, Subgroup.mul_mem _ hε hΔ, hlink⟩; obtain ⟨γ1, hγ1, h0, qa1, hre1⟩ : ∃ γ1 ∈ CongruenceSubgroup.Gamma0 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re ≠ 0 ∧ ∃ qa1 : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re = qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by refine ⟨X, CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1, ?_, (by (try generalize_proofs at *); apply one_Q5_loop_real_period_rational_4 <;> first | assumption | infer_instance)⟩; rw [← OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1, hlinkX]; have hL1p : 0 < (L 1).re := (by have h := hvpos; rw [hr0] at h; simpa using h); obtain ⟨q1, hq1⟩ := hQ pM; have hm : (f.a pM - ((pM : ℂ) + 1)).re ≠ 0 := (by intro h0; apply hne; exact Complex.ext h0 (by simp [hq1])); exact mul_ne_zero two_ne_zero (mul_ne_zero hL1p.ne' hm)); obtain ⟨qr, hqr⟩ := FullBSDQ.S5Period.re_ratio_rat f _ hfa hf1 X γ1 (CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1) hγ1 h0; have hper : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol X f := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1; have hd : (q - ((pM : ℚ) + 1)) ≠ 0 := (fun h => hne (by rw [hq]; exact_mod_cast h)); have hd' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hd); have hre_a : (f.a pM - ((pM : ℂ) + 1)).re = (q : ℝ) - ((pM : ℝ) + 1) := (by rw [hq]; simp); have key : 2 * ((L 1).re * ((q : ℝ) - ((pM : ℝ) + 1))) = (qr : ℝ) * qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [← hre_a, ← hlinkX, hper, hqr, hre1]; ring); refine ⟨qr * qa1 / (2 * (q - ((pM : ℚ) + 1))), ?_⟩; rw [show (((qr * qa1 / (2 * (q - ((pM : ℚ) + 1))) : ℚ) : ℝ)) = (qr : ℝ) * qa1 / (2 * ((q : ℝ) - ((pM : ℝ) + 1))) by push_cast; ring, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hd')]; linear_combination key); obtain ⟨q1, hq1⟩ := hQ pM; refine ⟨2 * cL * (q1 - (pM + 1)), ?_⟩; rw [hlink, hcL, hq1]; push_cast; simp; ring); have hc'' : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = (c' : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by exact_mod_cast hc'); exact ⟨c' / 2, by rw [hc'']; push_cast; ring⟩); have hc2 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [hsum]; exact hc3); have hc1 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h3 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re := (by rw [← hconjP]; exact Complex.conj_re _); rw [Complex.add_re, h3] at hc2; linarith); have hc0 : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (δM i)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h1 := hc1; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList] at h1; rw [Finset.sum_congr rfl (fun i _ => OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i))]; simpa [Function.comp_def] using h1); have hc : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [Finset.sum_congr rfl (fun i _ => (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i)).symm)]; exact hc0); have hq0 : (q - (pM + 1) : ℚ) ≠ 0 := (by intro h0; apply hne; rw [hq]; have h1 : ((q - (pM + 1) : ℚ) : ℂ) = 0 := (by rw [h0]; push_cast; ring); push_cast at h1; exact h1); have hq0' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hq0); exact ⟨c / (q - (pM + 1)), by rw [hc]; push_cast; field_simp [hq0', hΩ, right_ne_zero_of_mul hΩ]⟩); refine ⟨(r.den : ℚ), by exact_mod_cast r.den_nz, r.num, ?_⟩; rw [← FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf]; rw [div_eq_iff hΩ] at hr; have h3 : ((r.den : ℚ) : ℝ) * (r : ℝ) = (r.num : ℝ) := (by exact_mod_cast (by rw [mul_comm]; exact Rat.mul_den_eq_num r)); rw [hr, ← mul_assoc, h3]); obtain ⟨u, hu0, hu⟩ := hu; obtain ⟨cE, hcE, m, hm⟩ := hl; refine ⟨u * cE, mul_ne_zero hu0.ne' hcE, m, ?_⟩; rw [hu]; push_cast; rw [mul_assoc, hm]; ring); obtain ⟨cE, hcE, m, hm⟩ := hpb; have hv := hvpos; rw [hr0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf] at hv; have hcE' : (cE : ℝ) ≠ 0 := (by exact_mod_cast hcE); have hm0 : (m : ℝ) ≠ 0 := (fun h0 => by rw [h0, zero_mul] at hm; exact (ne_of_gt hv) ((mul_eq_zero.mp hm).resolve_left hcE')); refine ⟨cE / (m : ℚ), div_ne_zero hcE (by exact_mod_cast hm0), ?_⟩; push_cast; field_simp; linarith [hm]))⁻¹, (by rw [Rat.cast_inv, eq_comm, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast (Classical.choose_spec (show ∃ c : ℚ, c ≠ 0 ∧ E.period = (c : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) from by refine (fun hpb => ?_) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * E.period from by unfold WeierstrassCurve.period; rw [Fintype.prod_subsingleton _ Rat.infinitePlace, dif_pos Rat.isReal_infinitePlace]; refine (fun hu hl => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) ^ (1 / 12 : ℝ) = (u : ℝ) from by refine (fun h12 => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) = (u : ℝ) ^ 12 from by rw [Algebra.norm_self, MonoidHom.id_apply]; unfold WeierstrassCurve.minimalDiscriminant; have hfin : Function.HasFiniteMulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.asIdeal ^ WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v) := (Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {(((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((E : WeierstrassCurve ℚ).a₁.den * (E : WeierstrassCurve ℚ).a₂.den * (E : WeierstrassCurve ℚ).a₃.den * (E : WeierstrassCurve ℚ).a₄.den * (E : WeierstrassCurve ℚ).a₆.den : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by positivity))) (fun v hv => (carve_5 E hrank L hLf hL hord hSha this htors hShaPos hRpos hnz hreal hbig hcontR hposR hc_nonneg hc_ne hc_im hΩ hReg hcpos hvpos hRdef hqdef hHoist1 hr0 hq0 hreg f hf1 hfa v hv))); rw [map_finprod Ideal.absNorm hfin]; have hc := map_finprod (Nat.castRingHom ℝ) (hfin.fun_comp (map_one Ideal.absNorm)); simp only [Nat.coe_castRingHom] at hc; rw [hc]; simp only [map_pow]; refine ⟨(∏ᶠ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm p.asIdeal : ℚ) ^ ((padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ)) / 12))), (finprod_induction (fun x : ℚ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => zpow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)), ?_⟩; push_cast; rw [div_eq_iff (ne_of_gt (finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)))]; rw [← Rat.cast_pow, finprod_pow (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2]))]; simp only [← zpow_natCast, ← zpow_mul]; refine (fun h12 => ?_) (((fun p => by unfold WeierstrassCurve.minimalDiscriminantExponent; rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ]; rw [map_mul, map_pow, WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), WithZero.log_pow]; rw [Int.toNat_of_nonneg (by rw [neg_nonneg, ← WithZero.log_pow, ← WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), ← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, WithZero.log_le_iff_le_exp ((map_ne_zero _).mpr (by rw [WeierstrassCurve.variableChange_Δ]; exact mul_ne_zero (by simp) (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))), WithZero.exp_zero]; have hgen : ∀ (W0 : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (C : WeierstrassCurve.VariableChange (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), WeierstrassCurve.IsMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (C • W0) → (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))) (C • W0).Δ ≤ 1 := (fun W0 C hmin => by have hi := hmin.val_Δ_maximal.1; simp only [one_smul] at hi; obtain ⟨⟨W', hW'⟩⟩ := hi; have h2 := congrArg WeierstrassCurve.Δ hW'; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h2; rw [h2]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) W'.Δ); apply hgen; exact (WeierstrassCurve.exists_isMinimal _ _).choose_spec)]; rw [sub_neg_eq_add, add_left_comm, nsmul_eq_mul, Nat.cast_ofNat]; refine (Int.dvd_add_right (dvd_mul_right 12 _)).mpr ?_; convert dvd_zero (12 : ℤ) using 1; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; haveI : Fact (Nat.Prime (Ideal.absNorm p.asIdeal)) := ⟨FullBSDQ.ffAbsNormPrime p⟩; rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), map_div₀, map_div₀, WithZero.log_div (by simp [Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero]) (by simp [(WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz])]; simp only [map_intCast, map_natCast]; rw [← map_intCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), ← map_natCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), WithZero.log_exp, WithZero.log_exp, padicValRat.of_int, padicValRat.of_nat]; have hmul : ∀ n : ℤ, n ≠ 0 → (multiplicity (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal (Ideal.span {((n : ℤ) : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)}) : ℤ) = padicValInt (Ideal.absNorm p.asIdeal) n := (fun n hn => by rw [padicValInt, Nat.cast_inj, FullBSDQ.ffAbsNormEq p]; obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) (Rat.HeightOneSpectrum.primesEquiv p).2.one_lt.ne'; haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv p).2⟩; have hv : padicValNat ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) n.natAbs = k := (by rw [hnm, padicValNat.mul (pow_ne_zero _ (Rat.HeightOneSpectrum.primesEquiv p).2.ne_zero) (by rintro rfl; exact hm (dvd_zero _)), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]); have hirr : Irreducible (((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (MulEquiv.irreducible_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv.toMulEquiv).mp (by simpa using PadicInt.irreducible_p); have hmu : IsUnit (((m : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (isUnit_map_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv _).mp (by rw [map_natCast]; exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (Rat.HeightOneSpectrum.primesEquiv p).2).mpr hm))); have hmax : (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal = Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} := hirr.maximalIdeal_eq; have ha := (Int.associated_natAbs n).map (Int.castRingHom (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)); simp only [eq_intCast, Int.cast_natCast] at ha; have hspan : Ideal.span {((n : ℤ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} = (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal ^ k := (by rw [Ideal.span_singleton_eq_span_singleton.mpr ha, hnm, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, Ideal.span_singleton_eq_top.mpr hmu, Ideal.mul_top, hmax]); rw [hspan, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).ne_bot (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).isPrime) k, hv]); rw [hmul _ (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) = (((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℤ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) from (Int.cast_natCast _).symm, hmul _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), padicValInt.of_nat]; ring)) : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), (12 : ℤ) ∣ (padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ))); simp only [Nat.cast_ofNat, Int.ediv_mul_cancel (h12 _)]; rw [show (∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℝ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))) = ((∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ)) : ℚ) : ℝ) from (by have hQfin : (Function.mulSupport fun i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))).Finite := Set.Finite.subset hfin (fun v hv => (by rw [Function.mem_mulSupport] at hv ⊢; intro h1; apply hv; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v = 0 := (by by_contra hne; have htop : (⊤ : Ideal (NumberField.RingOfIntegers ℚ)) ≤ v.asIdeal := (by rw [← Ideal.one_eq_top, ← h1]; exact Ideal.pow_le_self hne); exact v.isPrime.ne_top (top_le_iff.mp htop)); rw [he]; simp)); rw [← Rat.coe_castHom, map_finprod (Rat.castHom ℝ) hQfin]; simp only [Rat.coe_castHom, Rat.cast_zpow, Rat.cast_natCast]), ← Rat.cast_mul, ← Rat.cast_abs, Rat.cast_inj]; rw [← finprod_mul_distrib (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2])) (Set.Finite.subset hfin (fun p hp => fun h => hp (by have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; simp only [] at h; rw [h, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he])))]; have hnz : ∀ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℕ) : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (fun h => i.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)); simp_rw [← zpow_add₀ (hnz _), sub_add_cancel]; (conv_lhs => rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ))]); rw [abs_div, Nat.abs_cast]; field_simp; exact FullBSDQ.ffProdFormula _ (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero); obtain ⟨u, hu0, hu⟩ := h12; refine ⟨u, hu0, ?_⟩; rw [hu, show (1 / 12 : ℝ) = ((12 : ℕ) : ℝ)⁻¹ by norm_num]; exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriod from by unfold WeierstrassCurve.realPeriod; have hΩ : (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) ≠ 0 := (FullBSDTower.realPeriod_pos _ (FullBSDTower.realPeriodIntegrand_integrable _ (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))).ne'; have hap : ∀ p : Nat.Primes, |(((E : WeierstrassCurve ℚ)).LFunction (p : ℕ) : ℝ)| < (p : ℝ) + 1 := (fun p => by have h1 := FullBSDTower.abs_local_ap_le (E : WeierstrassCurve ℚ) ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p); rw [FullBSDTower.residueField_card_symm p] at h1; have h3 := FullBSDTower.LFunction_prime_pow (E : WeierstrassCurve ℚ) p 1; simp only [pow_one] at h3; rw [h3]; linarith [h1]); have h2p : ((((2 : ℕ) : ℝ)) + 1 - (((E : WeierstrassCurve ℚ).LFunction 2 : ℤ) : ℝ)) ≠ 0 := (by have := hap ⟨2, Nat.prime_two⟩; have := abs_lt.mp this; simp only at this; linarith [this.2]); obtain ⟨pM, hpM, -, hmodM⟩ := Nat.exists_prime_gt_modEq_one 1 (show f.level ≠ 0 by have := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level_ge_five f; omega); obtain ⟨δM, hδM, hrelM⟩ := OAI.NumberTheory.Transcendence.MixedTate.Modular.Transport.manin (N := f.level) hpM (by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hmodM) ModularGroup.S; have hMD := hrelM f dvd_rfl; have hne : (f.a pM - ((pM : ℂ) + 1)) ≠ 0 := (by rw [hfa]; intro h0; have h1 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℂ) = (pM : ℂ) + 1 := sub_eq_zero.mp h0; have h2 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℝ) = (pM : ℝ) + 1 := (by exact_mod_cast h1); have h3 := abs_lt.mp (hap ⟨pM, hpM⟩); simp only at h3; linarith [h3.2]); have hsym : OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S f = (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1)) := (eq_div_iff hne).mpr (by rw [mul_comm]; exact hMD); have hQ : ∀ n, ∃ q : ℚ, f.a n = q := (fun n => ⟨(((E : WeierstrassCurve ℚ).LFunction n : ℤ) : ℚ), by rw [hfa]; push_cast; rfl⟩); have hL1 : (L 1).re = ((∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1))).re := (by rw [FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf, hsym]); obtain ⟨r, hr⟩ : ∃ r : ℚ, (L 1).re / (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) = (r : ℝ) := (by rw [hL1]; obtain ⟨q, hq⟩ := hQ pM; rw [hq, show ((q : ℂ) - ((pM : ℂ) + 1)) = (((q - (pM + 1) : ℚ) : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]; have hlist : ∀ l : List (Matrix.SpecialLinearGroup (Fin 2) ℤ), (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum := (fun l => List.rec (motive := fun l => (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum) (fun _ => by have h0 := f.global.pow_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (Subgroup.one_mem (CongruenceSubgroup.Gamma1 f.level)) 0; simpa [OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol] using h0) (fun g l ih h => by rw [List.prod_cons, f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (h g List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; simp [add_comm]) l); have hΔ : ((Finset.univ.toList.map δM).prod) ∈ CongruenceSubgroup.Gamma1 f.level := Subgroup.list_prod_mem (K := CongruenceSubgroup.Gamma1 f.level) (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)); haveI : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois.assembled; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory := OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assemblyStep; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.assemblyStep; have hbar : f.bar = f := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.a_injective (funext fun n => by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a]; obtain ⟨q, hq⟩ := hQ n; rw [hq]; exact map_ratCast _ q); have hconjE : ∀ z : ℂ, (starRingEnd ℂ) (f.eichler z) = f.bar.eichler (-(starRingEnd ℂ) z) := (fun z => by simp [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler, Complex.conj_tsum, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a, ← Complex.exp_conj, map_ofNat]); have hperconj : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = f.eichler (-(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) - f.eichler (UpperHalfPlane.I : ℂ) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period, map_sub, hconjE, hconjE, hbar]; congr 2; simp [Complex.ext_iff]); have hrefl : -(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = (((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) := (by rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]; apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, UpperHalfPlane.coe_specialLinearGroup_apply] <;> ring); have hconjP : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) := (by rw [hperconj, hrefl]; rfl); have hε : (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) ∈ CongruenceSubgroup.Gamma1 f.level := (by rw [CongruenceSubgroup.Gamma1_mem] at hΔ ⊢; simpa using hΔ); have hsum : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod)) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hε, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (Subgroup.mul_mem _ hε hΔ), f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) hε]); obtain ⟨c, hc3⟩ : ∃ c : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have hlink : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := (by rw [← hsum, Complex.add_re, ← hconjP, Complex.conj_re, hL1]; obtain ⟨q0, hq0⟩ := hQ pM; have hnz : (-1 + (q0 : ℝ) - (pM : ℝ)) ≠ 0 := (by intro h0; apply hne; rw [hq0]; have h1 : (q0 : ℂ) = (pM : ℂ) + 1 := (by exact_mod_cast (show (q0 : ℝ) = (pM : ℝ) + 1 by linarith)); rw [h1]; ring); rw [hq0]; simp [Complex.div_re, Complex.normSq_apply]; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList, Complex.re_sum]; simp only [Function.comp_apply]; generalize (∑ x, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM x) f).re) = S; have key : ∀ (S a b : ℝ), (-1 + a - b) ≠ 0 → S * 2 = S * a * (-1 + a - b)⁻¹ * 2 - S * b * (-1 + a - b)⁻¹ * 2 - S * (-1 + a - b)⁻¹ * 2 := (fun S a b h => by field_simp; ring); push_cast; have hY : ((q0 : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by intro h; apply hnz; linarith); field_simp; ring); have him : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).im = 0 := (by rw [← hsum, ← hconjP, Complex.add_im, Complex.conj_im, add_neg_cancel]); obtain ⟨c', hc'⟩ : ∃ c' : ℚ, (((OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re : ℝ) : ℂ) = ((c' : ℝ) : ℂ) * (((2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) : ℝ) : ℂ) := (by obtain ⟨cL, hcL⟩ : ∃ cL : ℚ, (L 1).re = (cL : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by obtain ⟨X, hX1, hlinkX⟩ : ∃ X ∈ CongruenceSubgroup.Gamma1 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := ⟨_, Subgroup.mul_mem _ hε hΔ, hlink⟩; obtain ⟨γ1, hγ1, h0, qa1, hre1⟩ : ∃ γ1 ∈ CongruenceSubgroup.Gamma0 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re ≠ 0 ∧ ∃ qa1 : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re = qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by refine ⟨X, CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1, ?_, (by (try generalize_proofs at *); apply one_Q5_loop_real_period_rational_4 <;> first | assumption | infer_instance)⟩; rw [← OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1, hlinkX]; have hL1p : 0 < (L 1).re := (by have h := hvpos; rw [hr0] at h; simpa using h); obtain ⟨q1, hq1⟩ := hQ pM; have hm : (f.a pM - ((pM : ℂ) + 1)).re ≠ 0 := (by intro h0; apply hne; exact Complex.ext h0 (by simp [hq1])); exact mul_ne_zero two_ne_zero (mul_ne_zero hL1p.ne' hm)); obtain ⟨qr, hqr⟩ := FullBSDQ.S5Period.re_ratio_rat f _ hfa hf1 X γ1 (CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1) hγ1 h0; have hper : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol X f := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1; have hd : (q - ((pM : ℚ) + 1)) ≠ 0 := (fun h => hne (by rw [hq]; exact_mod_cast h)); have hd' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hd); have hre_a : (f.a pM - ((pM : ℂ) + 1)).re = (q : ℝ) - ((pM : ℝ) + 1) := (by rw [hq]; simp); have key : 2 * ((L 1).re * ((q : ℝ) - ((pM : ℝ) + 1))) = (qr : ℝ) * qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [← hre_a, ← hlinkX, hper, hqr, hre1]; ring); refine ⟨qr * qa1 / (2 * (q - ((pM : ℚ) + 1))), ?_⟩; rw [show (((qr * qa1 / (2 * (q - ((pM : ℚ) + 1))) : ℚ) : ℝ)) = (qr : ℝ) * qa1 / (2 * ((q : ℝ) - ((pM : ℝ) + 1))) by push_cast; ring, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hd')]; linear_combination key); obtain ⟨q1, hq1⟩ := hQ pM; refine ⟨2 * cL * (q1 - (pM + 1)), ?_⟩; rw [hlink, hcL, hq1]; push_cast; simp; ring); have hc'' : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = (c' : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by exact_mod_cast hc'); exact ⟨c' / 2, by rw [hc'']; push_cast; ring⟩); have hc2 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [hsum]; exact hc3); have hc1 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h3 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re := (by rw [← hconjP]; exact Complex.conj_re _); rw [Complex.add_re, h3] at hc2; linarith); have hc0 : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (δM i)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h1 := hc1; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList] at h1; rw [Finset.sum_congr rfl (fun i _ => OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i))]; simpa [Function.comp_def] using h1); have hc : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [Finset.sum_congr rfl (fun i _ => (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i)).symm)]; exact hc0); have hq0 : (q - (pM + 1) : ℚ) ≠ 0 := (by intro h0; apply hne; rw [hq]; have h1 : ((q - (pM + 1) : ℚ) : ℂ) = 0 := (by rw [h0]; push_cast; ring); push_cast at h1; exact h1); have hq0' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hq0); exact ⟨c / (q - (pM + 1)), by rw [hc]; push_cast; field_simp [hq0', hΩ, right_ne_zero_of_mul hΩ]⟩); refine ⟨(r.den : ℚ), by exact_mod_cast r.den_nz, r.num, ?_⟩; rw [← FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf]; rw [div_eq_iff hΩ] at hr; have h3 : ((r.den : ℚ) : ℝ) * (r : ℝ) = (r.num : ℝ) := (by exact_mod_cast (by rw [mul_comm]; exact Rat.mul_den_eq_num r)); rw [hr, ← mul_assoc, h3]); obtain ⟨u, hu0, hu⟩ := hu; obtain ⟨cE, hcE, m, hm⟩ := hl; refine ⟨u * cE, mul_ne_zero hu0.ne' hcE, m, ?_⟩; rw [hu]; push_cast; rw [mul_assoc, hm]; ring); obtain ⟨cE, hcE, m, hm⟩ := hpb; have hv := hvpos; rw [hr0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf] at hv; have hcE' : (cE : ℝ) ≠ 0 := (by exact_mod_cast hcE); have hm0 : (m : ℝ) ≠ 0 := (fun h0 => by rw [h0, zero_mul] at hm; exact (ne_of_gt hv) ((mul_eq_zero.mp hm).resolve_left hcE')); refine ⟨cE / (m : ℚ), div_ne_zero hcE (by exact_mod_cast hm0), ?_⟩; push_cast; field_simp; linarith [hm])).1)]; exact (Classical.choose_spec (show ∃ c : ℚ, c ≠ 0 ∧ E.period = (c : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) from by refine (fun hpb => ?_) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * E.period from by unfold WeierstrassCurve.period; rw [Fintype.prod_subsingleton _ Rat.infinitePlace, dif_pos Rat.isReal_infinitePlace]; refine (fun hu hl => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) ^ (1 / 12 : ℝ) = (u : ℝ) from by refine (fun h12 => ?_) (show ∃ u : ℚ, 0 < u ∧ (|(Algebra.norm ℚ (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) : ℝ)| / ((WeierstrassCurve.minimalDiscriminant (E : WeierstrassCurve ℚ)).absNorm : ℝ)) = (u : ℝ) ^ 12 from by rw [Algebra.norm_self, MonoidHom.id_apply]; unfold WeierstrassCurve.minimalDiscriminant; have hfin : Function.HasFiniteMulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.asIdeal ^ WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v) := (Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {(((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((E : WeierstrassCurve ℚ).a₁.den * (E : WeierstrassCurve ℚ).a₂.den * (E : WeierstrassCurve ℚ).a₃.den * (E : WeierstrassCurve ℚ).a₄.den * (E : WeierstrassCurve ℚ).a₆.den : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by positivity))) (fun v hv => (carve_5 E hrank L hLf hL hord hSha this htors hShaPos hRpos hnz hreal hbig hcontR hposR hc_nonneg hc_ne hc_im hΩ hReg hcpos hvpos hRdef hqdef hHoist1 hr0 hq0 hreg f hf1 hfa v hv))); rw [map_finprod Ideal.absNorm hfin]; have hc := map_finprod (Nat.castRingHom ℝ) (hfin.fun_comp (map_one Ideal.absNorm)); simp only [Nat.coe_castRingHom] at hc; rw [hc]; simp only [map_pow]; refine ⟨(∏ᶠ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm p.asIdeal : ℚ) ^ ((padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ)) / 12))), (finprod_induction (fun x : ℚ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => zpow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)), ?_⟩; push_cast; rw [div_eq_iff (ne_of_gt (finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) (fun p => pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) _)))]; rw [← Rat.cast_pow, finprod_pow (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2]))]; simp only [← zpow_natCast, ← zpow_mul]; refine (fun h12 => ?_) (((fun p => by unfold WeierstrassCurve.minimalDiscriminantExponent; rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ]; rw [map_mul, map_pow, WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), WithZero.log_pow]; rw [Int.toNat_of_nonneg (by rw [neg_nonneg, ← WithZero.log_pow, ← WithZero.log_mul (pow_ne_zero 12 ((map_ne_zero _).mpr (by simp))) ((map_ne_zero _).mpr (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)), ← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, WithZero.log_le_iff_le_exp ((map_ne_zero _).mpr (by rw [WeierstrassCurve.variableChange_Δ]; exact mul_ne_zero (by simp) (by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))), WithZero.exp_zero]; have hgen : ∀ (W0 : WeierstrassCurve (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (C : WeierstrassCurve.VariableChange (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), WeierstrassCurve.IsMinimal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (C • W0) → (IsDedekindDomain.HeightOneSpectrum.valuation (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))) (C • W0).Δ ≤ 1 := (fun W0 C hmin => by have hi := hmin.val_Δ_maximal.1; simp only [one_smul] at hi; obtain ⟨⟨W', hW'⟩⟩ := hi; have h2 := congrArg WeierstrassCurve.Δ hW'; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h2; rw [h2]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)) (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) W'.Δ); apply hgen; exact (WeierstrassCurve.exists_isMinimal _ _).choose_spec)]; rw [sub_neg_eq_add, add_left_comm, nsmul_eq_mul, Nat.cast_ofNat]; refine (Int.dvd_add_right (dvd_mul_right 12 _)).mpr ?_; convert dvd_zero (12 : ℤ) using 1; simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; haveI : Fact (Nat.Prime (Ideal.absNorm p.asIdeal)) := ⟨FullBSDQ.ffAbsNormPrime p⟩; rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)), padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), map_div₀, map_div₀, WithZero.log_div (by simp [Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero]) (by simp [(WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz])]; simp only [map_intCast, map_natCast]; rw [← map_intCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), ← map_natCast (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p) (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ p)), IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), WithZero.log_exp, WithZero.log_exp, padicValRat.of_int, padicValRat.of_nat]; have hmul : ∀ n : ℤ, n ≠ 0 → (multiplicity (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal (Ideal.span {((n : ℤ) : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)}) : ℤ) = padicValInt (Ideal.absNorm p.asIdeal) n := (fun n hn => by rw [padicValInt, Nat.cast_inj, FullBSDQ.ffAbsNormEq p]; obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) (Rat.HeightOneSpectrum.primesEquiv p).2.one_lt.ne'; haveI : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv p).2⟩; have hv : padicValNat ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) n.natAbs = k := (by rw [hnm, padicValNat.mul (pow_ne_zero _ (Rat.HeightOneSpectrum.primesEquiv p).2.ne_zero) (by rintro rfl; exact hm (dvd_zero _)), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]); have hirr : Irreducible (((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (MulEquiv.irreducible_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv.toMulEquiv).mp (by simpa using PadicInt.irreducible_p); have hmu : IsUnit (((m : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) := (isUnit_map_iff (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toAlgEquiv.toRingEquiv _).mp (by rw [map_natCast]; exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (Rat.HeightOneSpectrum.primesEquiv p).2).mpr hm))); have hmax : (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal = Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) : ℕ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} := hirr.maximalIdeal_eq; have ha := (Int.associated_natAbs n).map (Int.castRingHom (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)); simp only [eq_intCast, Int.cast_natCast] at ha; have hspan : Ideal.span {((n : ℤ) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p))} = (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).asIdeal ^ k := (by rw [Ideal.span_singleton_eq_span_singleton.mpr ha, hnm, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, Ideal.span_singleton_eq_top.mpr hmu, Ideal.mul_top, hmax]); rw [hspan, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).ne_bot (IsDiscreteValuationRing.maximalIdeal (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)).isPrime) k, hv]); rw [hmul _ (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero), show ((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) = (((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℕ) : ℤ)) : (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ p)) from (Int.cast_natCast _).symm, hmul _ (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz), padicValInt.of_nat]; ring)) : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), (12 : ℤ) ∣ (padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) - (WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p : ℤ))); simp only [Nat.cast_ofNat, Int.ediv_mul_cancel (h12 _)]; rw [show (∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℝ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))) = ((∏ᶠ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ)) : ℚ) : ℝ) from (by have hQfin : (Function.mulSupport fun i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => ((Ideal.absNorm i.asIdeal : ℚ)) ^ ((WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) i : ℤ))).Finite := Set.Finite.subset hfin (fun v hv => (by rw [Function.mem_mulSupport] at hv ⊢; intro h1; apply hv; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) v = 0 := (by by_contra hne; have htop : (⊤ : Ideal (NumberField.RingOfIntegers ℚ)) ≤ v.asIdeal := (by rw [← Ideal.one_eq_top, ← h1]; exact Ideal.pow_le_self hne); exact v.isPrime.ne_top (top_le_iff.mp htop)); rw [he]; simp)); rw [← Rat.coe_castHom, map_finprod (Rat.castHom ℝ) hQfin]; simp only [Rat.coe_castHom, Rat.cast_zpow, Rat.cast_natCast]), ← Rat.cast_mul, ← Rat.cast_abs, Rat.cast_inj]; rw [← finprod_mul_distrib (Set.Finite.subset (Set.Finite.union hfin ((Set.Finite.subset (Ideal.finite_factors (I := Ideal.span {((((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).num * ((WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den : ℤ) : ℤ)) : NumberField.RingOfIntegers ℚ)}) (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast mul_ne_zero (Rat.num_ne_zero.mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero) (by exact_mod_cast (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)).den_nz))) (fun p hp => by by_contra hnd; apply hp; rw [padicValRat, sub_eq_zero]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_right _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Int.cast_dvd_cast _ _ h) (Ideal.absNorm_mem p.asIdeal))))), padicValNat.eq_zero_of_not_dvd (fun h => hnd (Ideal.dvd_span_singleton.mpr (by push_cast; exact Ideal.mul_mem_left _ _ (p.asIdeal.mem_of_dvd (by exact_mod_cast Nat.cast_dvd_cast h) (Ideal.absNorm_mem p.asIdeal)))))])) : Set.Finite {p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) | padicValRat (Ideal.absNorm p.asIdeal) (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ)) ≠ 0})) (fun p hp => by by_contra hno; apply hp; simp only [Set.mem_union, Set.mem_setOf_eq, Function.mem_mulSupport, not_or, not_not] at hno; have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; rw [hno.1, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he, hno.2])) (Set.Finite.subset hfin (fun p hp => fun h => hp (by have he : WeierstrassCurve.minimalDiscriminantExponent (E : WeierstrassCurve ℚ) p = 0 := (by by_contra hne; have hle := Ideal.pow_le_self (I := p.asIdeal) hne; simp only [] at h; rw [h, Ideal.one_eq_top, top_le_iff] at hle; exact p.isPrime.ne_top hle); simp [he])))]; have hnz : ∀ i : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ), ((Ideal.absNorm i.asIdeal : ℕ) : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (fun h => i.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)); simp_rw [← zpow_add₀ (hnz _), sub_add_cancel]; (conv_lhs => rw [← Rat.num_div_den (WeierstrassCurve.Δ (E : WeierstrassCurve ℚ))]); rw [abs_div, Nat.abs_cast]; field_simp; exact FullBSDQ.ffProdFormula _ (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero); obtain ⟨u, hu0, hu⟩ := h12; refine ⟨u, hu0, ?_⟩; rw [hu, show (1 / 12 : ℝ) = ((12 : ℕ) : ℝ)⁻¹ by norm_num]; exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)) (show ∃ cE : ℚ, cE ≠ 0 ∧ ∃ m : ℤ, (cE : ℝ) * ((OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S (⇑f.form)).re) = (m : ℝ) * (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriod from by unfold WeierstrassCurve.realPeriod; have hΩ : (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) ≠ 0 := (FullBSDTower.realPeriod_pos _ (FullBSDTower.realPeriodIntegrand_integrable _ (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero))).ne'; have hap : ∀ p : Nat.Primes, |(((E : WeierstrassCurve ℚ)).LFunction (p : ℕ) : ℝ)| < (p : ℝ) + 1 := (fun p => by have h1 := FullBSDTower.abs_local_ap_le (E : WeierstrassCurve ℚ) ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p); rw [FullBSDTower.residueField_card_symm p] at h1; have h3 := FullBSDTower.LFunction_prime_pow (E : WeierstrassCurve ℚ) p 1; simp only [pow_one] at h3; rw [h3]; linarith [h1]); have h2p : ((((2 : ℕ) : ℝ)) + 1 - (((E : WeierstrassCurve ℚ).LFunction 2 : ℤ) : ℝ)) ≠ 0 := (by have := hap ⟨2, Nat.prime_two⟩; have := abs_lt.mp this; simp only at this; linarith [this.2]); obtain ⟨pM, hpM, -, hmodM⟩ := Nat.exists_prime_gt_modEq_one 1 (show f.level ≠ 0 by have := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.level_ge_five f; omega); obtain ⟨δM, hδM, hrelM⟩ := OAI.NumberTheory.Transcendence.MixedTate.Modular.Transport.manin (N := f.level) hpM (by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hmodM) ModularGroup.S; have hMD := hrelM f dvd_rfl; have hne : (f.a pM - ((pM : ℂ) + 1)) ≠ 0 := (by rw [hfa]; intro h0; have h1 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℂ) = (pM : ℂ) + 1 := sub_eq_zero.mp h0; have h2 : ((((E : WeierstrassCurve ℚ).LFunction pM : ℤ)) : ℝ) = (pM : ℝ) + 1 := (by exact_mod_cast h1); have h3 := abs_lt.mp (hap ⟨pM, hpM⟩); simp only at h3; linarith [h3.2]); have hsym : OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S f = (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1)) := (eq_div_iff hne).mpr (by rw [mul_comm]; exact hMD); have hQ : ∀ n, ∃ q : ℚ, f.a n = q := (fun n => ⟨(((E : WeierstrassCurve ℚ).LFunction n : ℤ) : ℚ), by rw [hfa]; push_cast; rfl⟩); have hL1 : (L 1).re = ((∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f) / (f.a pM - ((pM : ℂ) + 1))).re := (by rw [FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf, hsym]); obtain ⟨r, hr⟩ : ∃ r : ℚ, (L 1).re / (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) = (r : ℝ) := (by rw [hL1]; obtain ⟨q, hq⟩ := hQ pM; rw [hq, show ((q : ℂ) - ((pM : ℂ) + 1)) = (((q - (pM + 1) : ℚ) : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]; have hlist : ∀ l : List (Matrix.SpecialLinearGroup (Fin 2) ℤ), (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum := (fun l => List.rec (motive := fun l => (∀ g ∈ l, g ∈ CongruenceSubgroup.Gamma1 f.level) → OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol l.prod f = (l.map (fun g => OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol g f)).sum) (fun _ => by have h0 := f.global.pow_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (Subgroup.one_mem (CongruenceSubgroup.Gamma1 f.level)) 0; simpa [OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol] using h0) (fun g l ih h => by rw [List.prod_cons, f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) (h g List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; simp [add_comm]) l); have hΔ : ((Finset.univ.toList.map δM).prod) ∈ CongruenceSubgroup.Gamma1 f.level := Subgroup.list_prod_mem (K := CongruenceSubgroup.Gamma1 f.level) (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)); haveI : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois.assembled; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory := OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Theory.assemblyStep; haveI : OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.assemblyStep; have hbar : f.bar = f := OAI.NumberTheory.Transcendence.MixedTate.Modular.GaloisTheory.a_injective (funext fun n => by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a]; obtain ⟨q, hq⟩ := hQ n; rw [hq]; exact map_ratCast _ q); have hconjE : ∀ z : ℂ, (starRingEnd ℂ) (f.eichler z) = f.bar.eichler (-(starRingEnd ℂ) z) := (fun z => by simp [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.eichler, Complex.conj_tsum, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.bar_a, ← Complex.exp_conj, map_ofNat]); have hperconj : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = f.eichler (-(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) - f.eichler (UpperHalfPlane.I : ℂ) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period, map_sub, hconjE, hconjE, hbar]; congr 2; simp [Complex.ext_iff]); have hrefl : -(starRingEnd ℂ) ((((Finset.univ.toList.map δM).prod) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = (((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) • UpperHalfPlane.I : UpperHalfPlane) : ℂ) := (by rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]; apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, UpperHalfPlane.coe_specialLinearGroup_apply] <;> ring); have hconjP : (starRingEnd ℂ) (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) := (by rw [hperconj, hrefl]; rfl); have hε : (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) ∈ CongruenceSubgroup.Gamma1 f.level := (by rw [CongruenceSubgroup.Gamma1_mem] at hΔ ⊢; simpa using hΔ); have hsum : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) = OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod)) := (by rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hε, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (Subgroup.mul_mem _ hε hΔ), f.global.mul_period (OAI.NumberTheory.Transcendence.MixedTate.Modular.invAt _) hε]); obtain ⟨c, hc3⟩ : ∃ c : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have hlink : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := (by rw [← hsum, Complex.add_re, ← hconjP, Complex.conj_re, hL1]; obtain ⟨q0, hq0⟩ := hQ pM; have hnz : (-1 + (q0 : ℝ) - (pM : ℝ)) ≠ 0 := (by intro h0; apply hne; rw [hq0]; have h1 : (q0 : ℂ) = (pM : ℂ) + 1 := (by exact_mod_cast (show (q0 : ℝ) = (pM : ℝ) + 1 by linarith)); rw [h1]; ring); rw [hq0]; simp [Complex.div_re, Complex.normSq_apply]; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList, Complex.re_sum]; simp only [Function.comp_apply]; generalize (∑ x, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM x) f).re) = S; have key : ∀ (S a b : ℝ), (-1 + a - b) ≠ 0 → S * 2 = S * a * (-1 + a - b)⁻¹ * 2 - S * b * (-1 + a - b)⁻¹ * 2 - S * (-1 + a - b)⁻¹ * 2 := (fun S a b h => by field_simp; ring); push_cast; have hY : ((q0 : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by intro h; apply hnz; linarith); field_simp; ring); have him : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).im = 0 := (by rw [← hsum, ← hconjP, Complex.add_im, Complex.conj_im, add_neg_cancel]); obtain ⟨c', hc'⟩ : ∃ c' : ℚ, (((OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re : ℝ) : ℂ) = ((c' : ℝ) : ℂ) * (((2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) : ℝ) : ℂ) := (by obtain ⟨cL, hcL⟩ : ∃ cL : ℚ, (L 1).re = (cL : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by obtain ⟨X, hX1, hlinkX⟩ : ∃ X ∈ CongruenceSubgroup.Gamma1 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X).re = 2 * ((L 1).re * (f.a pM - ((pM : ℂ) + 1)).re) := ⟨_, Subgroup.mul_mem _ hε hΔ, hlink⟩; obtain ⟨γ1, hγ1, h0, qa1, hre1⟩ : ∃ γ1 ∈ CongruenceSubgroup.Gamma0 f.level, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re ≠ 0 ∧ ∃ qa1 : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ1 f).re = qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by refine ⟨X, CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1, ?_, (by (try generalize_proofs at *); apply one_Q5_loop_real_period_rational_4 <;> first | assumption | infer_instance)⟩; rw [← OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1, hlinkX]; have hL1p : 0 < (L 1).re := (by have h := hvpos; rw [hr0] at h; simpa using h); obtain ⟨q1, hq1⟩ := hQ pM; have hm : (f.a pM - ((pM : ℂ) + 1)).re ≠ 0 := (by intro h0; apply hne; exact Complex.ext h0 (by simp [hq1])); exact mul_ne_zero two_ne_zero (mul_ne_zero hL1p.ne' hm)); obtain ⟨qr, hqr⟩ := FullBSDQ.S5Period.re_ratio_rat f _ hfa hf1 X γ1 (CongruenceSubgroup.Gamma1_in_Gamma0 _ hX1) hγ1 h0; have hper : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f X = OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol X f := OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hX1; have hd : (q - ((pM : ℚ) + 1)) ≠ 0 := (fun h => hne (by rw [hq]; exact_mod_cast h)); have hd' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hd); have hre_a : (f.a pM - ((pM : ℂ) + 1)).re = (q : ℝ) - ((pM : ℝ) + 1) := (by rw [hq]; simp); have key : 2 * ((L 1).re * ((q : ℝ) - ((pM : ℝ) + 1))) = (qr : ℝ) * qa1 * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [← hre_a, ← hlinkX, hper, hqr, hre1]; ring); refine ⟨qr * qa1 / (2 * (q - ((pM : ℚ) + 1))), ?_⟩; rw [show (((qr * qa1 / (2 * (q - ((pM : ℚ) + 1))) : ℚ) : ℝ)) = (qr : ℝ) * qa1 / (2 * ((q : ℝ) - ((pM : ℝ) + 1))) by push_cast; ring, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hd')]; linear_combination key); obtain ⟨q1, hq1⟩ := hQ pM; refine ⟨2 * cL * (q1 - (pM + 1)), ?_⟩; rw [hlink, hcL, hq1]; push_cast; simp; ring); have hc'' : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩) * ((Finset.univ.toList.map δM).prod))).re = (c' : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by exact_mod_cast hc'); exact ⟨c' / 2, by rw [hc'']; push_cast; ring⟩); have hc2 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod) + OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = 2 * (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [hsum]; exact hc3); have hc1 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h3 : (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (show Matrix.SpecialLinearGroup (Fin 2) ℤ from ⟨!![(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (((Finset.univ.toList.map δM).prod) : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by have h := ((Finset.univ.toList.map δM).prod).2; rw [Matrix.det_fin_two] at h; rw [Matrix.det_fin_two_of]; linarith⟩)).re = (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f ((Finset.univ.toList.map δM).prod)).re := (by rw [← hconjP]; exact Complex.conj_re _); rw [Complex.add_re, h3] at hc2; linarith); have hc0 : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period f (δM i)).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by have h1 := hc1; rw [OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f hΔ, hlist _ (fun x hx => show x ∈ CongruenceSubgroup.Gamma1 f.level from (by obtain ⟨i, -, hi⟩ := List.mem_map.mp hx; rw [← hi]; exact hδM i)), List.map_map, Finset.sum_map_toList] at h1; rw [Finset.sum_congr rfl (fun i _ => OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i))]; simpa [Function.comp_def] using h1); have hc : (∑ i, OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol (δM i) f).re = (c : ℝ) * (2 * ∫ (x : ℝ), (WeierstrassCurve.map (E : WeierstrassCurve ℚ) (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)).realPeriodIntegrand x) := (by rw [Finset.sum_congr rfl (fun i _ => (OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.period_eq f (hδM i)).symm)]; exact hc0); have hq0 : (q - (pM + 1) : ℚ) ≠ 0 := (by intro h0; apply hne; rw [hq]; have h1 : ((q - (pM + 1) : ℚ) : ℂ) = 0 := (by rw [h0]; push_cast; ring); push_cast at h1; exact h1); have hq0' : ((q : ℝ) - ((pM : ℝ) + 1)) ≠ 0 := (by exact_mod_cast hq0); exact ⟨c / (q - (pM + 1)), by rw [hc]; push_cast; field_simp [hq0', hΩ, right_ne_zero_of_mul hΩ]⟩); refine ⟨(r.den : ℚ), by exact_mod_cast r.den_nz, r.num, ?_⟩; rw [← FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf]; rw [div_eq_iff hΩ] at hr; have h3 : ((r.den : ℚ) : ℝ) * (r : ℝ) = (r.num : ℝ) := (by exact_mod_cast (by rw [mul_comm]; exact Rat.mul_den_eq_num r)); rw [hr, ← mul_assoc, h3]); obtain ⟨u, hu0, hu⟩ := hu; obtain ⟨cE, hcE, m, hm⟩ := hl; refine ⟨u * cE, mul_ne_zero hu0.ne' hcE, m, ?_⟩; rw [hu]; push_cast; rw [mul_assoc, hm]; ring); obtain ⟨cE, hcE, m, hm⟩ := hpb; have hv := hvpos; rw [hr0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, FullBSDQ.Formalizer.PeriodLink.period_link (E : WeierstrassCurve ℚ) f hfa L hLf] at hv; have hcE' : (cE : ℝ) ≠ 0 := (by exact_mod_cast hcE); have hm0 : (m : ℝ) ≠ 0 := (fun h0 => by rw [h0, zero_mul] at hm; exact (ne_of_gt hv) ((mul_eq_zero.mp hm).resolve_left hcE')); refine ⟨cE / (m : ℚ), div_ne_zero hcE (by exact_mod_cast hm0), ?_⟩; push_cast; field_simp; linarith [hm])).2)⟩; refine ⟨(r1 * r2).den, (r1 * r2).den_pos, (r1 * r2).num, ?_⟩; rw [h1, h2]; have key : ((r1 : ℝ) * (r2 : ℝ)) = ((r1 * r2).num : ℝ) / ((r1 * r2).den : ℝ) := (by rw [← Rat.cast_mul, Rat.cast_def]); have hd : ((r1 * r2).den : ℝ) ≠ 0 := (by exact_mod_cast (r1 * r2).den_pos.ne'); have hk : (r1 : ℝ) * (r2 : ℝ) * ((r1 * r2).den : ℝ) = ((r1 * r2).num : ℝ) := (by rw [key]; field_simp); linear_combination E.period * hk) : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, (n : ℝ) * (L 1).re = (m : ℝ) * E.period) (fun n hn => Exists.elim hn.2 (fun m hm => ⟨(m : ℚ) / n, by have hn0 : (n : ℝ) ≠ 0 := (by exact_mod_cast hn.1.ne'); push_cast; first | (field_simp; linarith) | (rw [div_mul_eq_mul_div, eq_div_iff hn0]; linarith) | (rw [div_mul_eq_mul_div, eq_div_iff hn0]; nlinarith [hm])⟩))) : ∃ t : ℚ, (L 1).re = (t : ℝ) * E.period) (fun t ht => ht.trans (congrArg (fun s : ℚ => (s : ℝ) * E.period) (Q4aProof.rat_eq_of_pos_padic t q (by have hv0 := hvpos; simp only [hr0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hv0; rw [ht] at hv0; exact_mod_cast (mul_pos_iff_of_pos_right hΩ).mp hv0) (lt_of_lt_of_eq hRpos (by first | simp only [hRdef, hqdef] | rw [hRdef] | rfl)) (by refine (fun hLp => ?_) (⟨fun _ => t, fun _ _ => rfl, fun p hp => if hdiv : p ∣ (t.num.natAbs * t.den * q.num.natAbs * q.den) then (by first | (have hW := hHoist1; rw [hr0] at hW; simpa [hq0, hreg] using hW) | (have hW := hHoist1; simp only [hr0] at hW; simpa [hr0, hq0, hreg] using hW) | (simpa [hr0, hq0, hreg] using hHoist1) | (have hW := hHoist1; simp [hr0, hq0, hreg] at hW; linarith) | (have hW := hHoist1; simp [hr0, hq0, hreg] at hW; exact hW.resolve_right (ne_of_gt (by assumption))) | (have hW := hHoist1; simp [hr0, hq0, hreg] at hW; exact_mod_cast hW.resolve_right (ne_of_gt (by assumption))) | (have hW := hHoist1; simp [hr0, hq0, hreg] at hW; rcases hW with hA | hA <;> first | exact hA | exact_mod_cast hA | exact absurd hA (ne_of_gt (by assumption))) | (have hW := hHoist1; simp [hr0, hq0, hreg] at hW; exact_mod_cast hW) | refine (by have h1 := hHoist1; rw [hr0, hreg] at h1; simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h1; have htq : (t : ℝ) = (q : ℝ) := mul_right_cancel₀ hΩ.ne' (ht.symm.trans h1); have htq' : t = q := (by exact_mod_cast htq); show padicValRat p t = padicValRat p q; rw [htq'])) else (by show padicValRat p t = padicValRat p q; have h1 : padicValRat p t = 0 := (by simp only [padicValRat]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hdiv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd.mp h) _) _) _)), padicValNat.eq_zero_of_not_dvd (fun h => hdiv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))]; simp); have h2 : padicValRat p q = 0 := (by simp only [padicValRat]; rw [padicValInt.eq_zero_of_not_dvd (fun h => hdiv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) _) _)), padicValNat.eq_zero_of_not_dvd (fun h => hdiv (dvd_mul_of_dvd_right h _))]; simp); rw [h1, h2])⟩ : ∃ Lp : ℕ → ℚ, (∀ p : ℕ, p.Prime → padicValRat p t = padicValRat p (Lp p)) ∧ (∀ p : ℕ, p.Prime → padicValRat p (Lp p) = padicValRat p q)); obtain ⟨Lp, hcmp, hmc⟩ := hLp; intro p hp; rw [hcmp p hp, hmc p hp]))))) else if hr1 : Module.finrank ℤ E.Point = 1 then (Exists.elim ((Exists.elim ((Exists.elim (show ∃ (LD : ℂ → ℂ) (n1 n2 m2 : ℕ) (m1 : ℤ) (ΩD : ℝ), 0 < n1 ∧ 0 < n2 ∧ 0 < m2 ∧ 0 < ΩD ∧ (n1 : ℝ) * (((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) * (LD 1).re) = (m1 : ℝ) * ((E.period * Affine.Point.regulator E) * ΩD) ∧ (n2 : ℝ) * (LD 1).re = (m2 : ℝ) * ΩD from by refine (fun hcap => ?_) ((by obtain ⟨c, hc⟩ : ∃ c : ℚ, ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) = (c : ℝ) * (E.period * Affine.Point.regulator E) := ⟨q, by have hf : ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) = (q : ℝ) * E.period * Affine.Point.regulator E := hHoist1; rw [hf]; ring⟩; exact ⟨fun _ => 1, 1, c, 1, one_pos, one_pos, by simp [hc], by simp⟩) : ∃ (LD : ℂ → ℂ) (ΩD : ℝ) (c s : ℚ), 0 < ΩD ∧ 0 < s ∧ ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) * (LD 1).re = (c : ℝ) * ((E.period * Affine.Point.regulator E) * ΩD) ∧ (LD 1).re = (s : ℝ) * ΩD); obtain ⟨LD, ΩD, c, s, hΩD, hs0, h1, h2⟩ := hcap; have hden : (c.den : ℝ) ≠ 0 := (by positivity); have hsden : (s.den : ℝ) ≠ 0 := (by positivity); have hnum : ((s.num.toNat : ℕ) : ℝ) = (s.num : ℝ) := (by rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hs0.le)]); exact ⟨LD, c.den, s.den, s.num.toNat, c.num, ΩD, Nat.pos_of_ne_zero c.den_nz, Nat.pos_of_ne_zero s.den_nz, Int.lt_toNat.mpr (Rat.num_pos.mpr hs0), hΩD, (by rw [h1, Rat.cast_def]; field_simp), (by rw [hnum, h2, Rat.cast_def]; field_simp)⟩) (fun LD h => by obtain ⟨n1, n2, m2, m1, ΩD, hn1, hn2, hm2, hΩD, e1, e2⟩ := h; have hLD : 0 < (LD 1).re := (by have h2 : (0 : ℝ) < (m2 : ℝ) * ΩD := mul_pos (by exact_mod_cast hm2) hΩD; rw [← e2] at h2; exact pos_of_mul_pos_right h2 (by positivity)); have key : ((n1 : ℝ) * m2 * ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ))) * (LD 1).re = ((m1 : ℝ) * n2 * (E.period * Affine.Point.regulator E)) * (LD 1).re := (by linear_combination (m2 : ℝ) * e1 - ((m1 : ℝ) * (E.period * Affine.Point.regulator E)) * e2); have key2 := mul_right_cancel₀ hLD.ne' key; exact ⟨n1 * m2, Nat.mul_pos hn1 hm2, m1 * n2, by push_cast; linarith [key2]⟩)) : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, (n : ℝ) * ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) = (m : ℝ) * (E.period * Affine.Point.regulator E)) (fun n hn => Exists.elim hn.2 (fun m hm => ⟨(m : ℚ) / n, by have hn0 : (n : ℝ) ≠ 0 := (by exact_mod_cast hn.1.ne'); push_cast; first | (field_simp; linarith) | (rw [mul_assoc, div_mul_eq_mul_div, eq_div_iff hn0]; linarith) | (rw [mul_assoc, div_mul_eq_mul_div, eq_div_iff hn0]; nlinarith [hm])⟩))) : ∃ t : ℚ, (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) = (t : ℝ) * E.period * Affine.Point.regulator E) (fun t ht => ht.trans (congrArg (fun s : ℚ => (s : ℝ) * E.period * Affine.Point.regulator E) (Q4aProof.rat_eq_of_pos_padic t q (by have hv0 := hvpos; rw [ht] at hv0; exact_mod_cast (mul_pos_iff_of_pos_right hΩ).mp ((mul_pos_iff_of_pos_right hReg).mp hv0)) (lt_of_lt_of_eq hRpos (by first | simp only [hRdef, hqdef] | rw [hRdef] | rfl)) (by refine (fun hLp => ?_) (⟨fun _ => t, fun _ _ => rfl, fun p _ => congrArg (padicValRat p) (by have hf : (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) = (q : ℝ) * period E * Affine.Point.regulator E := hHoist1; have h2 : (t : ℝ) * (period E * Affine.Point.regulator E) = (q : ℝ) * (period E * Affine.Point.regulator E) := (by rw [← mul_assoc, ← mul_assoc, ← ht, hf]); exact_mod_cast mul_right_cancel₀ (mul_pos hΩ hReg).ne' h2 : t = q)⟩ : ∃ Lp : ℕ → ℚ, (∀ p : ℕ, p.Prime → padicValRat p t = padicValRat p (Lp p)) ∧ (∀ p : ℕ, p.Prime → padicValRat p (Lp p) = padicValRat p q)); obtain ⟨Lp, hcmp, hmc⟩ := hLp; intro p hp; rw [hcmp p hp, hmc p hp]))))) else (Exists.elim ((Exists.elim ((Exists.elim (show ∃ (LD : ℂ → ℂ) (n1 n2 m2 : ℕ) (m1 : ℤ) (ΩD : ℝ), 0 < n1 ∧ 0 < n2 ∧ 0 < m2 ∧ 0 < ΩD ∧ (n1 : ℝ) * (((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) * (LD 1).re) = (m1 : ℝ) * ((E.period * Affine.Point.regulator E) * ΩD) ∧ (n2 : ℝ) * (LD 1).re = (m2 : ℝ) * ΩD from by refine (fun hcap => ?_) ((by obtain ⟨c, hc⟩ : ∃ c : ℚ, ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) = (c : ℝ) * (E.period * Affine.Point.regulator E) := ⟨q, by have hf : ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) = (q : ℝ) * E.period * Affine.Point.regulator E := hHoist1; rw [hf]; ring⟩; exact ⟨fun _ => 1, 1, c, 1, one_pos, one_pos, by simp [hc], by simp⟩) : ∃ (LD : ℂ → ℂ) (ΩD : ℝ) (c s : ℚ), 0 < ΩD ∧ 0 < s ∧ ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) * (LD 1).re = (c : ℝ) * ((E.period * Affine.Point.regulator E) * ΩD) ∧ (LD 1).re = (s : ℝ) * ΩD); obtain ⟨LD, ΩD, c, s, hΩD, hs0, h1, h2⟩ := hcap; have hden : (c.den : ℝ) ≠ 0 := (by positivity); have hsden : (s.den : ℝ) ≠ 0 := (by positivity); have hnum : ((s.num.toNat : ℕ) : ℝ) = (s.num : ℝ) := (by rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hs0.le)]); exact ⟨LD, c.den, s.den, s.num.toNat, c.num, ΩD, Nat.pos_of_ne_zero c.den_nz, Nat.pos_of_ne_zero s.den_nz, Int.lt_toNat.mpr (Rat.num_pos.mpr hs0), hΩD, (by rw [h1, Rat.cast_def]; field_simp), (by rw [hnum, h2, Rat.cast_def]; field_simp)⟩) (fun LD h => by obtain ⟨n1, n2, m2, m1, ΩD, hn1, hn2, hm2, hΩD, e1, e2⟩ := h; have hLD : 0 < (LD 1).re := (by have h2 : (0 : ℝ) < (m2 : ℝ) * ΩD := mul_pos (by exact_mod_cast hm2) hΩD; rw [← e2] at h2; exact pos_of_mul_pos_right h2 (by positivity)); have key : ((n1 : ℝ) * m2 * ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ))) * (LD 1).re = ((m1 : ℝ) * n2 * (E.period * Affine.Point.regulator E)) * (LD 1).re := (by linear_combination (m2 : ℝ) * e1 - ((m1 : ℝ) * (E.period * Affine.Point.regulator E)) * e2); have key2 := mul_right_cancel₀ hLD.ne' key; exact ⟨n1 * m2, Nat.mul_pos hn1 hm2, m1 * n2, by push_cast; linarith [key2]⟩)) : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, (n : ℝ) * ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) = (m : ℝ) * (E.period * Affine.Point.regulator E)) (fun n hn => Exists.elim hn.2 (fun m hm => ⟨(m : ℚ) / n, by have hn0 : (n : ℝ) ≠ 0 := (by exact_mod_cast hn.1.ne'); push_cast; first | (field_simp; linarith) | (rw [mul_assoc, div_mul_eq_mul_div, eq_div_iff hn0]; linarith) | (rw [mul_assoc, div_mul_eq_mul_div, eq_div_iff hn0]; nlinarith [hm])⟩))) : ∃ t : ℚ, (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) = (t : ℝ) * E.period * Affine.Point.regulator E) (fun t ht => ht.trans (congrArg (fun s : ℚ => (s : ℝ) * E.period * Affine.Point.regulator E) (Q4aProof.rat_eq_of_pos_padic t q (by have hv0 := hvpos; rw [ht] at hv0; exact_mod_cast (mul_pos_iff_of_pos_right hΩ).mp ((mul_pos_iff_of_pos_right hReg).mp hv0)) (lt_of_lt_of_eq hRpos (by first | simp only [hRdef, hqdef] | rw [hRdef] | rfl)) (by refine (fun hLp => ?_) (⟨fun _ => t, fun _ _ => rfl, fun p _ => congrArg (padicValRat p) (by have hf : (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) = (q : ℝ) * period E * Affine.Point.regulator E := hHoist1; have h2 : (t : ℝ) * (period E * Affine.Point.regulator E) = (q : ℝ) * (period E * Affine.Point.regulator E) := (by rw [← mul_assoc, ← mul_assoc, ← ht, hf]); exact_mod_cast mul_right_cancel₀ (mul_pos hΩ hReg).ne' h2 : t = q)⟩ : ∃ Lp : ℕ → ℚ, (∀ p : ℕ, p.Prime → padicValRat p t = padicValRat p (Lp p)) ∧ (∀ p : ℕ, p.Prime → padicValRat p (Lp p) = padicValRat p q)); obtain ⟨Lp, hcmp, hmc⟩ := hLp; intro p hp; rw [hcmp p hp, hmc p hp])))))); exact_mod_cast hreal)
  -- ... and the p-part formula at every prime p
  have hp : ∀ p : ℕ, p.Prime → padicValRat p q = padicValRat p R := fun p _ => by first | rfl | simp only [hqdef, hRdef]
  have hqpos : 0 < q := by
    -- Q3: c > 0. L has no zero right of Re s = 1, L(σ) is real for real σ, L(σ) → 1 as σ → ∞,
    -- so L(σ) > 0 on (1, ∞) (intermediate values); c = lim L(σ)/(σ-1)^r over σ ↓ 1 is ≥ 0 and ≠ 0.
    have hre := congrArg Complex.re hq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re,
      Complex.ratCast_im, mul_zero, sub_zero, zero_mul] at hre
    have : (0 : ℝ) < q * E.period * Affine.Point.regulator E := by rw [← hre]; exact hcpos
    have hq' : (0 : ℝ) < q := by
      by_contra h
      push_neg at h
      nlinarith [mul_pos hΩ hReg, mul_nonpos_of_nonpos_of_nonneg h (mul_pos hΩ hReg).le]
    exact_mod_cast hq'
  -- two positive rationals with equal valuation at every prime are equal
  have key : ∀ x : ℚ, 0 < x → (∀ p : ℕ, p.Prime → padicValRat p x = 0) → x = 1 := by
    intro x hx hv
    have hnum0 : x.num ≠ 0 := Rat.num_ne_zero.mpr hx.ne'
    have hval : ∀ p : ℕ, p.Prime → padicValNat p x.num.natAbs = padicValNat p x.den := by
      intro p hp'
      haveI := Fact.mk hp'
      have h := hv p hp'
      rw [← Rat.num_div_den x, padicValRat.div (by exact_mod_cast hnum0) (by exact_mod_cast x.den_nz),
        padicValRat.of_int, padicValRat.of_nat] at h
      simp only [padicValInt] at h
      omega
    have hnum : x.num.natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp', hpd⟩ := Nat.exists_prime_and_dvd hne
      haveI := Fact.mk hp'
      have hpden : ¬ p ∣ x.den := fun hd => hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced hpd hd)
      have h1 := hval p hp'
      rw [padicValNat.eq_zero_of_not_dvd hpden] at h1
      have := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hnum0) hpd
      omega
    have hden : x.den = 1 := by
      by_contra hne
      obtain ⟨p, hp', hpd⟩ := Nat.exists_prime_and_dvd hne
      haveI := Fact.mk hp'
      have hpnum : ¬ p ∣ x.num.natAbs := fun hd => hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced hd hpd)
      have h1 := hval p hp'
      rw [padicValNat.eq_zero_of_not_dvd hpnum] at h1
      have := one_le_padicValNat_of_dvd x.den_nz hpd
      omega
    have hnum1 : x.num = 1 := by
      have := Rat.num_pos.mpr hx
      omega
    rw [← Rat.num_div_den x, hnum1, hden]; norm_num
  have hqR : q = R := by
    have h1 := key (q / R) (div_pos hqpos hRpos) (fun p hp' => by
      haveI := Fact.mk hp'
      rw [padicValRat.div hqpos.ne' hRpos.ne', hp p hp', sub_self])
    exact (div_eq_one_iff_eq hRpos.ne').mp h1
  rw [hq, hqR]
  unfold NumberField.bsdQuotient
  rw [NumberField.discr_rat, hRdef]
  try rw [hqdef]
  push_cast
  simp only [abs_one, Real.sqrt_one, mul_one, Complex.ofReal_one, Nat.cast_one, inv_one]
  ring_nf
  all_goals norm_num

end FullBSDQ

#print axioms Q4aProof.add_eq_smul_of_not_equiv
#print axioms Q4aProof.exists_isUnit_of_nonsingular_residue
#print axioms FullBSDQ.fullBSD_Q
