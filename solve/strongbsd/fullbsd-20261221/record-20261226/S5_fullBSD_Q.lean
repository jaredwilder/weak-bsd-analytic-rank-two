import Mathlib
import OAI.NumberTheory.BSD.WeakBSD
import OAI.NumberTheory.ShaFiniteness.Comparator
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# FROZEN 2026-12-21: strong Birch and Swinnerton-Dyer over ℚ, every elliptic curve

/solve "strong bsd" (operator, 2026-12-21). Statement character-identical to the 12-11 freeze:
`theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E`.

Environment: openai/math `lean/` (Lean v4.34.1, Mathlib d13f23b7).
* `HasseWeil.HasMeromorphicContinuation`, `NumberField.WeakBSD`: OpenAI's own copy, word for word the
  FormalConjectures text (ComparatorChallenges/BSD.lean).
* `Affine.tateShafarevich`: OpenAI's comparator definition (ComparatorChallenges/ShaFiniteness.lean).
* `period`, `minimalDiscriminant`, `regulator`, `tamagawaProduct`, `bsdQuotient`, `StrongBSD`:
  FormalConjectures commit 3858303e, verbatim (FormalConjecturesForMathlib/AlgebraicGeometry/
  EllipticCurve/{MinimalDiscriminant,GlobalPeriod,Regulator,Tamagawa}.lean, FormalConjectures/
  Millennium/BSD.lean).
* `Module.Finite ℤ E.Point`: TauCeti's Mordell–Weil theorem `Affine.fg_point_of_numberField`.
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

open WeierstrassCurve HasseWeil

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

theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  -- order = rank: OpenAI's kernel-checked weak BSD over ℚ (standard axioms)
  obtain ⟨L, hL, hord⟩ := WeierstrassCurve.Affine.Rat.weakBSD E
  -- Sha finite: OpenAI's kernel-checked finiteness over ℚ
  have hSha : Finite E.tateShafarevich := WeierstrassCurve.Affine.Rat.finite_tateShafarevich E
  refine ⟨L, hL, hord, hSha, ?_⟩
  -- the trailing coefficient is the limit of L(s)/(s-1)^r at s = 1
  have hlim : Filter.Tendsto (fun s => L s / (s - 1) ^ Module.finrank ℤ E.Point)
      (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (meromorphicTrailingCoeffAt L 1)) := by
    simpa [hord, smul_eq_mul, div_eq_inv_mul] using
      (hL.1 1).tendsto_nhds_meromorphicTrailingCoeffAt
  -- every factor of the BSD quotient is a genuine positive number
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
  -- uniqueness of limits: the leading coefficient is the BSD limit
  refine tendsto_nhds_unique hlim ?_
  rcases Nat.eq_zero_or_pos (Module.finrank ℤ E.Point) with hr | hr
  · -- R1a: rank 0. L(E,1) = Ω·|Sha|·∏c_p / |E_tors|²  (Reg = 1, √|disc ℚ| = 1)
    have hcont : ContinuousAt L 1 :=
      (hL.1 1).continuousAt_of_meromorphicOrderAt_nonneg (by rw [hord, hr]; simp)
    have hreg : Affine.Point.regulator E = 1 := by
      unfold Affine.Point.regulator
      have hq0 : Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = 0 := by
        have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ E.Point)
        omega
      haveI : IsEmpty (Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))) := by
        rw [hq0]; infer_instance
      simp [Matrix.det_isEmpty]
    -- Manin–Drinfeld: L(E,1)/Ω is rational (modular symbol {0, i∞} of the newform of E)
    obtain ⟨q, hq⟩ : ∃ q : ℚ, L 1 = (q : ℂ) * (E.period : ℂ) := ?R1a1_manin_drinfeld
    -- the p-part of BSD at every prime p (Kato + Skinner–Urban + BSTW for good p; the rest named)
    have hp : ∀ p : ℕ, p.Prime → padicValRat p q =
        padicValRat p ((Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct : ℚ) /
          (Nat.card (AddCommGroup.torsion E.Point) : ℚ) ^ 2) := ?R1a2_every_p_part
    have hqpos : 0 < q := ?R1a3_central_value_positive
    have hRpos : 0 < ((Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct : ℚ) /
        (Nat.card (AddCommGroup.torsion E.Point) : ℚ) ^ 2) := ?R1a4_quotient_positive
    -- two positive rationals with the same valuation at every prime are equal
    have hqeq : q = (Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct : ℚ) /
        (Nat.card (AddCommGroup.torsion E.Point) : ℚ) ^ 2 := by
      have key : ∀ x : ℚ, 0 < x → (∀ p : ℕ, p.Prime → padicValRat p x = 0) → x = 1 := by
        intro x hx hv
        have hnum : x.num.natAbs = 1 := by
          by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hpden : ¬ p ∣ x.den := fun hd =>
            hp.one_lt.ne' (Nat.eq_one_of_self_dvd_of_coprime x.reduced hpd hd)
          have h1 := hv p hp
          rw [padicValRat.of_int_div_nat (p := p) x.num x.den |>.symm.trans (by rw [Rat.num_div_den])] at h1
          have hvnum : 0 < padicValInt p x.num :=
            padicValInt.pos_of_dvd (Rat.num_ne_zero.mpr hx.ne') (Int.natCast_dvd.mpr hpd)
          have hvden : padicValNat p x.den = 0 := padicValNat.eq_zero_of_not_dvd hpden
          simp [padicValRat.div, Rat.num_ne_zero.mpr hx.ne', x.den_nz, hvden] at h1
          omega
        have hden : x.den = 1 := by
          by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hpnum : ¬ (p : ℤ) ∣ x.num := fun hd =>
            hp.one_lt.ne' (Nat.eq_one_of_self_dvd_of_coprime x.reduced (Int.natCast_dvd.mp hd) hpd)
          have h1 := hv p hp
          have hvden : 0 < padicValNat p x.den := padicValNat.pos_of_dvd (Nat.pos_of_ne_zero x.den_nz) hpd
          have hvnum : padicValInt p x.num = 0 := padicValInt.eq_zero_of_not_dvd hpnum
          rw [← Rat.num_div_den x, padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr hx.ne')
            (by exact_mod_cast x.den_nz)] at h1
          simp [padicValRat.of_int, padicValRat.of_nat, hvnum] at h1
          omega
        have hnumpos : 0 < x.num := Rat.num_pos.mpr hx
        rw [← Rat.num_div_den x, hden]
        have : x.num = 1 := by omega
        simp [this]
      have hdiv := key (q / _) (div_pos hqpos hRpos) (fun p hp' => by
        rw [padicValRat.div hqpos.ne' hRpos.ne', hp p hp', sub_self])
      field_simp at hdiv
      linarith [hdiv]
    simp only [hr, pow_zero, div_one]
    have hval : L 1 = (NumberField.bsdQuotient E : ℂ) := by
      rw [hq, hqeq]
      unfold NumberField.bsdQuotient
      rw [hreg, NumberField.discr_rat]
      push_cast
      simp only [abs_one, Real.sqrt_one, one_mul, mul_one]
      ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · -- R1b/R2: rank ≥ 1. Taylor coefficient L^(r)(1)/r! against Ω·Reg·|Sha|·∏c_p/|E_tors|²
    have han : AnalyticAt ℂ L 1 :=
      (hL.1 1).analyticAt_of_meromorphicOrderAt_nonneg (by rw [hord]; simp)
    have htaylor : meromorphicTrailingCoeffAt L 1 =
        iteratedDeriv (Module.finrank ℤ E.Point) L 1 / (Module.finrank ℤ E.Point).factorial :=
      ?R1b_taylor_trailing_coeff
    have hGZK : iteratedDeriv (Module.finrank ℤ E.Point) L 1 / (Module.finrank ℤ E.Point).factorial =
        (NumberField.bsdQuotient E : ℂ) := ?R1c_higher_rank_leading_term
    rw [← hGZK, ← htaylor]
    exact hlim

end FullBSDQ
