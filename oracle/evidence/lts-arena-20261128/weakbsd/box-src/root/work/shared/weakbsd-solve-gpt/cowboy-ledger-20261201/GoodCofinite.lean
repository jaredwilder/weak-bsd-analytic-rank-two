import PrimeOnlyClose
import GPTMordellWeilAudit
/-! All rational elliptic curves have good reduction outside a finite set.
The minimal-model comparison is adapted from Claude's audited E32 library. -/
namespace CowboySymSquare
open NumberField IsDedekindDomain IsDiscreteValuationRing IsLocalRing
open FearlessGlobalRecurrence Campaign3Inverse
open scoped Classical

theorem minimal_unit (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [hW : WeierstrassCurve.IsIntegral R W]
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (W.minimal R).Δ = 1 := by
  let D := (W.exists_isMinimal R).choose
  have hback : D⁻¹ • W.minimal R = W := by
    change D⁻¹ • (D • W) = W
    rw [smul_smul, inv_mul_cancel, one_smul]
  have hmin : WeierstrassCurve.IsMinimal R (W.minimal R) := inferInstance
  have hle : HeightOneSpectrum.valuation K (maximalIdeal R) (W.minimal R).Δ ≤ 1 := by
    have := (WeierstrassCurve.valuation_Δ_aux R (W.minimal R)).2
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at this
  have hge := hmin.val_Δ_maximal.2 (j := D⁻¹) (by change WeierstrassCurve.IsIntegral R (D⁻¹ • W.minimal R); rw [hback]; exact hW)
  have h1 : WeierstrassCurve.valuation_Δ_aux R (D⁻¹ • W.minimal R) = ⟨1,le_rfl⟩ := by
    rw [hback]; ext; rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,hΔ]
  have h2 : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W.minimal R) =
      ⟨HeightOneSpectrum.valuation K (maximalIdeal R) (W.minimal R).Δ,hle⟩ := by
    rw [one_smul]; ext; rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
  have key : WeierstrassCurve.valuation_Δ_aux R (D⁻¹ • W.minimal R) ≤
      WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W.minimal R) := by
    by_contra hcon
    push_neg at hcon
    exact absurd (lt_of_lt_of_le hcon (hge hcon.le)) (lt_irrefl _)
  rw [h1,h2] at key
  exact le_antisymm hle (by simpa using key)

theorem local_lift (v : Place) (x : ℚ) (hx : v.valuation ℚ x ≤ 1) :
    ∃ r : v.adicCompletionIntegers ℚ,
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) r =
        algebraMap ℚ (v.adicCompletion ℚ) x := by
  have hmem : algebraMap ℚ (v.adicCompletion ℚ) x ∈ v.adicCompletionIntegers ℚ := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    have he : Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) = v.valuation ℚ x :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
    rw [he]; exact hx
  exact ⟨⟨_,hmem⟩,rfl⟩

theorem local_unit (v : Place) (x : ℚ) (hx : v.valuation ℚ x = 1) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ))
      (algebraMap ℚ (v.adicCompletion ℚ) x) = 1 := by
  obtain ⟨r,hr⟩ := local_lift v x hx.le
  have hu : IsUnit r := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    change Valued.v (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) r) = 1
    rw [hr]
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x).trans hx
  rw [← hr,HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_eq_one_iff]
  intro hm
  exact (IsLocalRing.mem_maximalIdeal _).mp hm hu

def Exceptional (E : WeierstrassCurve ℚ) : Set Place :=
  {v | v.valuation ℚ E.Δ ≠ 1} ∪ HeightOneSpectrum.Support (𝓞 ℚ) E.a₁ ∪
    HeightOneSpectrum.Support (𝓞 ℚ) E.a₂ ∪ HeightOneSpectrum.Support (𝓞 ℚ) E.a₃ ∪
    HeightOneSpectrum.Support (𝓞 ℚ) E.a₄ ∪ HeightOneSpectrum.Support (𝓞 ℚ) E.a₆

theorem exceptional_finite (E : WeierstrassCurve ℚ) [E.IsElliptic] : (Exceptional E).Finite := by
  unfold Exceptional
  exact (((((HeightOneSpectrum.finite_setOf_valuation_ne_one E.isUnit_Δ.ne_zero).union
    (HeightOneSpectrum.Support.finite _ _)).union (HeightOneSpectrum.Support.finite _ _)).union
      (HeightOneSpectrum.Support.finite _ _)).union (HeightOneSpectrum.Support.finite _ _)).union
        (HeightOneSpectrum.Support.finite _ _)

theorem good_off_exceptional (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime)
    (hv : place p hp ∉ Exceptional E) : good E p hp := by
  let v := place p hp
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W := E.baseChange K
  change v ∉ Exceptional E at hv
  have h : v.valuation ℚ E.Δ = 1 ∧ v.valuation ℚ E.a₁ ≤ 1 ∧
      v.valuation ℚ E.a₂ ≤ 1 ∧ v.valuation ℚ E.a₃ ≤ 1 ∧
      v.valuation ℚ E.a₄ ≤ 1 ∧ v.valuation ℚ E.a₆ ≤ 1 := by
    simpa [Exceptional,HeightOneSpectrum.Support,not_or,not_lt, and_assoc] using hv
  haveI : WeierstrassCurve.IsIntegral R W :=
    WeierstrassCurve.isIntegral_of_exists_lift R (local_lift v _ h.2.1)
      (local_lift v _ h.2.2.1) (local_lift v _ h.2.2.2.1)
      (local_lift v _ h.2.2.2.2.1) (local_lift v _ h.2.2.2.2.2)
  have hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1 := by
    change HeightOneSpectrum.valuation K (maximalIdeal R) (E.map (algebraMap ℚ K)).Δ = 1
    rw [WeierstrassCurve.map_Δ]
    exact local_unit v _ h.1
  exact ⟨minimal_unit R W hΔ⟩

theorem bad_primes_finite (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    {p : Nat.Primes | ¬good E p.val p.prop}.Finite := by
  let f : Nat.Primes → Place := fun p => place p.val p.prop
  have hi : Function.Injective f := Rat.HeightOneSpectrum.primesEquiv.symm.injective
  apply ((exceptional_finite E).preimage hi.injOn).subset
  intro p hp
  change place p.val p.prop ∈ Exceptional E
  by_contra hn
  exact hp (good_off_exceptional E p.val p.prop hn)

#print axioms minimal_unit
#print axioms local_lift
#print axioms local_unit
#print axioms exceptional_finite
#print axioms good_off_exceptional
#print axioms bad_primes_finite
end CowboySymSquare
