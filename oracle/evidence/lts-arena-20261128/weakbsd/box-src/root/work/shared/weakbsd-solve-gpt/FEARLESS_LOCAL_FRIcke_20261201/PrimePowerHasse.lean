import WeightedHeatJets
/-! Global elementary Fourier bound from the audited local Hasse bound. -/
namespace FearlessLinearHasse
open NumberField IsDedekindDomain ArithmeticFunction
private lemma residue_card (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

theorem prime_power_hasse (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    |(E.LFunction (p^k):ℝ)| ≤ (k+1:ℝ)*(Real.sqrt (p:ℝ))^k := by
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let G (v : HeightOneSpectrum (𝓞 ℚ)) := (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let P : Nat.Primes := ⟨p,hp⟩
  let e : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  let v : HeightOneSpectrum (𝓞 ℚ) := e.symm P
  have hv : q v = p := congrArg (fun x : Nat.Primes => (x:ℕ)) (e.apply_symm_apply P)
  have hq : ∀ u, (q u).Prime := fun u => (Rat.HeightOneSpectrum.primesEquiv u).2
  have hqi : Function.Injective q := fun a b h => Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  letI : Northcott q := by
    have h : q = fun v : HeightOneSpectrum (𝓞 ℚ) => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by
      funext v; exact (residue_card v).symm
    rw [h]; exact BSDResearch.local_card_northcott
  have hG : ∀ u, (G u).constantCoeff = 1 := fun u => by simp [G,WeierstrassCurve.localPowerSeries]
  have he : E.LFunction = eulerProduct (fun u => ofPowerSeries (q u) (G u)) := by
    unfold WeierstrassCurve.LFunction
    congr 1
    funext u
    unfold WeierstrassCurve.localEulerFactor
    rw [residue_card u]
  have hcoeff := FearlessEuler.euler_at_prime q G hq hqi hG v k
  rw [← he,hv] at hcoeff
  letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := ℚ)).toEquiv
  have hlocal := BSDResearch.local_coefficient_hasse (R := v.adicCompletionIntegers ℚ) (E.baseChange (v.adicCompletion ℚ)) k
  change |((G v).coeff k : ℝ)| ≤ _ at hlocal
  rw [residue_card v, show (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p from hv] at hlocal
  rw [hcoeff]
  exact hlocal

#print axioms prime_power_hasse
end FearlessLinearHasse
