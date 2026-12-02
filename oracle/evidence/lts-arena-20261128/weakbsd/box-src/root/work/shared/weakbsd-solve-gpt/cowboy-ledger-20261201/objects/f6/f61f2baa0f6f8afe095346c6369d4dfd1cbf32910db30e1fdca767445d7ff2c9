import FearlessGlobalRecurrence
import PrimeLog
/-! Construct the elliptic Dirichlet inverse from its local Euler polynomials.
Dependencies: credited Fearless global Euler recurrence and Campaign2. -/
namespace Campaign3Inverse
open NumberField IsDedekindDomain ArithmeticFunction PowerSeries
open scoped Classical
abbrev Place := HeightOneSpectrum (𝓞 ℚ)
noncomputable def q (v : Place) : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
theorem qprime (v : Place) : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
theorem qinjective : Function.Injective q := fun a b h =>
  Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
theorem qcard (v : Place) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = q v := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  rfl
noncomputable instance : Northcott q := by
  have he : q = fun v : Place => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    funext fun v => (qcard v).symm
  rw [he]
  exact BSDResearch.local_card_northcott
noncomputable def pol (E : WeierstrassCurve ℚ) (v : Place) : PowerSeries ℤ :=
  (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)
noncomputable def ser (E : WeierstrassCurve ℚ) (v : Place) : PowerSeries ℤ :=
  (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
theorem pol_const (E : WeierstrassCurve ℚ) (v : Place) :
    (pol E v).constantCoeff = 1 := by
  unfold pol WeierstrassCurve.localPolynomial
  split_ifs <;> simp
theorem ser_const (E : WeierstrassCurve ℚ) (v : Place) :
    (ser E v).constantCoeff = 1 := by simp [ser,WeierstrassCurve.localPowerSeries]
theorem local_inverse (E : WeierstrassCurve ℚ) (v : Place) :
    ser E v * pol E v = 1 := by
  unfold ser WeierstrassCurve.localPowerSeries
  exact PowerSeries.invOfUnit_mul _ _ (pol_const E v)
noncomputable def inverse (E : WeierstrassCurve ℚ) : ArithmeticFunction ℤ :=
  eulerProduct (fun v : Place => ofPowerSeries (q v) (pol E v))
theorem inverse_mult (E : WeierstrassCurve ℚ) : (inverse E).IsMultiplicative := by
  apply isMultiplicative_eulerProduct
  intro v
  apply isMultiplicative_ofPowerSeries_of_isPrimePow
  · exact ⟨q v,1,(Nat.prime_iff).mp (qprime v),by decide,by simp⟩
  · exact pol_const E v
theorem actual_euler (E : WeierstrassCurve ℚ) :
    E.LFunction = eulerProduct (fun v : Place => ofPowerSeries (q v) (ser E v)) := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  unfold WeierstrassCurve.localEulerFactor
  rw [qcard]
  rfl
theorem inverse_prime_power (E : WeierstrassCurve ℚ) (v : Place) (k : ℕ) :
    inverse E ((q v)^k) = (pol E v).coeff k :=
  FearlessEuler.euler_at_prime q (pol E) qprime qinjective (pol_const E) v k
theorem global_inverse (E : WeierstrassCurve ℚ) : E.LFunction * inverse E = 1 := by
  have hmul := (GPT62RationalEulerMult.elliptic_euler_mult E).mul (inverse_mult E)
  apply (hmul.eq_iff_eq_on_prime_powers _ _ ArithmeticFunction.isMultiplicative_one).mpr
  intro p k hp
  let v : Place := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p,hp⟩ : Nat.Primes)
  have hv : q v = p := congrArg (fun x : Nat.Primes => (x:ℕ))
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
  rw [← hv]
  calc
    _ = (ofPowerSeries (q v) (ser E v) * ofPowerSeries (q v) (pol E v)) ((q v)^k) := by
      apply FearlessEuler.mul_restriction (q v) (qprime v)
      · intro j
        rw [actual_euler, FearlessEuler.euler_at_prime q (ser E) qprime qinjective (ser_const E),
          ofPowerSeries_apply_pow (qprime v).one_lt]
      · intro j
        rw [inverse_prime_power,ofPowerSeries_apply_pow (qprime v).one_lt]
    _ = _ := by rw [← map_mul,local_inverse,map_one]
#print axioms global_inverse
#print axioms inverse_mult
#print axioms inverse_prime_power
end Campaign3Inverse
