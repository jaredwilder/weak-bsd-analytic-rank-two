import FearlessEuler
import GPTAbsoluteConvergenceAudit
import FearlessRecurrence
import GPT62RationalEulerMult
/-! Exact global prime-power recurrence for rational elliptic Euler coefficients. -/
namespace FearlessGlobalRecurrence
open NumberField IsDedekindDomain ArithmeticFunction
open scoped Classical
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


noncomputable def place (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm (⟨p,hp⟩ : Nat.Primes)

noncomputable def quadratic (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) : ℤ :=
  FearlessRecurrence.localQuadratic ((place p hp).adicCompletionIntegers ℚ)
    (E.baseChange ((place p hp).adicCompletion ℚ))

theorem global_prime_power_eq (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    E.LFunction (p^k) =
      ((E.baseChange ((place p hp).adicCompletion ℚ)).localPowerSeries
        ((place p hp).adicCompletionIntegers ℚ)).coeff k := by
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let G (v : HeightOneSpectrum (𝓞 ℚ)) := (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let P : Nat.Primes := ⟨p,hp⟩
  let e : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  let v : HeightOneSpectrum (𝓞 ℚ) := place p hp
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
  exact hcoeff

theorem global_recurrence (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    E.LFunction (p^(k+2)) =
      E.LFunction p * E.LFunction (p^(k+1)) - quadratic E p hp * E.LFunction (p^k) := by
  let v := place p hp
  have h := FearlessRecurrence.actual_local_recurrence (v.adicCompletionIntegers ℚ)
    (E.baseChange (v.adicCompletion ℚ))
  have h1 := global_prime_power_eq E p 1 hp
  rw [pow_one] at h1
  rw [global_prime_power_eq E p (k+2) hp, h1, global_prime_power_eq E p (k+1) hp,
    global_prime_power_eq E p k hp]
  change _ = _ - FearlessRecurrence.localQuadratic (v.adicCompletionIntegers ℚ)
    (E.baseChange (v.adicCompletion ℚ)) * _
  rw [h.2.1]
  exact h.2.2 k

def good (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) : Prop :=
  let v := place p hp
  ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)

theorem quadratic_eq (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    quadratic E p hp = if good E p hp then (p:ℤ) else 0 := by
  classical
  let v := place p hp
  have he : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [residue_card]
    let P : Nat.Primes := ⟨p,hp⟩
    let e : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
    exact congrArg (fun x : Nat.Primes => (x:ℕ)) (e.apply_symm_apply P)
  unfold quadratic FearlessRecurrence.localQuadratic good
  dsimp only
  rw [he]

theorem actual_trace (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    E.LFunction p = FearlessRecurrence.localTrace ((place p hp).adicCompletionIntegers ℚ)
      (E.baseChange ((place p hp).adicCompletion ℚ)) := by
  have he := global_prime_power_eq E p 1 hp
  rw [pow_one] at he
  rw [he]
  exact (FearlessRecurrence.actual_local_recurrence _ _).2.1

theorem bad_prime_powers (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime)
    (hbad : ¬good E p hp) : E.LFunction (p^k) = E.LFunction p ^ k := by
  have hq : quadratic E p hp = 0 := by rw [quadratic_eq,if_neg hbad]
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero,pow_zero]
    exact (GPT62RationalEulerMult.elliptic_euler_mult E).map_one
  | one => simp
  | more k hk0 hk1 =>
    rw [global_recurrence E p k hp,hq,zero_mul,sub_zero,hk1]
    exact (pow_succ' (E.LFunction p) (k+1)).symm

theorem good_prime_powers (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime)
    (hgood : good E p hp) :
    E.LFunction (p^(k+2)) =
      E.LFunction p * E.LFunction (p^(k+1)) - (p:ℤ)*E.LFunction (p^k) := by
  rw [global_recurrence E p k hp,quadratic_eq,if_pos hgood]

#print axioms global_prime_power_eq
#print axioms global_recurrence
#print axioms quadratic_eq
#print axioms actual_trace
#print axioms bad_prime_powers
#print axioms good_prime_powers
end FearlessGlobalRecurrence
