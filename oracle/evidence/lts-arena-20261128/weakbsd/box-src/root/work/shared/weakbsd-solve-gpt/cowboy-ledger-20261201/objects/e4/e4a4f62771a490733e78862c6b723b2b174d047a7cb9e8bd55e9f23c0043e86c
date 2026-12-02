import PrimeSupport
/-! Exact coefficients of the elliptic generalized von Mangoldt function. -/
namespace Campaign3Inverse
open Nat Finset ArithmeticFunction Complex PowerSeries
open scoped BigOperators

theorem mangoldt_support (E : WeierstrassCurve ℚ) (n : ℕ) :
    ¬ IsPrimePow n → Mangoldt E n = 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => intro h; exact (h ⟨p,k,hp.prime,hk,rfl⟩).elim
  | zero => simp
  | one => intro _; exact mangoldt_one E
  | coprime m n hm hn hc ih ih' =>
    intro _
    exact mangoldt_composite_coprime E m n hc (ne_of_gt hm) (ne_of_gt hn)

theorem prime_power_conv (f g : ArithmeticFunction ℂ) (p k : ℕ) (hp : p.Prime) :
    (f*g) (p^k) = ∑ i ∈ Finset.range (k+1), f (p^i)*g (p^(k-i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y ↦ f x * g y),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := by simpa using Finset.mem_range.mp hi
  have he : p^k / p^i = p^(k-i) := by
    calc p^k / p^i = (p^i * p^(k-i)) / p^i := by rw [← pow_add, Nat.add_sub_of_le hi']
      _ = p^(k-i) := Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
  rw [he]

theorem log_nat_pow (p k : ℕ) :
    log ((p^k : ℕ):ℂ) = (k:ℂ)*log (p:ℂ) := by
  rw [← Complex.natCast_log, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow, ofReal_mul]
  simp

theorem inverse_place (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    inverse E (p^k) = (pol E (FearlessGlobalRecurrence.place p hp)).coeff k := by
  have hv : q (FearlessGlobalRecurrence.place p hp) = p :=
    congrArg (fun x : Nat.Primes => (x:ℕ))
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
  conv_lhs => rw [← hv]
  exact inverse_prime_power E _ k

theorem inverse_at_p (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    inverse E p = -E.LFunction p := by
  have h := inverse_place E p 1 hp
  rw [pow_one,pol_coeff_one] at h
  have he := FearlessGlobalRecurrence.global_prime_power_eq E p 1 hp
  rw [pow_one] at he
  exact h.trans (congrArg Neg.neg he.symm)

theorem inverse_at_p2 (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    inverse E (p^2) = FearlessGlobalRecurrence.quadratic E p hp := by
  rw [inverse_place E p 2 hp, pol_coeff_two]
  rfl

theorem inverse_at_high (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) (hk : 3 ≤ k) :
    inverse E (p^k) = 0 := by
  rw [inverse_place E p k hp,pol_coeff_high _ _ _ hk]

theorem inverse_one (E : WeierstrassCurve ℚ) : inverse E 1 = 1 := (inverse_mult E).map_one

theorem mangoldt_prime (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    Mangoldt E p = log (p:ℂ) * (E.LFunction p:ℂ) := by
  unfold Mangoldt
  rw [mul_comm,← pow_one p,prime_power_conv _ _ p 1 hp]
  simp [Finset.sum_range_succ,Campaign2.logCoefficients,LSeries.logMul,A,I,inverse_one]

theorem mangoldt_prime_power (E : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    Mangoldt E (p^(k+2)) =
      log (p:ℂ) * ((E.LFunction (p^(k+2)):ℂ) -
        (FearlessGlobalRecurrence.quadratic E p hp:ℂ)*(E.LFunction (p^k):ℂ)) := by
  unfold Mangoldt
  rw [mul_comm,prime_power_conv _ _ p (k+2) hp]
  rw [show k+2+1 = k+3 by omega]
  rw [Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ']
  have hz : (∑ i ∈ Finset.range k,
      I E (p^(i+1+1+1))*Campaign2.logCoefficients (A E) (p^(k+2-(i+1+1+1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hh := inverse_at_high E p (i+1+1+1) hp (by omega)
    simp [I,hh]
  rw [hz]
  have h1 : k+2-1 = k+1 := by omega
  have h2 : k+2-(1+1) = k := by omega
  simp only [pow_zero,pow_one,Nat.sub_zero,zero_add,h1,h2,I,
    ArithmeticFunction.intCoe_apply,inverse_one,inverse_at_p E p hp,
    inverse_at_p2 E p hp,Int.cast_one,Int.cast_neg,one_mul,
    Campaign2.logCoefficients,ArithmeticFunction.coe_mk,LSeries.logMul,A,
    log_nat_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  have hrec : (E.LFunction (p^(k+2)):ℂ) =
      (E.LFunction p:ℂ)*(E.LFunction (p^(k+1)):ℂ) -
        (FearlessGlobalRecurrence.quadratic E p hp:ℂ)*(E.LFunction (p^k):ℂ) := by
    exact_mod_cast FearlessGlobalRecurrence.global_recurrence E p k hp
  rw [hrec]
  ring

#print axioms mangoldt_support
#print axioms prime_power_conv
#print axioms log_nat_pow
#print axioms inverse_place
#print axioms inverse_at_p
#print axioms inverse_at_p2
#print axioms inverse_at_high
#print axioms inverse_one
#print axioms mangoldt_prime
#print axioms mangoldt_prime_power
end Campaign3Inverse
