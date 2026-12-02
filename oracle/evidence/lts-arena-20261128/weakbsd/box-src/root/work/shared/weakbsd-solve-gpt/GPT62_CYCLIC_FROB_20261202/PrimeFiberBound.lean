import SixFrobenius
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
noncomputable section
set_option maxHeartbeats 600000
variable (K : Type*) [Field K] [NumberField K]
def rationalPrime (p : P K) : Ideal ℤ := p.asIdeal.under ℤ
theorem rationalPrime_prime (p : P K) : (rationalPrime K p).IsPrime := by
  letI := p.isPrime
  exact Ideal.IsPrime.under _ _
theorem rationalPrime_ne_bot (p : P K) : rationalPrime K p ≠ ⊥ :=
  Ideal.under_ne_bot _ p.ne_bot
theorem rational_fiber_count (r : Ideal ℤ) (hr : r.IsPrime) (hn : r ≠ ⊥) :
    Nat.card {p : P K // rationalPrime K p = r} ≤ Module.finrank ℚ K := by
  classical
  letI : r.IsPrime := hr
  letI : r.IsMaximal := hr.isMaximal hn
  let T := IsDedekindDomain.primesOverFinset r (O K)
  let e : {p : P K // rationalPrime K p = r} → T := fun p =>
    ⟨p.val.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff _ _).mpr ⟨p.val.isPrime,⟨p.property.symm⟩⟩⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    exact congrArg Subtype.val h
  have hc := Nat.card_le_card_of_injective e he
  rw [Nat.card_eq_fintype_card (03b1 := 2191T), Fintype.card_coe] at hc
  apply hc.trans
  change T.card ≤ Module.finrank ℚ K
  rw [Finset.card_eq_sum_ones]
  calc
    ∑ _p ∈ T, (1 : ℕ) ≤ ∑ p ∈ T, r.ramificationIdx' p * r.inertiaDeg' p := by
      apply Finset.sum_le_sum
      intro q hq
      have h := (IsDedekindDomain.mem_primesOverFinset_iff _ _).mp hq
      letI : q.IsPrime := h.1
      letI : q.LiesOver r := h.2
      rw [Ideal.ramificationIdx'_eq_ramificationIdx r q hn]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Ideal.ramificationIdx_pos q ℤ).ne'
        (Ideal.inertiaDeg'_pos r q).ne')
    _ = _ := Ideal.sum_ramification_inertia (O K) ℚ K hn
end
#print axioms rational_fiber_count
end GPT62Cyclic
