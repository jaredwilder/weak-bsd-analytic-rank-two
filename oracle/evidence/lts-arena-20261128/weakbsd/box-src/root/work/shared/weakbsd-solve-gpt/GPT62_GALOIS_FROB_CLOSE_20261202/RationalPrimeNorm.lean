import RationalIntegerFrob
/-! Literal rational prime extraction from a degree-one prime ideal of
an arbitrary number field, including equality of the rational prime
with its absolute norm. -/
namespace GPT62GeneralFrob
open NumberField Ideal GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (K:Type*) [Field K] [NumberField K]

theorem rational_prime_norm_of_degree_one (p:P K)
  (hdeg:p.asIdeal.inertiaDeg (O ℚ)=1) :
  (absNorm (p.asIdeal.under ℤ)).Prime ∧
  absNorm (p.asIdeal.under ℤ)=absNorm p.asIdeal ∧
  p.asIdeal.under ℤ=Ideal.span {((absNorm (p.asIdeal.under ℤ):ℕ):ℤ)} := by
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : NeZero p.asIdeal := ⟨p.ne_bot⟩
  have hp : (absNorm (p.asIdeal.under ℤ)).Prime := Nat.absNorm_under_prime p.asIdeal
  have hn : absNorm (p.asIdeal.under ℤ) = absNorm (p.asIdeal.under (O ℚ)) := by
    change Nat.card (ℤ ⧸ p.asIdeal.under ℤ) =
           Nat.card ((O ℚ) ⧸ p.asIdeal.under (O ℚ))
    exact (int_and_rational_quotient_card K p.asIdeal).symm
  have ht := Ideal.absNorm_pow_inertiaDeg (p.asIdeal.under (O ℚ)) p.asIdeal
  rw [hdeg,pow_one] at ht
  exact ⟨hp, hn.trans ht, (Int.ideal_span_absNorm_eq_self (p.asIdeal.under ℤ)).symm⟩

#print axioms rational_prime_norm_of_degree_one
end
end GPT62GeneralFrob
