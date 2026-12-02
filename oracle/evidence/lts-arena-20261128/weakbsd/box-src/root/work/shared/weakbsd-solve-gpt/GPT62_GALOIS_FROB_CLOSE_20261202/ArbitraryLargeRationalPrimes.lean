import RationalPrimeNorm
import ArbitraryLargeOrderSix
/-! True Chebotarev-free rational prime extraction for an order-six
Galois element: actual natural number r is prime and exceeds B,
actual ideal under Z = span{r}, actual IsArithFrobAt Z g or g⁻¹. -/
namespace GPT62GeneralFrob
open NumberField Ideal GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (E:Type*) [Field E] [NumberField E]
variable [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable (g:E≃ₐ[ℚ]E) (hg:orderOf g=6)
include hg

/-- Genuine arbitrarily large rational primes, without Chebotarev,
whose unramified Frobenius in the ORIGINAL Gal(E/Q) is a prescribed
order-six element or its inverse. Crucially this is literal Z. -/
theorem arbitrarily_large_actual_rational_frobenius_prime (B:ℕ) :
  ∃ (r:ℕ) (Q:Ideal (O E)),
    r.Prime ∧ B<r ∧ Q.IsPrime ∧
      Q.under ℤ = Ideal.span {(r:ℤ)} ∧
      (IsArithFrobAt ℤ g Q ∨ IsArithFrobAt ℤ g⁻¹ Q) := by
  obtain ⟨p,q,hB,hdeg,hr,hunder,hf⟩ :=
    arbitrarily_large_global_order_six_frobenius E g hg B
  let r := absNorm (p.asIdeal.under ℤ)
  have hpn := rational_prime_norm_of_degree_one (K E g) p hdeg
  have hq : q.asIdeal.under ℤ = p.asIdeal.under ℤ := by
    rw [←Ideal.under_under (A:=ℤ) (B:=O (K E g)) q.asIdeal, hunder]
  refine ⟨r,q.asIdeal,hpn.1,by simpa only [r,hpn.2.1] using hB,
    q.isPrime,?_,?_⟩
  · rw [hq]; exact hpn.2.2
  · rcases hf with hf | hf
    · left
      intro x
      have h := hf x
      change g • x - x ^ Nat.card ((O ℚ) ⧸ q.asIdeal.under (O ℚ)) ∈ q.asIdeal at h
      change g • x - x ^ Nat.card (ℤ ⧸ q.asIdeal.under ℤ) ∈ q.asIdeal
      rw [←int_and_rational_quotient_card E q.asIdeal]
      exact h
    · right
      intro x
      have h := hf x
      change g⁻¹ • x - x ^ Nat.card ((O ℚ) ⧸ q.asIdeal.under (O ℚ)) ∈ q.asIdeal at h
      change g⁻¹ • x - x ^ Nat.card (ℤ ⧸ q.asIdeal.under ℤ) ∈ q.asIdeal
      rw [←int_and_rational_quotient_card E q.asIdeal]
      exact h

#print axioms arbitrarily_large_actual_rational_frobenius_prime
end
end GPT62GeneralFrob
