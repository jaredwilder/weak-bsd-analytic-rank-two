import E13D
import E2605FastOneDimAllCoefficients
import Mathlib
/-!
MAJOR E2605 EXACT CM PRUNING LEMMA. Instead of making the kernel
re-enumerate the entire sqrt-radius Gaussian lattice at thousands of
coefficient indices whose norm is arithmetically impossible, prove
symbolically using multiplicativity and inert Gaussian prime powers:
if n includes any p≡3 mod4 to odd valuation, the ACTUAL elliptic
Hasse-Weil Fourier coefficient is exactly ZERO.

The proof is genuinely universal in n and p, standard kernel axioms,
with no numerical data, native_decide, or unproved theorem premises.
-/
namespace GPT6CMInert
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- True Gaussian Hecke coefficient vanishes at every natural number
with an inert prime p=3 (mod4) to an odd exponent in its factorization. -/
theorem true_CM_Hecke_zero_of_inert_odd_valuation
    (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime)
    (hp3 : p%4=3) (hodd : Odd (n.factorization p)) :
    hc n = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have heq := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    hcM hcM_isMultiplicative hn
  change hc n = n.factorization.prod (fun q k => hc (q^k)) at heq
  rw [heq]
  change (∏ q ∈ n.factorization.support, hc (q^n.factorization q)) = 0
  obtain ⟨j,hj⟩ := Odd.exists_bit1 hodd
  have hmem : p ∈ n.factorization.support := by
    rw [Finsupp.mem_support_iff]
    omega
  apply Finset.prod_eq_zero hmem
  simpa only [hj] using (hc_inert_pow hp3 j).2

/-- On the ACTUAL elliptic curve E2605, the LFunction coefficient
vanishes at every inert odd-valuation Fourier index. -/
theorem true_E2605_LFunction_zero_of_inert_odd_valuation
    (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime)
    (hp3 : p%4=3) (hodd : Odd (n.factorization p)) :
    (W 2605).LFunction n = 0 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree
    2605 (by decide) FearlessClose2605Final.squarefree_2605
    (by decide) n hn
  change (W 2605).LFunction n =
    (FearlessSquarefreeCoeff.χJ 2605) n * E32Q.LFunction n at h
  rw [E32_LFunction_eq_hc,
    true_CM_Hecke_zero_of_inert_odd_valuation n p hn hp hp3 hodd] at h
  simpa using h

/-- Fast computable CM evaluator is zero at all those indices, without
running the expensive x×two-root Gaussian norm-sum at that index. -/
theorem fast1D_zero_of_inert_odd_valuation
    (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime)
    (hp3 : p%4=3) (hodd : Odd (n.factorization p)) :
    GPT6FastE2605.fastE2605Coeff1D n = 0 := by
  rw [← GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate n hn]
  exact true_E2605_LFunction_zero_of_inert_odd_valuation n p hn hp hp3 hodd

#print axioms true_CM_Hecke_zero_of_inert_odd_valuation
#print axioms true_E2605_LFunction_zero_of_inert_odd_valuation
#print axioms fast1D_zero_of_inert_odd_valuation
end GPT6CMInert
