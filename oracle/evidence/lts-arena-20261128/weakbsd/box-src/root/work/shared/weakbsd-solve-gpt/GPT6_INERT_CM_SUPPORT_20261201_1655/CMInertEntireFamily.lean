import CMInertZero
/-!
EXACT INERT-PRIME ZERO THEOREM FOR THE ENTIRE SQUAREFREE CONGRUENT
ELLIPTIC FAMILY E_d : y²=x³−d² x with d≡1 (mod4), squarefree,
and 3∤d. For every positive Fourier index n, every Gaussian-inert
prime p≡3 mod4 at odd n-valuation forces the ACTUAL Hasse--Weil
L-function coefficient to vanish. No GZK, modularity assumptions,
untrusted data or per-index Gaussian enumeration are involved.
-/
namespace GPT6CMInert
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000

theorem squarefree_congruent_family_zero_of_inert_odd_valuation
    (d n p : ℕ) (hd4 : d % 4 = 1) (hdSq : Squarefree d)
    (hd3 : ¬3 ∣ d) (hn : n ≠ 0) (hp : p.Prime)
    (hp3 : p%4=3) (hodd : Odd (n.factorization p)) :
    (FearlessSquarefreeCoeff.EnQ d).LFunction n = 0 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree
    d hd4 hdSq hd3 n hn
  rw [E32_LFunction_eq_hc,
    true_CM_Hecke_zero_of_inert_odd_valuation n p hn hp hp3 hodd] at h
  simpa using h

#print axioms squarefree_congruent_family_zero_of_inert_odd_valuation
end GPT6CMInert
