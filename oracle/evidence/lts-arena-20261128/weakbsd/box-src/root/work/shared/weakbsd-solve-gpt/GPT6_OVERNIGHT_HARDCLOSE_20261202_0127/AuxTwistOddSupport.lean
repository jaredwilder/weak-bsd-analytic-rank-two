import OddSquarefreeCoeff
import FearlessSquarefreeCoeff
import Twist80755Actual
import Mathlib
/-!
CERTIFY that actual auxiliary odd squarefree quadratic twist E80755 has
all positive even Fourier coefficients identically zero, using E32's
bad prime 2 Euler factor and exact coprime multiplicativity.
This would halve the previous 2n geometric tail on the arithmetic
positive L(E80755,1) certificate and reduce the finite witness further.
-/
namespace GPT6AuxTwistTail
open FearlessSquarefreeAnalytic FearlessSquarefreeCoeff
set_option maxHeartbeats 10000000

theorem E32_even_coefficient_zero (n:ℕ) (hn:n≠0) (h2:2∣n) :
  E32Q.LFunction n = 0 := by
  obtain ⟨e,m,hm,hfac⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by norm_num)
  have he : 0<e := by
    by_contra ht
    have he0 : e=0 := Nat.eq_zero_of_not_pos ht
    rw [he0, pow_zero,one_mul] at hfac
    subst n
    exact hm h2
  have hcm : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 2)).mpr hm
  have hcmpow : Nat.Coprime (2^e) m := hcm.pow_left e
  subst n
  rw [(WeierstrassCurve.LFunction_isMultiplicative E32Q).map_mul_of_coprime hcmpow,
      E32_LFunction_ppow_zero e he,zero_mul]

theorem E80755_even_coefficient_zero (n:ℕ) (hn:n≠0) (h2:2∣n) :
   (FearlessSquarefreeAnalytic.W 80755).LFunction n=0 := by
  have hcoeff := GPT62AuxTwist.coeff_odd_squarefree 80755
    (by decide : Odd 80755)
    GPT62AuxTwist.squarefree_80755 (by decide : ¬3∣80755) n hn
  rw [hcoeff,E32_even_coefficient_zero n hn h2,mul_zero]

#print axioms E32_even_coefficient_zero
#print axioms E80755_even_coefficient_zero
end GPT6AuxTwistTail
