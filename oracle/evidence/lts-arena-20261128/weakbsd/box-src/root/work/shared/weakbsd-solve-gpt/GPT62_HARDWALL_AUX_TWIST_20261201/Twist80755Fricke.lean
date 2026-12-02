import Gauss80755
import CRTNegative
import OddSquarefreeAnalytic
/-! Genuine +1 Fricke equation for the -31 twist of E2605. The CRT
mod-4 phase is inverted, unlike the former n=1 mod 4 harness. -/
namespace GPT62AuxTwist
open FearlessOddFamily FearlessSemiprimeNorm FearlessSemiprimeFE Complex ZMod Filter Asymptotics
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem phase_split_neg (n : ℕ) [NeZero n] (d : ℤ) (hd : 4*d=1+(n:ℤ)) (X Y j k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((Y : ℝ) / (4 * n : ℕ)) * j) *
      Complex.exp (2 * Real.pi * Complex.I * ((X : ℝ) / (4 * n : ℕ)) * k) =
    Complex.exp (2 * Real.pi * Complex.I * ((-(Y * j + X * k) : ℤ) : ℂ) / 4) *
      (ZMod.stdAddChar (N := n) ((d : ZMod n) * (k : ZMod n) * (X : ZMod n) +
        (d : ZMod n) * (j : ZMod n) * (Y : ZMod n)) : ℂ) := by
  rw [show (d : ZMod n) * (k : ZMod n) * (X : ZMod n) + (d : ZMod n) * (j : ZMod n) * (Y : ZMod n) =
    (((Y*j+X*k)*d:ℤ):ZMod n) by push_cast; ring, stdAddChar_int,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hdC : (d:ℂ) = (1+n)/4 := by
    have := congrArg (fun z : ℤ => (z:ℂ)) hd
    push_cast at this
    linear_combination this / 4
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  push_cast
  rw [hdC]
  field_simp
  ring

theorem crt_split_negative (n : ℕ) [NeZero n] (hn : n%4=3) (d : ℤ) (hd : 4*d=1+(n:ℤ))
    (jk : ℤ × ℤ) (hev : (jk.1+jk.2)%2=0) :
    gaussT (famS n) (famW n) (4*n) jk = 2*Complex.I^(-jk.2) *
      ∑ x : ZMod n, ∑ y : ZMod n, (chi n (x^2+y^2):ℂ) *
        ZMod.stdAddChar (N := n) ((d:ZMod n)*(jk.2:ZMod n)*x+(d:ZMod n)*(jk.1:ZMod n)*y) := by
  let G (x y : ZMod n) := (chi n (x^2+y^2):ℂ) *
      ZMod.stdAddChar (N := n) ((d:ZMod n)*(jk.2:ZMod n)*x+(d:ZMod n)*(jk.1:ZMod n)*y)
  have hpt : ∀ i ∈ famS n, (famW n i:ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * ((i.2:ℝ)/(4*n:ℕ))*jk.1) *
        Complex.exp (2 * Real.pi * Complex.I * ((i.1:ℝ)/(4*n:ℕ))*jk.2)) =
      Complex.exp (2 * Real.pi * Complex.I * ((i.2*(-jk.1)+i.1*(-jk.2):ℤ):ℂ)/4) *
      G (i.1:ZMod n) (i.2:ZMod n) := by
    intro i hi
    rw [chi_weight n i hi,phase_split_neg n d hd i.1 i.2 jk.1 jk.2]
    unfold G
    push_cast
    ring_nf
  unfold gaussT
  rw [Finset.sum_congr rfl hpt, crt_reindex_neg n hn (-jk.1) (-jk.2) G,
    mod4_value (-jk.1) (-jk.2) (by omega)]

theorem chi_d_sq_negative (n : ℕ) [NeZero n] (d : ℤ) (hd : 4*d=1+(n:ℤ)) :
    chi n ((d:ZMod n)^2)=1 := by
  have h : (4:ZMod n)*(d:ZMod n)=1 := by
    have := congrArg (fun z : ℤ => (z:ZMod n)) hd
    push_cast at this
    simpa using this
  have hc : chi n ((4:ZMod n)*(d:ZMod n))=1 := by
    rw [h,← Int.cast_one,chi_int,jacobiSym.one_left]
  rw [chi_mul] at hc
  have hval : chi n (d:ZMod n) = 1 ∨ chi n (d:ZMod n) = -1 := by
    rcases jacobiSym.trichotomy (d:ℤ) n with h0|h1|h2
    · rw [chi_int,h0,mul_zero] at hc
      contradiction
    · exact Or.inl (by rw [chi_int]; exact h1)
    · exact Or.inr (by rw [chi_int]; exact h2)
  rw [pow_two,chi_mul]
  rcases hval with h|h <;> rw [h] <;> norm_num

theorem gauss_pointwise_80755 (jk : ℤ × ℤ) (hev : (jk.1+jk.2)%2=0) :
    gaussT (famS 80755) (famW 80755) (4*80755) jk =
      -(2*(80755:ℂ)) * (jacobiSym ((jk.1^2+jk.2^2)/2) 80755:ℂ) * Complex.I^(-jk.2) := by
  let n : ℕ := 80755
  let d : ℤ := 20189
  haveI : NeZero n := ⟨by decide⟩
  have hd : 4*d=1+(n:ℤ) := by decide
  change gaussT (famS n) (famW n) (4*n) jk = _
  rw [crt_split_negative n (by decide) d hd jk hev]
  have hsum := norm_sum_80755 ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar 80755)
    ((d:ZMod n)*(jk.2:ZMod n)) ((d:ZMod n)*(jk.1:ZMod n))
  change (∑ x : ZMod n, ∑ y : ZMod n, (chi n (x^2+y^2):ℂ) * _) = _ at hsum
  rw [hsum]
  have harg : ((d:ZMod n)*(jk.2:ZMod n))^2+((d:ZMod n)*(jk.1:ZMod n))^2 =
      (d:ZMod n)^2 * ((jk.1^2+jk.2^2:ℤ):ZMod n) := by push_cast; ring
  rw [harg,chi_mul,chi_d_sq_negative n d hd,one_mul,chi_int]
  have hs : (jk.1^2+jk.2^2)%2=0 := by rw [← par_sq]; exact hev
  have hsplit : jk.1^2+jk.2^2=2*((jk.1^2+jk.2^2)/2) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hs)).symm
  have hodd : Odd n := Nat.odd_iff.mpr (by decide)
  have h2n : jacobiSym 2 n = -1 := by
    rw [jacobiSym.at_two hodd,ZMod.χ₈_nat_eq_if_mod_eight n]
    decide
  conv_lhs => rw [hsplit]
  rw [jacobiSym.mul_left,h2n]
  push_cast
  change _ = -(2*(80755:ℂ)) * _ * _
  ring

#print axioms phase_split_neg
#print axioms crt_split_negative
#print axioms gauss_pointwise_80755
end GPT62AuxTwist
