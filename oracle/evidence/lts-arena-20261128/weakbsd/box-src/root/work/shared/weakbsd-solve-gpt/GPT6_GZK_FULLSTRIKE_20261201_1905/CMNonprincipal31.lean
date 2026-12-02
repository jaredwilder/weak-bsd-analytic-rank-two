import CMClassOrderThree31
import Mathlib
/-!
Hard E2605 Heegner arithmetic close, genuine proof that the CM ideal
p=(2,ω) in Z[ω], ω²−ω+8=0, is NONPRINCIPAL, while p³=(ω).
This concretely establishes an ideal class of exact order 3 using
multiplicative norm and finite Z arithmetic only, no class-number
oracle. It does NOT prove Heegner height/Gross-Zagier/H1 vanishing.

Proof arithmetic: if p=(α), then α divides 2 and ω and α lies in p.
Modulo 2, α.real even, so Nα is positive even. Since α divides 2,
Nα divides4 and thus Nα∈{2,4}. No norm2 element exists. Norm4
forces α.imag=0, α.real=±2, but ±2 cannot divide ω.imag=1.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem cmTwo_not_dvd_omega :
    ¬ ((2:CMOrder31) ∣ cmOmega) := by
  intro hh
  obtain ⟨v,hv⟩ := hh
  have hIm := congrArg QuadraticAlgebra.im hv
  have hIm2 : (1:ℤ) = 2*v.im := by
    simpa [cmOmega,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] using hIm
  omega

private theorem cmNorm_two_of_divides_two_even
    (a:CMOrder31)
    (hEven : (2:ℤ) ∣ cmNorm a)
    (hdiv : a ∣ (2:CMOrder31)) :
    cmNorm a = 2 ∨ cmNorm a = 4 := by
  obtain ⟨b,hb⟩ := hdiv
  have hNm : cmNorm a * cmNorm b = 4 := by
    have hh := cmNorm_mul a b
    rw [←hb] at hh
    simpa [cmNorm,QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat] using hh.symm
  have hna : 0 ≤ cmNorm a := cmNorm_nonnegative a
  have hnb : 0 ≤ cmNorm b := cmNorm_nonnegative b
  have hpa : 0 < cmNorm a := by
    by_contra hh
    have hz : cmNorm a = 0 := by omega
    rw [hz] at hNm
    norm_num at hNm
  have hpb : 0 < cmNorm b := by
    by_contra hh
    have hz : cmNorm b = 0 := by omega
    rw [hz] at hNm
    norm_num at hNm
  have hle : cmNorm a ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by omega : (1:ℤ)≤cmNorm b))
      (show 0≤cmNorm a from hna)]
  obtain ⟨k,hk⟩ := hEven
  have hkpos : 0 < k := by
    have ha : cmNorm a = 2*k := by simpa [mul_comm] using hk
    omega
  have hkle : k ≤ 2 := by
    have ha : cmNorm a = 2*k := by simpa [mul_comm] using hk
    omega
  have hcases : k=1 ∨ k=2 := by omega
  rcases hcases with hc|hc
  · left; rw [hc] at hk; norm_num at hk; simpa using hk
  · right; rw [hc] at hk; norm_num at hk; simpa using hk

private theorem cmNorm_four_forces_even_scalar
    (a:CMOrder31) (h:cmNorm a=4) :
    a.im=0 ∧ (a.re=2 ∨ a.re= -2) := by
  have hsq := cmNorm_square a
  have hDiag : (2*a.re+a.im)^2+31*a.im^2=16 := by
    omega
  have him : a.im = 0 := by
    by_contra hn
    have hsplit : a.im ≤ -1 ∨ 1 ≤ a.im := by omega
    rcases hsplit with hh|hh
    · nlinarith [sq_nonneg (2*a.re+a.im)]
    · nlinarith [sq_nonneg (2*a.re+a.im)]
  have hre : a.re^2=4 := by
    simpa [cmNorm,him] using h
  have hfactor : (a.re-2)*(a.re+2)=0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with hx|hx
  · exact ⟨him,Or.inl (by omega)⟩
  · exact ⟨him,Or.inr (by omega)⟩

private theorem cmPrimeTwo_member_has_even_re
    (a:CMOrder31) (h:a∈cmPrimeTwo) :
    (2:ℤ) ∣ a.re := by
  change a∈ Ideal.span {(2:CMOrder31),cmOmega} at h
  obtain ⟨u,v,huv⟩ := Ideal.mem_span_pair.mp h
  have hre := congrArg QuadraticAlgebra.re huv
  have hEq : 2*u.re - 8*v.im = a.re := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast,QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat,cmOmega] at hre
    nlinarith [hre]
  refine ⟨u.re-4*v.im, ?_⟩
  omega

private theorem cmPrimeTwo_member_has_even_norm
    (a:CMOrder31) (h:a∈cmPrimeTwo) :
    (2:ℤ) ∣ cmNorm a := by
  obtain ⟨k,hk⟩ := cmPrimeTwo_member_has_even_re a h
  refine ⟨2*k^2+k*a.im+4*a.im^2, ?_⟩
  unfold cmNorm
  rw [show a.re = 2*k by omega]
  ring

theorem cmPrimeTwo_nonprincipal :
    ¬ ∃ a : CMOrder31, cmPrimeTwo = Ideal.span {a} := by
  rintro ⟨a,ha⟩
  have hamem : a∈cmPrimeTwo := by
    rw [ha]
    exact Ideal.subset_span (by simp)
  have h2mem : (2:CMOrder31) ∈ cmPrimeTwo := by
    change (2:CMOrder31) ∈ Ideal.span {(2:CMOrder31),cmOmega}
    exact Ideal.subset_span (by simp)
  have hωmem : cmOmega ∈ cmPrimeTwo := by
    change cmOmega ∈ Ideal.span {(2:CMOrder31),cmOmega}
    exact Ideal.subset_span (by simp)
  have hdiv2 : a ∣ (2:CMOrder31) := by
    rw [ha] at h2mem
    exact Ideal.mem_span_singleton.mp h2mem
  have hdivω : a ∣ cmOmega := by
    rw [ha] at hωmem
    exact Ideal.mem_span_singleton.mp hωmem
  have hnormeven := cmPrimeTwo_member_has_even_norm a hamem
  rcases cmNorm_two_of_divides_two_even a hnormeven hdiv2 with hnorm2|hnorm4
  · exact cmNorm_not_two a hnorm2
  · obtain ⟨him, hre⟩ := cmNorm_four_forces_even_scalar a hnorm4
    obtain ⟨v,hv⟩ := hdivω
    have himv := congrArg QuadraticAlgebra.im hv
    have hEq : a.re*v.im = 1 := by
      simp only [cmOmega,QuadraticAlgebra.im_mul,him,zero_mul,
        add_zero,zero_add] at himv
      omega
    rcases hre with ha2|ha2
    · rw [ha2] at hEq
      omega
    · rw [ha2] at hEq
      omega

theorem cm_prime_two_ideal_class_exact_cubic_relation :
    cmPrimeTwo^3 = Ideal.span {cmOmega} ∧
    ¬ ∃ a : CMOrder31, cmPrimeTwo = Ideal.span {a} := by
  exact ⟨cmPrimeTwo_cube_is_principal,cmPrimeTwo_nonprincipal⟩

#print axioms cmPrimeTwo_nonprincipal
#print axioms cm_prime_two_ideal_class_exact_cubic_relation
end GPT6GZKFullStrike
