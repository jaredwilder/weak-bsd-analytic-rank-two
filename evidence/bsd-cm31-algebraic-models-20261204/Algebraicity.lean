import Modular2
/-! An odd cycle of 2-isogeny j-invariants forces algebraicity.
Specialize the integral closure of Q[X] at X=0; the two neighboring
values both reduce to 54000, where the modular polynomial is nonzero. -/
namespace BSDCM
open Polynomial
noncomputable section
set_option maxHeartbeats 8000000
def phiPoly {R:Type*} [CommRing R] (x:R) : R[X] :=
  X^3 + C (-x^2+1488*x-162000)*X^2 +
    C (1488*x^2+40773375*x+8748000000)*X +
    C (x^3-162000*x^2+8748000000*x-157464000000000)
theorem phiPoly_monic {R:Type*} [CommRing R] [Nontrivial R] (x:R) :
    (phiPoly x).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3
  · unfold phiPoly
    compute_degree
  · unfold phiPoly
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,if_pos,if_neg,show (2:ℕ)≠3 by decide,show (0:ℕ)≠3 by decide,mul_zero,add_zero]
    rw [show (X: R[X]) = X^1 by simp,coeff_X_pow]
    norm_num
theorem aeval_phiPoly {R S:Type*} [CommRing R] [CommRing S] [Algebra R S] (x:R) (y:S) :
    aeval y (phiPoly x)=Phi (algebraMap R S x) y := by
  unfold phiPoly Phi
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,aeval_X,aeval_C,map_ofNat]
  ring
theorem map_Phi {R S:Type*} [CommRing R] [CommRing S] (f:R→+* S) (x y:R) :
    f (Phi x y)=Phi (f x) (f y) := by
  unfold Phi
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
theorem triangle_algebraic (x y z:ℂ) (hxy:Phi x y=0) (hyz:Phi y z=0) (hzx:Phi z x=0) :
    IsAlgebraic ℚ x := by
  by_contra ht
  have hinj := (transcendental_iff_injective (R:=ℚ) (x:=x)).mp ht
  let R := Polynomial ℚ
  letI : Algebra R ℂ := (Polynomial.aeval x).toRingHom.toAlgebra
  have hx : algebraMap R ℂ (X:R)=x := aeval_X x
  have hy : IsIntegral R y := ⟨phiPoly (X:R),phiPoly_monic _,by change aeval y (phiPoly (X:R))=0; rw [aeval_phiPoly,hx,hxy]⟩
  have hz : IsIntegral R z := ⟨phiPoly (X:R),phiPoly_monic _,by change aeval z (phiPoly (X:R))=0; rw [aeval_phiPoly,hx,Phi_symm,hzx]⟩
  let S := integralClosure R ℂ
  let xx : S := algebraMap R S X
  let yy : S := ⟨y,hy⟩
  let zz : S := ⟨z,hz⟩
  have hxs : (xx:ℂ)=x := hx
  have Hxy : Phi xx yy=0 := by
    apply Subtype.ext
    change Phi (xx:ℂ) y=0
    rw [hxs,hxy]
  have Hyz : Phi yy zz=0 := by
    apply Subtype.ext
    exact hyz
  have Hzx : Phi zz xx=0 := by
    apply Subtype.ext
    change Phi z (xx:ℂ)=0
    rw [hxs,hzx]
  let P : Ideal R := RingHom.ker (evalRingHom (0:ℚ))
  letI : P.IsPrime := RingHom.ker_isPrime _
  have hk : RingHom.ker (algebraMap R S) ≤ P := by
    intro p hp
    have H := RingHom.mem_ker.mp hp
    have H' : (Polynomial.aeval x) p=0 := congrArg Subtype.val H
    have he := hinj (H'.trans (map_zero (Polynomial.aeval x)).symm)
    rw [he]
    exact Ideal.zero_mem P
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S:=S) P hk
  letI : Q.IsPrime := hQ
  let f := Ideal.Quotient.mk Q
  have h0 : f xx=0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change X∈Q.comap (algebraMap R S)
    rw [hQP]
    change (evalRingHom (0:ℚ)) X=0
    simp
  have ha := congrArg f Hxy
  have hb := congrArg f Hzx
  have hc := congrArg f Hyz
  rw [map_Phi,map_zero,h0,Phi_zero] at ha
  rw [map_Phi,map_zero,h0,Phi_symm (f zz) 0,Phi_zero] at hb
  have h1 : f yy=54000 := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp ha)
  have h2 : f zz=54000 := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp hb)
  rw [map_Phi,map_zero,h1,h2] at hc
  have H : f (algebraMap R S (Phi (54000:R) 54000))=0 := by
    simpa only [map_Phi,map_ofNat] using hc
  have hmem : Phi (54000:R) 54000 ∈ Q.comap (algebraMap R S) :=
    Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp H)
  rw [hQP] at hmem
  change (evalRingHom (0:ℚ)) (Phi (54000:R) 54000)=0 at hmem
  simp only [map_Phi,map_ofNat] at hmem
  norm_num [Phi] at hmem
theorem CM31_j_algebraic : IsAlgebraic ℚ (j base) :=
  triangle_algebraic _ _ _ CM31_triangle.1 CM31_triangle.2.1 CM31_triangle.2.2
#print axioms triangle_algebraic
#print axioms CM31_j_algebraic
end
end BSDCM
