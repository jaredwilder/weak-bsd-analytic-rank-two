import ResidualFrobPoint
/-! Exact algebraic existence of a preimage x-coordinate under tripling
on y²=x³-bx, using a degree-nine monic polynomial. -/
namespace CrossCloseFiniteTripling
open Polynomial
variable {K : Type*} [Field K] [NeZero (2:K)]
open CrossCloseOdd

theorem four_ne : (4:K)≠0 := by
  have h:=pow_ne_zero 2 (NeZero.ne (2:K))
  simpa only [show (2:K)^2=4 by ring] using h
theorem thirtytwo_ne : (32:K)≠0 := by
  have h:=pow_ne_zero 5 (NeZero.ne (2:K))
  simpa only [show (2:K)^5=32 by ring] using h
theorem eight_ne : (8:K)≠0 := by
  have h:=pow_ne_zero 3 (NeZero.ne (2:K))
  simpa only [show (2:K)^3=8 by ring] using h

theorem phi_identity (b u : K) :
    phi b u = u*(psi b u)^2-8*f b u*g b u := by
  unfold phi psi f g
  ring

theorem psi_f_bezout (b u : K) :
    (21*b*u-9*u^3)*f b u+(-4*b+3*u^2)*psi b u=4*b^3 := by
  unfold f psi
  ring

theorem psi_g_bezout (b u : K) :
    (18*b-9*u^2)*g b u+(-14*b^2-15*b*u^2+3*u^4)*psi b u=32*b^4 := by
  unfold g psi
  ring

theorem phi_psi_no_common (b u : K) (hb : b ≠ 0) (hp : psi b u=0) :
    phi b u ≠ 0 := by
  have hf : f b u ≠ 0 := by
    intro hz
    have hh := psi_f_bezout b u
    rw [hp,hz,mul_zero,mul_zero,zero_add] at hh
    exact (mul_ne_zero (four_ne (K:=K)) (pow_ne_zero _ hb)) hh.symm
  have hg : g b u ≠ 0 := by
    intro hz
    have hh := psi_g_bezout b u
    rw [hp,hz,mul_zero,mul_zero,zero_add] at hh
    exact (mul_ne_zero (thirtytwo_ne (K:=K)) (pow_ne_zero _ hb)) hh.symm
  rw [phi_identity,hp]
  simp [hf,hg,eight_ne (K:=K)]

noncomputable def targetPoly (b x : K) : K[X] :=
  X^9 + C (12*b)*X^7 + C (30*b^2)*X^5 - C (36*b^3)*X^3 +
    C (9*b^4)*X^1 - C (9*x)*X^8 + C (36*b*x)*X^6 -
    C (30*b^2*x)*X^4 - C (12*b^3*x)*X^2 - C (b^4*x)

theorem targetPoly_eval (b x u : K) :
    (targetPoly b x).eval u = phi b u-x*(psi b u)^2 := by
  simp [targetPoly,phi,psi]
  ring

theorem targetPoly_coeff9 (b x : K) : (targetPoly b x).coeff 9 = 1 := by
  simp only [targetPoly,Polynomial.coeff_add,Polynomial.coeff_sub,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C]
  norm_num

theorem root_exists [IsAlgClosed K] (b x : K) (hb : b≠0) (hx : f b x≠0) :
    ∃ u : K, psi b u≠0 ∧ f b u≠0 ∧ phi b u=x*(psi b u)^2 := by
  have hd : 9 ≤ (targetPoly b x).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [targetPoly_coeff9]
    exact one_ne_zero
  have hdeg : (targetPoly b x).degree ≠ 0 := by
    intro h
    have hh : (targetPoly b x).natDegree = 0 := natDegree_eq_of_degree_eq_some h
    omega
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (targetPoly b x) hdeg
  change (targetPoly b x).eval u=0 at hu
  rw [targetPoly_eval,sub_eq_zero] at hu
  have hp : psi b u≠0 := by
    intro hz
    apply phi_psi_no_common b u hb hz
    simp [hu,hz]
  have hf : f b u≠0 := by
    intro hz
    have hh := phi_identity b u
    rw [hu,hz,mul_zero,zero_mul,sub_zero] at hh
    have he := mul_right_cancel₀ (pow_ne_zero 2 hp) hh
    exact hx (he.symm ▸ hz)
  exact ⟨u,hp,hf,hu⟩

#print axioms phi_psi_no_common
#print axioms targetPoly_coeff9
#print axioms root_exists
end CrossCloseFiniteTripling
