import ThreeTorsionSufficiency
/-! Genuine E[3] coordinates in every algebraically closed characteristic-0
field. Two x-coordinate branches have NEGATIVE product of their squares
after multiplication by 3. This is the algebraic origin of mixed
real/imaginary three-torsion on j=1728 E. -/
namespace CrossCloseCM3
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseThree
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

theorem actual_three_torsion_some_of_poly
    (n:K) (x:K) (hx:x≠0) (hxx:x^2-n^2≠0)
    (hp:3*(x^2-n^2)^2=4*n^4) :
    ∃ (y:K) (h:(E n).Nonsingular x y),
      3 • (Point.some x y h:(E n).Point) =0 := by
  have he : x^3-n^2*x ≠0 := by
    convert mul_ne_zero hx hxx using 1 <;> ring
  obtain ⟨y,hy⟩:=IsAlgClosed.exists_pow_nat_eq (x^3-n^2*x) (by decide: 0<2)
  have hy0:y≠0 := by
    intro hz
    rw [hz] at hy
    exact he (by simpa using hy.symm)
  have heq : (E n).Equation x y := by
    rw [Affine.equation_iff]
    dsimp [E]
    simp only [zero_mul,add_zero,zero_add]
    simpa [sub_eq_add_neg] using hy
  have hsing : (E n).Nonsingular x y := by
    apply (Affine.nonsingular_iff' x y).mpr
    refine ⟨heq,Or.inr ?_⟩
    dsimp [E]
    simpa only [zero_mul,add_zero] using mul_ne_zero (by norm_num : (2:K)≠0) hy0
  exact ⟨y,hsing,three_torsion_from_exact_division_poly n x y hsing hy0 hp⟩

theorem two_branch_square_roots
    (n:K) (hn:n≠0) :
    ∃ (s xp xm:K), s^2=3 ∧
      xp^2=n^2*(1+2/s) ∧ xm^2=n^2*(1-2/s) ∧
      3*(xp^2*xm^2)=-(n^4) := by
  obtain ⟨s,hs⟩:=IsAlgClosed.exists_pow_nat_eq (3:K) (by decide:0<2)
  have hs0:s≠0 := by
    intro hz
    rw [hz] at hs
    norm_num at hs
  obtain ⟨xp,hxp⟩:=IsAlgClosed.exists_pow_nat_eq
      (n^2*(1+2/s)) (by decide:0<2)
  obtain ⟨xm,hxm⟩:=IsAlgClosed.exists_pow_nat_eq
      (n^2*(1-2/s)) (by decide:0<2)
  have hcoef : 3*(1+2/s)*(1-2/s)=(-1:K) := by
    calc
      _ = 3*(s+2)*(s-2)/(s^2) := by field_simp [hs0]
      _ = 3*(s^2-4)/(s^2) := by ring
      _ = -1 := by rw [hs]; norm_num
  refine ⟨s,xp,xm,hs,hxp,hxm,?_⟩
  calc
    3*(xp^2*xm^2) = n^4*(3*(1+2/s)*(1-2/s)) := by rw [hxp,hxm]; ring
    _=-(n^4) := by rw [hcoef]; ring

#print axioms actual_three_torsion_some_of_poly
#print axioms two_branch_square_roots
end
end CrossCloseCM3
