import ThreeTorsionTwoBranches
/-! From two exact roots of the E[3] cubic coordinates, obtain TWO
actual nontrivial elliptic three-torsion points of opposite real sign
structure over any algebraically closed field characteristic zero. -/
namespace CrossCloseCM3
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseThree
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

theorem branch_nonzero (n x:K) (hn:n≠0)
    (hp:3*(x^2-n^2)^2=4*n^4) : x≠0 := by
  intro hx
  rw [hx] at hp
  have hz : n^4=0 := by
    linear_combination -hp
  exact (pow_ne_zero 4 hn) hz

theorem branch_not_n_square (n x:K) (hn:n≠0)
    (hp:3*(x^2-n^2)^2=4*n^4) : x^2-n^2≠0 := by
  intro hx
  rw [hx] at hp
  have hz : (4:K)*n^4=0 := by simpa using hp.symm
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 4 hn)) hz

theorem two_branch_threetorsion_points (n:K) (hn:n≠0) :
  ∃ (P Q:(E n).Point) (xp xm:K),
    P≠0 ∧ Q≠0 ∧
    (∃ (yp:K) (hp:(E n).Nonsingular xp yp), P=Point.some xp yp hp) ∧
    (∃ (ym:K) (hm:(E n).Nonsingular xm ym), Q=Point.some xm ym hm) ∧
    3 • P=0 ∧ 3 • Q=0 ∧
    3*(xp^2*xm^2)=-(n^4) := by
  obtain ⟨s,xp,xm,hs,hxp,hxm,hprod⟩:=two_branch_square_roots n hn
  have hs0:s≠0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hp (x:K) (hx:x^2=n^2*(1+2/s) ∨ x^2=n^2*(1-2/s)) :
      3*(x^2-n^2)^2=4*n^4 := by
    have hh : 3*(x^2-n^2)^2=(12*n^4)/(s^2) := by
      rcases hx with hx|hx
      · rw [hx]
        field_simp [hs0]
        ring
      · rw [hx]
        field_simp [hs0]
        ring
    rw [hh,hs]
    ring
  have hpp := hp xp (Or.inl hxp)
  have hpm := hp xm (Or.inr hxm)
  obtain ⟨yp,hP,horderP⟩:=actual_three_torsion_some_of_poly n xp
    (branch_nonzero n xp hn hpp) (branch_not_n_square n xp hn hpp) hpp
  obtain ⟨ym,hQ,horderQ⟩:=actual_three_torsion_some_of_poly n xm
    (branch_nonzero n xm hn hpm) (branch_not_n_square n xm hn hpm) hpm
  exact ⟨Point.some xp yp hP,Point.some xm ym hQ,xp,xm,
      Point.some_ne_zero _,Point.some_ne_zero _,
      ⟨yp,hP,rfl⟩,⟨ym,hQ,rfl⟩,horderP,horderQ,hprod⟩

#print axioms branch_nonzero
#print axioms branch_not_n_square
#print axioms two_branch_threetorsion_points
end
end CrossCloseCM3
