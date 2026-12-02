import Heegner31LocalSplitting
/-!
EXACT elementary norm arithmetic for the genuine K=Q(sqrt(-31))
Heegner field used by the E2605 Gross-Zagier lane. If omega =
(1+sqrt(-31))/2 then the relative integral norm is the binary form
  N(x+y*omega) = x^2+x*y+8*y^2.
We kernel-prove its diagonal identity, that norms 2 and 3 never occur,
and that the norm-one units are exactly positive or negative one.

These are mathematical ingredients for an explicit ring-of-integers
and ideal-class computation. They do NOT identify Heegner heights or
establish Gross-Zagier, Kolyvagin, or BSD.
-/
namespace GPT6HeegnerLocal

def norm31 (x y : ℤ) : ℤ := x^2 + x*y + 8*y^2

theorem norm31_diagonal_identity (x y : ℤ) :
    4*norm31 x y = (2*x+y)^2 + 31*y^2 := by
  dsimp [norm31]
  ring

theorem norm31_nonnegative (x y : ℤ) :
    0 ≤ norm31 x y := by
  have hh := norm31_diagonal_identity x y
  have hs : 0 ≤ (2*x+y)^2 := sq_nonneg _
  have ht : 0 ≤ y^2 := sq_nonneg _
  omega

private theorem abs_y_sq_one_of_nonzero (y:ℤ) (hy:y ≠ 0) :
    1 ≤ y^2 := by
  have hcase : y ≤ -1 ∨ 1 ≤ y := by omega
  rcases hcase with hn|hp
  · nlinarith
  · nlinarith

private theorem no_integer_square_two (x:ℤ) (hx:x^2=2) : False := by
  have hlow : -1 ≤ x := by nlinarith
  have hhigh : x ≤ 1 := by nlinarith
  interval_cases x <;> norm_num at hx

private theorem no_integer_square_three (x:ℤ) (hx:x^2=3) : False := by
  have hlow : -1 ≤ x := by nlinarith
  have hhigh : x ≤ 1 := by nlinarith
  interval_cases x <;> norm_num at hx

theorem norm31_no_two (x y : ℤ) : norm31 x y ≠ 2 := by
  intro hh
  have hdiag : (2*x+y)^2+31*y^2=8 := by
    rw [← norm31_diagonal_identity]
    rw [hh]
    ring
  have hy : y=0 := by
    by_contra hn
    have hs := abs_y_sq_one_of_nonzero y hn
    nlinarith [sq_nonneg (2*x+y)]
  have hx : x^2=2 := by
    simpa [hy,norm31] using hh
  exact no_integer_square_two x hx

theorem norm31_no_three (x y : ℤ) : norm31 x y ≠ 3 := by
  intro hh
  have hdiag : (2*x+y)^2+31*y^2=12 := by
    rw [← norm31_diagonal_identity]
    rw [hh]
    ring
  have hy : y=0 := by
    by_contra hn
    have hs := abs_y_sq_one_of_nonzero y hn
    nlinarith [sq_nonneg (2*x+y)]
  have hx : x^2=3 := by
    simpa [hy,norm31] using hh
  exact no_integer_square_three x hx

theorem norm31_one_implies_unit
    (x y : ℤ) (hh : norm31 x y=1) :
    y=0 ∧ (x=1 ∨ x= -1) := by
  have hdiag : (2*x+y)^2+31*y^2=4 := by
    rw [← norm31_diagonal_identity]
    rw [hh]
    ring
  have hy : y=0 := by
    by_contra hn
    have hs := abs_y_sq_one_of_nonzero y hn
    nlinarith [sq_nonneg (2*x+y)]
  refine ⟨hy,?_⟩
  have hx : x^2=1 := by
    simpa [hy,norm31] using hh
  have hf : (x-1)*(x+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h|h
  · left; omega
  · right; omega

theorem omega_has_norm_eight : norm31 0 1=8 := by
  decide

theorem omega_conjugate_has_norm_eight : norm31 1 (-1)=8 := by
  decide

#print axioms norm31_diagonal_identity
#print axioms norm31_nonnegative
#print axioms norm31_no_two
#print axioms norm31_no_three
#print axioms norm31_one_implies_unit
#print axioms omega_has_norm_eight
end GPT6HeegnerLocal
