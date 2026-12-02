import Mathlib
/-! Genuine three-torsion obstruction for every congruent-number curve:
a nonzero 3-torsion point forces sqrt(3) into the field. This is obtained
from the actual Mathlib elliptic group law, not a division-polynomial
claim taken on trust. -/
namespace CrossCloseThree
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

def E (n : K) : Affine K := ⟨0,0,0,-n^2,0⟩

theorem three_torsion_forces_square (n : K) (hn : n ≠ 0)
    (P : (E n).Point) (hp : 3 • P = 0) (hne : P ≠ 0) :
    IsSquare (3 : K) := by
  cases P with
  | zero => exact (hne rfl).elim
  | some x y h =>
    let P' : (E n).Point := Point.some x y h
    change 3 • P' = 0 at hp
    change P' ≠ 0 at hne
    have h2 : P'+P' = -P' := by
      rw [three_nsmul] at hp
      exact eq_neg_of_add_eq_zero_right hp
    have hy : y ≠ (E n).negY x y := by
      intro he
      have hh : P'+P' = 0 := Point.add_self_of_Y_eq he
      rw [hh] at h2
      exact hne (by simpa using h2.symm)
    have hy0 : y ≠ 0 := by
      intro he
      apply hy
      simp [E,Affine.negY,he]
    change Point.some x y h + Point.some x y h = -Point.some x y h at h2
    rw [Point.add_some (fun hh => hy hh.2),Point.neg_some] at h2
    have hx := (Point.some.inj h2).1
    rw [Affine.addX,Affine.slope_of_Y_ne rfl hy] at hx
    simp [E,Affine.negY] at hx
    have he : y^2 = x^3-n^2*x := by
      simpa [E,Affine.equation_iff,sub_eq_add_neg] using h.1
    have hs : ((3*x^2-n^2)/(2*y))^2 = 3*x := by
      rw [show 2*y = y+y by ring,sub_eq_add_neg]
      linear_combination hx
    have hpoly : 3*(x^2-n^2)^2=4*n^4 := by
      field_simp [hy0] at hs
      linear_combination -hs - 12*x*he
    refine ⟨3*(x^2-n^2)/(2*n^2),?_⟩
    field_simp [hn]
    linear_combination -hpoly

theorem no_three_torsion (n : K) (hn : n ≠ 0) (h3 : ¬ IsSquare (3:K))
    (P : (E n).Point) (hp : 3 • P = 0) : P = 0 := by
  by_contra hne
  exact h3 (three_torsion_forces_square n hn P hp hne)

#print axioms three_torsion_forces_square
#print axioms no_three_torsion
end CrossCloseThree
