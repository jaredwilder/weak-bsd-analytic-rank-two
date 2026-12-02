import Mathlib
/-!
Constructive Euclidean Gauss basis shear for arbitrary integral binary
quadratic forms: given positive leading coefficient a, choose m
explicitly via integer Euclidean division so the transformed
middle coefficient b+2am obeys -a<b'<=a.
This is the key fully exact reduction invariant before true
well-founded Gauss descent; no numerical search or custom axioms.
-/
namespace GPT6CM31GaussDescent
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

def shearChoice (a b:ℤ):ℤ :=
  -((b+a-1)/(2*a))

theorem shearChoice_short (a b:ℤ) (ha:0<a) :
    -a < b+2*a*shearChoice a b ∧
    b+2*a*shearChoice a b ≤ a := by
  let n:ℤ:=2*a
  let x:ℤ:=b+a-1
  have hn : 0<n := by dsimp [n]; omega
  have hr0 : 0 ≤ x%n := Int.emod_nonneg x (ne_of_gt hn)
  have hr1 : x%n < n := Int.emod_lt_of_pos x hn
  have heq : b+2*a*shearChoice a b=x%n-a+1 := by
    have hh := Int.emod_add_mul_ediv x n
    dsimp [x,n,shearChoice] at *
    nlinarith only [hh]
  have hnEq : n = 2*a := rfl
  constructor
  · rw [heq]
    omega
  · rw [heq]
    omega

#print axioms shearChoice_short
end GPT6CM31GaussDescent
