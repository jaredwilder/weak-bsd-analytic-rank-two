import Mathlib
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Tactic.ComputeDegree
/-!
Genuine odd-prime (p=3) geometric division attack for the TRUE
congruent-number curve y²=x³−a²x over any algebraically closed
characteristic-zero field. This attacks a missing algebraic closure
p=3 division premise in the genuine Kolyvagin descent interface.

The polynomial below is x([3]Q)-target x, multiplied by the exact
3-division denominator. We PROVE no spurious denominator roots and
existence of a root over an algebraically closed field, not by
floating point or numerical oracle.
-/
namespace GPT6OddPrimeDivision
open Polynomial
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

section Core
variable {K:Type*} [Field K] [CharZero K]

def ψ₃ (a u:K) : K := 3*u^4-6*a^2*u^2-a^4

def φ₃ (a u:K) : K :=
  u^9+12*a^2*u^7+30*a^4*u^5-36*a^6*u^3+9*a^8*u

def curveValue (a u:K) : K := u^3-a^2*u

noncomputable def tripleNumerator (a x:K) : Polynomial K :=
    X^9 + C (12*a^2)*X^7 + C (30*a^4)*X^5 -
      C (36*a^6)*X^3 + C (9*a^8)*X -
      C x * (3*X^4-C (6*a^2)*X^2-C (a^4))^2

theorem tripleNumerator_eval (a x u:K) :
  (tripleNumerator a x).eval u = φ₃ a u - x*(ψ₃ a u)^2 := by
  simp [tripleNumerator,φ₃,ψ₃]

/-- The cubic multiplication equation is MONIC OF DEGREE 9
independently of the chosen target x. -/
theorem tripleNumerator_coeff_nine (a x:K) :
   (tripleNumerator a x).coeff 9 = 1 := by
  unfold tripleNumerator
  compute_degree!

theorem tripleNumerator_degree_nonzero (a x:K) :
   (tripleNumerator a x).degree ≠ 0 := by
  intro h
  have hh : (tripleNumerator a x).natDegree ≤ 0 :=
    (natDegree_le_iff_degree_le).mpr (by simpa [h])
  have he : (tripleNumerator a x).coeff 9=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [tripleNumerator_coeff_nine] at he
  exact one_ne_zero he

/-- Exact integer Bézout identity for the denominator ψ₃ and the
tripling numerator φ₃. An explicit polynomial resultant certificate,
valid for ALL nonzero a over ANY characteristic-zero field. -/
theorem bezout_division_polynomial (a u:K) :
    ((-63*u^8-747*a^2*u^6-1785*a^4*u^4+2499*a^6*u^2-1024*a^8) * ψ₃ a u +
       (189*u^3-405*a^2*u)*φ₃ a u) = (1024:K)*a^12 := by
  unfold ψ₃ φ₃
  ring

/-- A root of the ninth-degree triple-division numerator is NEVER
an illegal pole of the division polynomial, provided a ≠ 0. -/
theorem tripleNumerator_root_denominator_ne_zero (a x u:K) (ha:a≠0)
   (hroot:(tripleNumerator a x).eval u=0) : ψ₃ a u≠0 := by
  intro hp
  have hφ : φ₃ a u=0 := by
    rw [tripleNumerator_eval] at hroot
    rw [hp] at hroot
    simpa using hroot
  have hb := bezout_division_polynomial a u
  rw [hp,hφ] at hb
  have hh : (1024:K)*a^12≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  exact hh (by simpa using hb.symm)

/-- The essential EXISTENCE theorem: for every target affine
x-coordinate on the rank-three curve E_a, there exists a
geometrically VALID (nonpole) algebraic candidate for its third root.
No division hypotheses are assumed; follows from degree9,
algebraic closedness, and the explicit Bézout kernel identity. -/
theorem exists_ninth_degree_geometric_division_candidate
    [IsAlgClosed K] (a x:K) (ha:a≠0) :
    ∃ u:K, φ₃ a u = x*(ψ₃ a u)^2 ∧ ψ₃ a u≠0 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (tripleNumerator a x)
    (tripleNumerator_degree_nonzero a x)
  refine ⟨u,?_,tripleNumerator_root_denominator_ne_zero a x u ha hu.eq_zero⟩
  have hh := tripleNumerator_eval a x u
  rw [hu.eq_zero] at hh
  exact sub_eq_zero.mp hh.symm

#print axioms tripleNumerator_coeff_nine
#print axioms tripleNumerator_degree_nonzero
#print axioms bezout_division_polynomial
#print axioms tripleNumerator_root_denominator_ne_zero
#print axioms exists_ninth_degree_geometric_division_candidate
end Core
end GPT6OddPrimeDivision
