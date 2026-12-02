import AllGoodKolyvaginIntegralReductionFixed
import K31TwistModel
import Mathlib
/-!
Real K31 local-global bridge, the arithmetic quadratic integer order
Z[(1+sqrt(-31))/2] embedded as an INTEGRAL SUBRING of the ACTUAL
NumberField.ringOfIntegers(Q(sqrt(-31))). This is not a fictional
CM order mapping into a field, but an actual number-field integral
inclusion. Surjectivity onto the WHOLE O_K remains separate.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open GPT6GZKFullStrike GPT6CM31AllInert
open GPT6ActualAuxProduct
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev O31 := CMOrder31
abbrev K := GPT6ActualAuxProduct.K31
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

/-- The arithmetic root omega=(1+sqrt(-31))/2. -/
def omegaInField : K :=
  ⟨(1/2:ℚ),(1/2:ℚ)⟩

/-- Actual order-to-field extension of the two integer basis coords.
This respects multiplication because ω²−ω+8=0. -/
def orderToField : O31 →+* K where
  toFun z := ⟨(z.re:ℚ)+(z.im:ℚ)/2,(z.im:ℚ)/2⟩
  map_zero' := by
    apply QuadraticAlgebra.ext <;> norm_num
  map_one' := by
    apply QuadraticAlgebra.ext <;>
      simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    all_goals push_cast; ring
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    all_goals push_cast; ring

/-- The original integral quadratic generator maps to the canonical
algebraic integer (1+sqrt(-31))/2. -/
theorem orderToField_omega :
  orderToField (QuadraticAlgebra.omega:O31)=omegaInField := by
  apply QuadraticAlgebra.ext <;> norm_num [orderToField,omegaInField]

/-- The actual order embeds in the true number field K31. -/
theorem orderToField_injective : Function.Injective orderToField := by
  intro x y he
  have hre := congrArg QuadraticAlgebra.re he
  have him := congrArg QuadraticAlgebra.im he
  change (x.re:ℚ)+(x.im:ℚ)/2=(y.re:ℚ)+(y.im:ℚ)/2 at hre
  change (x.im:ℚ)/2=(y.im:ℚ)/2 at him
  have hiQ : (x.im:ℚ)=(y.im:ℚ) := by linarith
  have hi:x.im=y.im := by exact_mod_cast hiQ
  have hrQ : (x.re:ℚ)=(y.re:ℚ) := by linarith
  have hr:x.re=y.re := by exact_mod_cast hrQ
  exact QuadraticAlgebra.ext hr hi

/-- Genuine root polynomial of the canonical algebraic integer. -/
theorem omegaInField_integral_polynomial :
  omegaInField^2-omegaInField+(8:K)=0 := by
  have he : (8:K)=⟨8,0⟩ := rfl
  rw [he]
  apply QuadraticAlgebra.ext <;>
    norm_num [omegaInField,pow_two,QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]

/-- Formal integrality of omega, proven by its actual monic
minimal polynomial, no assumed integrality of the ambient field. -/
theorem omegaInField_isIntegral : IsIntegral ℤ omegaInField := by
  let p : Polynomial ℤ :=
    Polynomial.X^2-Polynomial.X+Polynomial.C 8
  have hp:p.Monic := by
    dsimp [p]
    monicity <;> omega
  have hdeg:p.natDegree≠0 := by
    have hsmall : ((-(Polynomial.X:Polynomial ℤ)+Polynomial.C 8)).natDegree ≤ 1 := by
      compute_degree!
    have he : p.natDegree=2 := by
      have heq : p = (Polynomial.X:Polynomial ℤ)^2+
          (-(Polynomial.X:Polynomial ℤ)+Polynomial.C 8) := by
        dsimp [p]
        ring
      rw [heq]
      have hlt : ((-(Polynomial.X:Polynomial ℤ)+Polynomial.C 8)).natDegree <
        ((Polynomial.X:Polynomial ℤ)^2).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
        Polynomial.natDegree_X_pow]
    omega
  have hr : (Polynomial.aeval omegaInField) p=0 := by
    simp only [p, map_add, map_sub, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C]
    exact omegaInField_integral_polynomial
  exact IsIntegral.of_aeval_monic hp hdeg (by rw [hr]; exact isIntegral_zero)

/-- Any element in the explicit CM integer order really is an
algebraic integer in the genuine K31 number field. -/
theorem orderToField_isIntegral (z:O31) :
  IsIntegral ℤ (orderToField z) := by
  have he : orderToField z =
       (z.re:K)+(z.im:K)*omegaInField := by
    apply QuadraticAlgebra.ext <;>
      simp [orderToField,omegaInField,QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul,div_eq_mul_inv] <;> ring
  rw [he]
  exact (isIntegral_intCast z.re).add
    ((isIntegral_intCast z.im).mul omegaInField_isIntegral)

/-- The actual map from the explicit order into the full ring of
integers O_{Q(sqrt(-31))}, with proof its image is integral. -/
noncomputable def orderIntoRingOfIntegers :
  O31 →+* NumberField.RingOfIntegers K := by
  let f:O31 →+* K := orderToField
  refine {
    toFun := fun z => ⟨f z,orderToField_isIntegral z⟩
    map_one' := by
      apply Subtype.ext
      exact f.map_one
    map_mul' := by
      intro x y
      apply Subtype.ext
      exact f.map_mul x y
    map_zero' := by
      apply Subtype.ext
      exact f.map_zero
    map_add' := by
      intro x y
      apply Subtype.ext
      exact f.map_add x y }

/-- The actual number-field integral ring contains a copy of the
CM integer order. A full ring equivalence requires proving that
EVERY integral element has the needed half-integral coordinates. -/
theorem true_CM31_order_into_actual_ring_of_integers_injective :
  Function.Injective orderIntoRingOfIntegers := by
  intro x y he
  apply orderToField_injective
  change orderToField x=orderToField y
  exact congrArg (fun z:NumberField.RingOfIntegers K => (z:K)) he

#print axioms orderToField_injective
#print axioms omegaInField_integral_polynomial
#print axioms omegaInField_isIntegral
#print axioms orderToField_isIntegral
#print axioms true_CM31_order_into_actual_ring_of_integers_injective
end GPT6CM31TrueMaximalOrderBridge
