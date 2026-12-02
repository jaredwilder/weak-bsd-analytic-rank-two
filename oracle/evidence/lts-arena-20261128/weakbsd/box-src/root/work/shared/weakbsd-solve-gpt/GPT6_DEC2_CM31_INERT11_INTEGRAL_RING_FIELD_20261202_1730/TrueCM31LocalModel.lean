import TrueCM31Principal11
import TrueElevenIntegralLocalRelease
import Mathlib
/-!
Real integral elliptic model reduction over the TRUE quadratic
INTEGER ORDER O_{−31} modulo the proven INERT principal prime (11).
Kernel constructs the quotient ring (O_{−31}/(11)) and its explicit
isomorphism to F_121, then maps the true E2605 integral Weierstrass
curve through it. The resulting smooth elliptic point group is the
same 144-element native F121 elliptic group already counted directly.
This materially closes the local ORDER residue-field bridge;
identifying O_{−31} abstractly with NumberField.ringOfIntegers(K31)
is still a separately missing theorem.
-/
namespace GPT6CM31TrueResidue11
open GPT6GZKFullStrike GPT6CM31TrueF121
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (∀ r:ZMod 11,r^2 ≠ (2:ZMod 11)+0*r) := ⟨by decide⟩

abbrev CM31Residue11 := CMOrder31 ⧸ Ideal.span {(11:CMOrder31)}

/-- True E2605 integral Weierstrass equation over the quotient
ring of the actual discriminant−31 quadratic order by its inert
prime (11). No made-up local field or rational reduction. -/
def E2605_reduction_over_quadratic_order_11 : WeierstrassCurve CM31Residue11 :=
  GPT6CM31TrueF121.E2605Integral.map (Int.castRingHom CM31Residue11)

/-- Exact native-field correspondence of the ACTUAL INTEGRAL CURVE:
map first from ℤ to O_{−31}/(11), then by the certified residue
ring equivalence to F_121. This is definitionally the same integral
reduction whose elliptic group has been kernel-counted as144. -/
theorem true_E2605_order_prime11_reduction_identified_with_F121 :
  E2605_reduction_over_quadratic_order_11.map
      true_CM31_integer_order_mod_11_ring_equiv_F121.toRingHom =
  GPT6CM31TrueF121.E11 := by
  change (GPT6CM31TrueF121.E2605Integral.map (Int.castRingHom CM31Residue11)).map
      true_CM31_integer_order_mod_11_ring_equiv_F121.toRingHom = _
  rw [WeierstrassCurve.map_map]
  have he : true_CM31_integer_order_mod_11_ring_equiv_F121.toRingHom.comp
       (Int.castRingHom CM31Residue11) = Int.castRingHom F121 := by
    apply RingHom.ext_int
  rw [he]
  exact GPT6CM31TrueF121.true_E2605_integral_reduction_at_11_is_E11

/-- The order-residue quadratic-field model has TRUE good reduction
at the inert (11) prime: the discriminant remains nonzero after
transport through the actual quadratic finite field equivalence. -/
theorem true_E2605_order11_good_reduction :
  (E2605_reduction_over_quadratic_order_11.map
    true_CM31_integer_order_mod_11_ring_equiv_F121.toRingHom).Δ ≠ 0 := by
  rw [true_E2605_order_prime11_reduction_identified_with_F121]
  exact GPT6CM31TrueF121.true_E2605_integral_reduction_at_11_nonsingular

/-- Local elliptic group 144 and true characteristic inert Euler
polynomial from the FULLY VERIFIABLE chain over O_{−31}/(11).
The finite group here is transported to F121 through a true ring
isomorphism, not an informal identification of quadratic fields. -/
theorem true_E2605_QUADRATIC_ORDER11_INERT_LOCAL_GEOMETRY_EULER :
  (E2605_reduction_over_quadratic_order_11.map
      true_CM31_integer_order_mod_11_ring_equiv_F121.toRingHom) =
      GPT6CM31TrueF121.E11 ∧
  (E2605_reduction_over_quadratic_order_11.map
      true_CM31_integer_order_mod_11_ring_equiv_F121.toRingHom).Δ ≠ 0 ∧
  Nat.card GPT6CM31TrueF121.AE11.Point=144 ∧
  GPT6CM31TrueLocalEuler.quadraticEuler
      (GPT6CM31TrueLocalEuler.a2605 11) 11 *
   GPT6CM31TrueLocalEuler.quadraticEuler
      (GPT6CM31TrueLocalEuler.a80755 11) 11 =
    1 - Polynomial.C (((11:ℤ)^2+1)-
      (Nat.card GPT6CM31TrueF121.AE11.Point:ℤ))*Polynomial.X^2 +
      Polynomial.C (121:ℤ)*Polynomial.X^4 := by
  exact ⟨true_E2605_order_prime11_reduction_identified_with_F121,
    true_E2605_order11_good_reduction,
    GPT6CM31TrueF121.true_E2605_reduction_over_F121_group_cardinality,
    GPT6CM31TrueF121.true_E2605_K31_inert_11_ELLIPTIC_GROUP_EULER_BRIDGE⟩

#print axioms true_E2605_order_prime11_reduction_identified_with_F121
#print axioms true_E2605_order11_good_reduction
#print axioms true_E2605_QUADRATIC_ORDER11_INERT_LOCAL_GEOMETRY_EULER
end GPT6CM31TrueResidue11
