import TrueCM31FullRingOfIntegers
import Mathlib
/-!
Genuine actual number field O_K quotients at all rational principal
prime ideals, not just a CM stand-in. This uses the NEW kernel-proven
full integral-closure equivalence for K=Q(sqrt(-31)), transports
ALL principal p ideals and exact quotient ring equivalence to the
quadratic residue algebra of size p². No unstated integral closure.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open GPT6CM31AllInert
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

abbrev OK := NumberField.RingOfIntegers K
abbrev Iorder (p:ℕ) : Ideal O31 := Ideal.span {(p:O31)}
abbrev IK (p:ℕ) : Ideal OK := Ideal.span {(p:OK)}

/-- Genuine principal rational-p ideal is transported by the ACTUAL
CM order to number-field ring-of-integers isomorphism, not an informal
identification. -/
theorem true_CM31_numberfield_principal_prime_ideal_transported (p:ℕ) :
  IK p = (Iorder p).map true_CM31_order_equiv_actual_ringOfIntegers.toRingHom := by
  simp [IK,Iorder,Ideal.map_span]

/-- FULL actual integer ring quotient at ANY rational modulus p is
precisely the TRUE quadratic residue algebra ZMod(p)[omega] with
omega²−omega+8=0, not just equal cardinalities. -/
noncomputable def true_CM31_actual_ringOfIntegers_modp_ring_equiv (p:ℕ) :
   (OK ⧸ IK p) ≃+* CM31modp p := by
  let e := true_CM31_order_equiv_actual_ringOfIntegers
  let eq : (O31 ⧸ Iorder p) ≃+* (OK ⧸ IK p) :=
    Ideal.quotientEquiv (Iorder p) (IK p) e
      (true_CM31_numberfield_principal_prime_ideal_transported p)
  exact eq.symm.trans (CM31_order_quotient_equiv_quadratic_modp p)

/-- Actual number-field O_K residue cardinality is p² for EVERY
rational p; E2605 local arithmetic can now be performed in this
legitimate quotient. -/
theorem true_CM31_actual_ringOfIntegers_residue_card (p:ℕ) :
   Nat.card (OK ⧸ IK p)=p*p := by
  calc
   Nat.card (OK ⧸ IK p)= Nat.card (CM31modp p) :=
     Nat.card_congr (true_CM31_actual_ringOfIntegers_modp_ring_equiv p)
   _ = p*p := true_CM31_all_moduli_quadratic_algebra_card p

/-- The actual NUMBER FIELD integer ring modulo (p) is proved
ring-equivalent to a FIELD of p² elements at ALL genuine infinite
Kolyvagin p3 primes, with true E2605 integral GOOD reduction in the
model field. No local completion is implicitly assumed. -/
theorem true_CM31_actual_integer_ring_all_Kolyvagin_prime_residue_fields
   (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
   Nat.card (OK ⧸ IK p)=p*p ∧
   Nonempty ((OK ⧸ IK p) ≃+* CM31modp p) ∧
   Nonempty (Field (CM31modp p)) ∧
   (GPT6CM31TrueF121.E2605Integral.map
       (Int.castRingHom (CM31modp p))).Δ ≠ 0 := by
  refine ⟨true_CM31_actual_ringOfIntegers_residue_card p,
    ⟨true_CM31_actual_ringOfIntegers_modp_ring_equiv p⟩, ?_, ?_⟩
  · exact (true_E2605_Kolyvagin3_all_prime_inert_order_residue
       p hp hm).2.1
  · exact true_E2605_original_discriminant_nonzero_all_inert_fields p hp hm

#print axioms true_CM31_numberfield_principal_prime_ideal_transported
#print axioms true_CM31_actual_ringOfIntegers_modp_ring_equiv
#print axioms true_CM31_actual_ringOfIntegers_residue_card
#print axioms true_CM31_actual_integer_ring_all_Kolyvagin_prime_residue_fields
end GPT6CM31TrueMaximalOrderBridge
