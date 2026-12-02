import Prime19Maximal
import Prime7Maximal
import Mathlib
/-!
The two genuinely distinct split primes 7 and 19 in K=-31,
whose elliptic qlog Hecke operators have eigenvalue zero at E2605,
represent exactly the SAME nontrivial order-three ideal class.
No reciprocity or automatic vanishing is inferred from this fact.
-/
namespace GPT6HardTrace
open GPT6GZKFullStrike GPT6CMClass31
set_option maxHeartbeats 10000000

theorem actual_CM31_prime7_and_prime19_same_ideal_class :
  actualPrime7Class = actualPrime19Class := by
  rw [actual_CM31_prime7_class_eq_order3_square,
      actual_CM31_prime19_class_eq_order3_square]

#print axioms actual_CM31_prime7_and_prime19_same_ideal_class
end GPT6HardTrace
