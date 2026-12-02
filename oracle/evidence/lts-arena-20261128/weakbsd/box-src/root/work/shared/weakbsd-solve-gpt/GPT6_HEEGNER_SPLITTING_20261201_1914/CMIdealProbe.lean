import CMArithmetic31
import Norm31LocalArithmetic
import Mathlib
open GPT6GZKFullStrike
#check Ideal.span_pair_mul_span_pair
#check Ideal.mem_span_pair
#check Ideal.span_le
#check Ideal.subset_span
#check Ideal.mem_span_singleton
#check Ideal.span_singleton_mul_span_singleton
#check Ideal.mul_le
#check Ideal.mul_mem_mul
#check Ideal.mul_mem_right
#check Ideal.mul_mem_left
#check Ideal.mem_span_insert
#check Submodule.mem_span_insert
#check Ideal.span_insert
#check Ideal.span_pair_comm
#check Submodule.pow_succ
#check pow_two
#check Ideal.span_pair_add_right_mul
#check Ideal.span_pair_add_left_mul
#check QuadraticAlgebra.re_mul
#check QuadraticAlgebra.im_mul

namespace GPT6HeegnerLocal
abbrev R31 := GPT6GZKFullStrike.CMOrder31
def I2 : Ideal R31 := Ideal.span {((2:R31)), GPT6GZKFullStrike.cmOmega}
theorem omega_sq : GPT6GZKFullStrike.cmOmega^2 =
    GPT6GZKFullStrike.cmOmega - (8:R31) := by
  rw [pow_two]
  apply QuadraticAlgebra.ext <;>
    norm_num [GPT6GZKFullStrike.cmOmega,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
#print axioms omega_sq
end GPT6HeegnerLocal
