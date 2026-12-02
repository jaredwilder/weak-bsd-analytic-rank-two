import Prime7Prime19CMBridge
import Heegner31ProperEquivalence
import Mathlib
/-!
Exact p=19 horizontal Heegner-neighbor forms from the SAME genuine
conductor N=217152800 CM tau0 of D=-31. The two b-roots 8 and 14
are the two NONPRINCIPAL class-orbit members (2,-1,4) and (2,1,4),
proved via explicit SL2(Z) matrices, not PARI output as assumptions.
These are form equivalences, not (yet) a modular/Galois point trace.
-/
namespace GPT6HardTrace
open GPT6HeegnerLocal
set_option maxHeartbeats 100000000

theorem true_CM31_p19_horizontal_root8_disc :
  (-3500835663:ℤ)^2-4*4125903200*742616207 = -31 := by
  norm_num

theorem true_CM31_p19_horizontal_root14_disc :
  (-6106669263:ℤ)^2-4*4125903200*2259590669 = -31 := by
  norm_num

theorem actual_CM31_p19_root8_proper_class2negative :
  ProperlyEquivalent (4125903200,-3500835663,742616207) (2,-1,4) := by
  refine ⟨13775,-1529,32469,-3604,?_,?_⟩
  · norm_num
  · norm_num [formTransform]

theorem actual_CM31_p19_root14_proper_class2positive :
  ProperlyEquivalent (4125903200,-6106669263,2259590669) (2,1,4) := by
  refine ⟨16161,-20935,21838,-28289,?_,?_⟩
  · norm_num
  · norm_num [formTransform]

#print axioms true_CM31_p19_horizontal_root8_disc
#print axioms true_CM31_p19_horizontal_root14_disc
#print axioms actual_CM31_p19_root8_proper_class2negative
#print axioms actual_CM31_p19_root14_proper_class2positive
end GPT6HardTrace
