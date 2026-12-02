import WholePrime
import ArithmeticResidue
import PortableDAG
/-! Prime-residue lane: no imports from the incompatible moment lane. -/
namespace FearlessResidueRoutes
open Campaign3Inverse Campaign2
theorem prime_close (h:PrimeSquareLaw) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD :=
  whole_iff_prime_square.mpr h
theorem residue_close (h:ArithmeticResidueLaw) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD :=
  whole_iff_arithmetic_residue.mpr h
end FearlessResidueRoutes
compile_portable_dag compiled_prime via FearlessResidueRoutes.prime_close using []
compile_portable_dag compiled_residue via FearlessResidueRoutes.residue_close using []
#print axioms compiled_prime
#print axioms compiled_residue
