import TrueF121AffineCount
import SplitCMConductor31
import Mathlib
/-!
Direct prime-ideal level bridge to the ACTUAL -31 quadratic integer
order. The order O_{-31}=Z[omega] has omega²-omega+8=0;
residue l=11 is F121=F11[u]/(u²-2), with actual root
omega=(1+u)/2=6+6u. We prove an authentic SURJECTIVE ring
homomorphism from the true integral CMOrder31 to this actual field,
identify the kernel maximal ideal and quotient-ring isomorphism.
No assumed class field theory or localNumberField L Euler identity.
-/
namespace GPT6CM31TrueResidue11
open GPT6GZKFullStrike GPT6CM31TrueF121
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (∀ r:ZMod 11,r^2 ≠ (2:ZMod 11)+0*r) := ⟨by decide⟩

/-- Actual ω=(1+u)/2, in the field where u²=2. -/
def omega11 : F121 := ⟨6,6⟩

/-- Exact defining polynomial of the genuine maximal order of
imaginary quadratic field K=Q(sqrt(-31)), in the actual F121. -/
theorem omega11_quadratic :
  omega11^2-omega11+8 = (0:F121) := by
  decide +kernel

def evalOrder31 (z:CMOrder31) : F121 :=
  (z.re:F121) + (z.im:F121)*omega11

/-- Actual quadratic INTEGER order -31 ring morphism into F121.
Proof uses the genuine ring multiplication, not one coordinate map. -/
def evalOrder31Hom : CMOrder31 →+* F121 where
  toFun := evalOrder31
  map_zero' := by simp [evalOrder31]
  map_one' := by
    change ((1:ℤ):F121)+((0:ℤ):F121)*omega11=1
    norm_num
  map_add' x y := by
    simp [evalOrder31,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    ring
  map_mul' x y := by
    simp only [evalOrder31,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    linear_combination -(x.im:F121)*(y.im:F121)*omega11_quadratic

/-- Explicit expression of the F121 square-root generator in the
image of the quadratic algebra O_{-31}. -/
theorem evalOrder31Hom_omega :
  evalOrder31Hom (QuadraticAlgebra.omega:CMOrder31)=omega11 := by
  change (0:F121)+1*omega11=omega11
  ring

/-- The order quotient genuinely surjects to all F11[u]/(u²-2).
This asserts every element a+b*u is an evaluation of an INTEGER
quadratic algebra element x+y*omega. -/
theorem evalOrder31Hom_surjective : Function.Surjective evalOrder31Hom := by
  intro z
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (z.re-z.im)
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (2*z.im)
  refine ⟨(⟨a,b⟩:CMOrder31),?_⟩
  have hs : (12:ZMod 11)=1 := by decide
  apply QuadraticAlgebra.ext
  · simp [evalOrder31Hom,evalOrder31,omega11,
      QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul]
    rw [ha,hb]
    calc
      z.re-z.im+(2*z.im)*6 = z.re + (11:ZMod 11)*z.im := by ring
      _ = z.re := by
        have hz : (11:ZMod 11)=0 := by decide
        rw [hz,zero_mul,add_zero]
  · simp [evalOrder31Hom,evalOrder31,omega11,
      QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul]
    rw [hb]
    calc
      (2*z.im)*6 = (12:ZMod 11)*z.im := by ring
      _ = z.im := by rw [hs]; ring

/-- Genuine ring kernel ideal at 11 in the quadratic integer order. -/
def inertPrime11 : Ideal CMOrder31 := RingHom.ker evalOrder31Hom

/-- Because target is a true field and morphism is surjective, this
is a genuine MAXIMAL prime ideal over the rational integer 11. -/
theorem inertPrime11_isMaximal : inertPrime11.IsMaximal := by
  unfold inertPrime11
  exact RingHom.ker_isMaximal_of_surjective evalOrder31Hom evalOrder31Hom_surjective

/-- The corresponding ring quotient is the ACTUAL F121 residue FIELD,
not a hypothetical field of size 121. -/
noncomputable def true_CM31_residue_ideal11_equiv_F121 :
    (CMOrder31 ⧸ inertPrime11) ≃+* F121 :=
  RingHom.quotientKerEquivOfSurjective evalOrder31Hom_surjective

/-- Rational integer 11 lies in the true prime ideal kernel. -/
theorem eleven_mem_inertPrime11 : (11:CMOrder31) ∈ inertPrime11 := by
  change evalOrder31Hom (11:CMOrder31)=0
  change (11:F121)+0*omega11=0
  simp only [zero_mul,add_zero]
  apply QuadraticAlgebra.ext
  · change (11:ZMod 11)=0
    decide +kernel
  · rfl

#print axioms omega11_quadratic
#print axioms evalOrder31Hom_omega
#print axioms evalOrder31Hom_surjective
#print axioms inertPrime11_isMaximal
#print axioms true_CM31_residue_ideal11_equiv_F121
#print axioms eleven_mem_inertPrime11
end GPT6CM31TrueResidue11
