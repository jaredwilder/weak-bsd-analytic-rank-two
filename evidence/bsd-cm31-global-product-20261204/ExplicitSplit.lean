import SplitVal
namespace BSDExcept
open BSDLift IsDedekindDomain GPT6CM31TrueMaximalOrderBridge GPT6CM31AllInert
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h=>by nlinarith [sq_nonneg r]⟩

def rootSplit {F:Type*} [Field F] (r s:F) (hr:r^2=r-8) (hs:s^2=s-8) (hne:s-r≠0) :
    QuadraticAlgebra F (-8) 1 ≃+* (F×F) where
  toFun z := (z.re+r*z.im,z.re+s*z.im)
  invFun z := ⟨(s*z.1-r*z.2)/(s-r), (z.2-z.1)/(s-r)⟩
  left_inv z := by
    apply QuadraticAlgebra.ext <;> dsimp <;> field_simp [hne] <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp <;> field_simp [hne] <;> ring
  map_add' x y := by
    apply Prod.ext <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,Prod.fst_add,Prod.snd_add] <;> ring
  map_mul' x y := by
    apply Prod.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,Prod.fst_mul,Prod.snd_mul]
    · linear_combination -(x.im*y.im)*hr
    · linear_combination -(x.im*y.im)*hs

def explicitQuot (p:ℕ) (hp:p.Prime) (r s:ZMod p)
    (hr:r^2=r-8) (hs:s^2=s-8) (hne:s-r≠0) :
    (OK ⧸ IK p) ≃+* (ZMod p×ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (true_CM31_actual_ringOfIntegers_modp_ring_equiv p).trans (rootSplit r s hr hs hne)

def e2 : (OK ⧸ IK 2) ≃+* (ZMod 2×ZMod 2) :=
  explicitQuot 2 (by decide) 0 1 (by decide) (by decide) (by decide)

def e5 : (OK ⧸ IK 5) ≃+* (ZMod 5×ZMod 5) :=
  explicitQuot 5 (by decide) 2 4 (by decide) (by decide) (by decide)

def e521 : (OK ⧸ IK 521) ≃+* (ZMod 521×ZMod 521) :=
  explicitQuot 521 (by decide +kernel) 65 457 (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms e2
#print axioms e5
#print axioms e521
end
end BSDExcept
