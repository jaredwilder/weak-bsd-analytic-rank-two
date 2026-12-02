import E34GenuineComplexFarey
import Mathlib
/-! True quadratic Dirichlet character χ_136 attached to Q(√34),
constructed by the ACTUAL 136 residue-class formula used in Claude's
Farey certificate. Prove multiplicativity ON ALL residue classes and
nonunit vanishing with exact finite Lean kernel reduction. No
surrogate class or postulated χ. Main next obligation: primitivity and
identifying χ's Gauss twist with E34 analytic Hasse–Weil coefficients. -/
namespace E34ComplexPeriod
open E34ManinCertificate
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000
noncomputable section

private def chi136Raw (a:ZMod 136):ℤ := quadraticCharacter136 a.val

private theorem chi136_one : chi136Raw 1=1 := by
  decide +kernel

private theorem chi136_mul : ∀ a b:ZMod 136,
  chi136Raw (a*b)=chi136Raw a*chi136Raw b := by
  decide +kernel

private theorem chi136_nonunit : ∀ a:ZMod 136,
  ¬ IsUnit a → chi136Raw a=0 := by
  decide +kernel

noncomputable def actualQuadraticCharacter136 : DirichletCharacter ℂ 136 where
  toFun := fun a => (chi136Raw a : ℂ)
  map_one' := by
    change (chi136Raw (1:ZMod 136):ℂ)=1
    exact_mod_cast chi136_one
  map_mul' := by
    intro a b
    change (chi136Raw (a*b):ℂ)= (chi136Raw a:ℂ)*(chi136Raw b:ℂ)
    exact_mod_cast chi136_mul a b
  map_nonunit' := by
    intro a ha
    change (chi136Raw a:ℂ)=0
    exact_mod_cast chi136_nonunit a ha

theorem actualQuadraticCharacter136_correct (a:ZMod 136) :
  actualQuadraticCharacter136 a = (quadraticCharacter136 a.val:ℂ) := rfl

#print axioms actualQuadraticCharacter136_correct
end
end E34ComplexPeriod
