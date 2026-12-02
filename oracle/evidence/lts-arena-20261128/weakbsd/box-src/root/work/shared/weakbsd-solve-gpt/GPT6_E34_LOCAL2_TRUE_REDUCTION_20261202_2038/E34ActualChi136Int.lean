import E34ActualTwoEuler
import E34LocalChiBridge
import E34ActualBad17
import FearlessSquarefreeCoeff
import Mathlib
/-!
Canonical multiplicative integer quadratic Dirichlet character
attached to E34/E32 local twist for EVERY natural coefficient n.
No wrong Jacobi symbol with even denominator 34, and no fabricated
quadratic character from an empirical lookup.
-/
namespace E34Local2
open E34ManinCertificate E34ComplexPeriod
set_option maxHeartbeats 1500000
noncomputable section

noncomputable def trueChi136Int : ℕ →* ℤ where
  toFun := fun n => quadraticCharacter136 (n%136)
  map_one' := by decide +kernel
  map_mul' := by
    intro a b
    have hh := (actualQuadraticCharacter136).map_mul (a:ZMod 136) (b:ZMod 136)
    have hpoint (x:ZMod 136):
        actualQuadraticCharacter136.toMonoidHom x =
          (quadraticCharacter136 x.val:ℂ) := by
      rfl
    have he : (((quadraticCharacter136 ((a*b)%136):ℤ):ℂ)) =
      (quadraticCharacter136 (a%136):ℂ) *
      (quadraticCharacter136 (b%136):ℂ) := by
      rw [hpoint, hpoint, hpoint] at hh
      simpa [ZMod.val_natCast, ZMod.val_mul] using hh
    exact_mod_cast he

/-- Genuine original Dirichlet quadratic character, checked at EVERY
odd good prime against the actual (34/p) Frobenius twist factor. -/
theorem trueChi136Int_prime (p:ℕ) [hp:Fact p.Prime] (h2:p≠2) :
  trueChi136Int p = quadraticChar (ZMod p) (34:ZMod p) := by
  have hh := E34ComplexPeriod.true_chi136_matches_actual_E34_local_quadratic_twist p h2
  change ((quadraticCharacter136 (p%136):ℤ):ℂ) =
      (quadraticChar (ZMod p) (34:ZMod p):ℂ) at hh
  exact_mod_cast hh

/-- The actual wild prime p=2 has χ136(p)=0 in our genuine
integer-valued monoid morphism. -/
theorem trueChi136Int_two : trueChi136Int 2=0 := by decide +kernel

theorem trueChi136Int_seventeen : trueChi136Int 17=0 := by decide +kernel

#print axioms trueChi136Int
#print axioms trueChi136Int_prime
#print axioms trueChi136Int_two
#print axioms trueChi136Int_seventeen
end
end E34Local2
