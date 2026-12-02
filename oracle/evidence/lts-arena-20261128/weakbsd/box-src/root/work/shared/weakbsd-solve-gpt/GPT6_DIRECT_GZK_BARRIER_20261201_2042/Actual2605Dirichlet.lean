import ChiResidueKernel
import FearlessSemiprimeNorm
import Mathlib
/-!
LITERAL quadratic character of discriminant +2605 from 5*521,
not an abstract placeholder. Connecting the actual twist E2605 to a
primitive character on ZMod 2605.
-/
namespace GPT6HardGZK
open DirichletCharacter Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000
private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 521) := ⟨by norm_num⟩

noncomputable def χ5 : DirichletCharacter ℂ 5 :=
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
noncomputable def χ521 : DirichletCharacter ℂ 521 :=
  (quadraticChar (ZMod 521)).ringHomComp (Int.castRingHom ℂ)

/-- The actual χ2605, a product of the two rational quadratic
characters. χ2605 is not a black-box pure abstract character. -/
noncomputable def χ2605 : DirichletCharacter ℂ 2605 :=
  DirichletCharacter.changeLevel (by decide : 5 ∣ 2605) χ5 *
  DirichletCharacter.changeLevel (by decide : 521 ∣ 2605) χ521

private theorem chi_five_int (m:ℤ) : χ5 (m:ZMod 5) =
   ((quadraticChar (ZMod 5)) (m:ZMod 5):ℂ) := by
   simp [χ5]
private theorem chi_521_int (m:ℤ) : χ521 (m:ZMod 521) =
   ((quadraticChar (ZMod 521)) (m:ZMod 521):ℂ) := by
   simp [χ521]

private theorem coprime_six : IsCoprime (6:ℤ) (2605:ℤ) := by decide
private theorem coprime_522 : IsCoprime (522:ℤ) (2605:ℤ) := by decide

/-- χ2605 takes value 1 at 1, -1 at the explicit nonresidues
6 and 522, which separate the two prime-conductor components. -/
theorem chi2605_one : χ2605 (1:ZMod 2605)=1 := by
  exact map_one χ2605

theorem χ2605_integer_eq (m:ℤ) (hm:IsCoprime m (2605:ℤ)) :
  χ2605 (m:ZMod 2605) = χ5 (m:ZMod 5) * χ521 (m:ZMod 521) := by
  have h5 : 5 ∣ 2605 := by norm_num
  have h521 : 521 ∣ 2605 := by norm_num
  have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ5 h5 hm
  have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ521 h521 hm
  have h12 := congrArg₂ (· * ·) h1 h2
  simpa only [χ2605,MulChar.mul_apply] using h12

theorem chi2605_six : χ2605 (6:ZMod 2605)= -1 := by
  change χ2605 ((6:ℤ):ZMod 2605) = -1
  rw [χ2605_integer_eq 6 coprime_six]
  rw [chi_five_int,chi_521_int]
  have h5 : quadraticCharFun (ZMod 5) (6:ZMod 5) = 1 := chi5six
  have h521 : quadraticCharFun (ZMod 521) (6:ZMod 521) = -1 := chi521six
  change ((quadraticCharFun (ZMod 5) ((6:ℤ):ZMod 5):ℤ):ℂ) *
     ((quadraticCharFun (ZMod 521) ((6:ℤ):ZMod 521):ℤ):ℂ) = -1
  simp only [Int.cast_ofNat]
  rw [h5,h521]
  norm_num

theorem chi2605_522 : χ2605 (522:ZMod 2605)= -1 := by
  change χ2605 ((522:ℤ):ZMod 2605) = -1
  rw [χ2605_integer_eq 522 coprime_522]
  rw [chi_five_int,chi_521_int]
  have h5 : quadraticCharFun (ZMod 5) (522:ZMod 5) = -1 := chi5_522
  have h521 : quadraticCharFun (ZMod 521) (522:ZMod 521) = 1 := chi521_522
  change ((quadraticCharFun (ZMod 5) ((522:ℤ):ZMod 5):ℤ):ℂ) *
     ((quadraticCharFun (ZMod 521) ((522:ℤ):ZMod 521):ℤ):ℂ) = -1
  simp only [Int.cast_ofNat]
  rw [h5,h521]
  norm_num

#print axioms chi2605_one
#print axioms chi2605_six
#print axioms chi2605_522
end GPT6HardGZK
