import E34Genuine136GaussExact
import ClaudeE34CharacterLegendre
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
/-! True bridge from the ACTUAL primitive Dirichlet χ136 in Claude's
complex Farey/Birch formula to the true Legendre quadratic twist (34/p)
of the original E34 vs E32 Hasse-Weil Euler coefficients for every
odd good prime p ≠17. No assumed Frobenius law or fake local factor. -/
namespace E34ComplexPeriod
open E34ManinCertificate
set_option maxHeartbeats 1500000
noncomputable section

private theorem chi136_finite_jacobi :
  ∀ a:Fin 136,
    quadraticCharacter136 a.val = ZMod.χ₈ (a.val:ZMod 8) *
      jacobiSym (a.val:ℤ) 17 := by
  decide +kernel

theorem true_chi136_all_natural_numbers (n:ℕ) :
  actualQuadraticCharacter136 (n:ZMod 136) =
    ((ZMod.χ₈ (n:ZMod 8):ℤ) * jacobiSym (n:ℤ) 17:ℂ) := by
  let a:Fin 136 := ⟨n%136,Nat.mod_lt n (by norm_num)⟩
  have h136 : (n:ZMod 136)=(a.val:ZMod 136) := by
    change (n:ZMod 136)=((n%136:ℕ):ZMod 136)
    simp
  have h8 : (n:ZMod 8)=(a.val:ZMod 8) := by
    change (n:ZMod 8)=((n%136:ℕ):ZMod 8)
    have he: n%8=(n%136)%8 := by
      rw [Nat.mod_mod_of_dvd n (by norm_num : 8∣136)]
    calc
      (n:ZMod 8)=((n%8:ℕ):ZMod 8) := (ZMod.natCast_mod n 8).symm
      _ = (((n%136)%8:ℕ):ZMod 8) := congrArg (fun x:ℕ=>(x:ZMod 8)) he
      _ = ((n%136:ℕ):ZMod 8) := ZMod.natCast_mod (n%136) 8
  have hJ : jacobiSym (n:ℤ) 17=jacobiSym (a.val:ℤ) 17 := by
    apply jacobiSym.mod_left'
    change ((n:ℤ)%17)=(((n%136:ℕ):ℤ)%17)
    have he : n%17=(n%136)%17 := by
      rw [Nat.mod_mod_of_dvd n (by norm_num : 17∣136)]
    simpa [Int.natCast_mod] using congrArg (fun x:ℕ=>(x:ℤ)) he
  have hf:=chi136_finite_jacobi a
  calc
   actualQuadraticCharacter136 (n:ZMod 136) =
       actualQuadraticCharacter136 (a.val:ZMod 136) := by rw [h136]
   _ = (quadraticCharacter136 a.val:ℂ) := by
       rw [actualQuadraticCharacter136_correct]
       rw [ZMod.val_natCast_of_lt a.isLt]
   _ = ((ZMod.χ₈ (a.val:ZMod 8):ℤ)*jacobiSym (a.val:ℤ) 17:ℂ) := by
       exact_mod_cast hf
   _ = ((ZMod.χ₈ (n:ZMod 8):ℤ)*jacobiSym (n:ℤ) 17:ℂ) := by
       rw [h8,hJ]

/-- The true primitive χ136 Euler character matches the actual Legendre
quadratic-twist factor (34/p) at EVERY odd prime, no exceptional
false reciprocity factor or unknown character. p=17 naturally both zero. -/
theorem true_chi136_matches_actual_E34_local_quadratic_twist
 (p:ℕ)[hpF:Fact p.Prime](hp2:p≠2) :
  actualQuadraticCharacter136 (p:ZMod 136) =
   (quadraticChar (ZMod p) (34:ZMod p):ℂ) := by
  have hp : p.Prime := hpF.out
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have h8 : ZMod.χ₈ (p:ZMod 8) = quadraticChar (ZMod p) (2:ZMod p) := by
    have hh := quadraticChar_two (F:=ZMod p) hF
    rw [ZMod.card] at hh
    exact hh.symm
  have h17 : jacobiSym (p:ℤ) 17 = quadraticChar (ZMod p) (17:ZMod p) := by
    calc
      jacobiSym (p:ℤ) 17 = jacobiSym (17:ℤ) p :=
        (jacobiSym.quadratic_reciprocity_one_mod_four
           (a:=17) (b:=p) (by decide) (hp.odd_of_ne_two hp2)).symm
      _ = legendreSym p (17:ℤ) :=
        (jacobiSym.legendreSym.to_jacobiSym p 17).symm
      _ = quadraticChar (ZMod p) (17:ZMod p) := by
        simp [legendreSym]
  calc
   actualQuadraticCharacter136 (p:ZMod 136) =
     ((ZMod.χ₈ (p:ZMod 8):ℤ)*jacobiSym (p:ℤ) 17:ℂ) :=
       true_chi136_all_natural_numbers p
   _ = ((quadraticChar (ZMod p) (2:ZMod p):ℤ)*
       quadraticChar (ZMod p) (17:ZMod p):ℂ) := by rw [h8,h17]
   _ = (quadraticChar (ZMod p) (34:ZMod p):ℂ) := by
       have he : quadraticChar (ZMod p) (34:ZMod p) =
          quadraticChar (ZMod p) (2:ZMod p)*quadraticChar (ZMod p) (17:ZMod p) := by
         have h217 : (34:ZMod p) = (2:ZMod p) * 17 := by norm_num
         rw [h217, map_mul]
       exact_mod_cast he.symm

#print axioms chi136_finite_jacobi
#print axioms true_chi136_all_natural_numbers
#print axioms true_chi136_matches_actual_E34_local_quadratic_twist
end
end E34ComplexPeriod
