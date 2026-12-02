import FormActionComp
import ShearShort
/-!
EXPERIMENTAL hard-math FULL GAUSS REDUCTION EXISTENCE for D=-31.

For EVERY integer triple (a,b,c) with a>0 and b²-4ac=-31,
construct (by a strict descent on the leading coefficient a)
a genuinely Gauss-REDUCED form (A,B,C) with the SAME discriminant
and an actual SL2(Z) determinant+1 integral change of basis linking
the original to the reduced form. No numerical class enumeration and
no presupposed Gauss-reduction algorithm/theorem.

The peer's actual class-group/Heegner ideal arithmetic is separate.
This does NOT prove Gross-Zagier/Kolyvagin, first Mellin moment zero,
E2605 weak BSD, or general BSD.
-/
namespace GPT6CM31GaussDescent
open GPT6HeegnerLocal GPT6CM31AllReduced
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem any_discriminant_minus31_form_reduces
    (a b c:ℤ) (ha:0<a) (hDisc:b^2-4*a*c=-31) :
    ∃ (A B C:ℤ), ReducedMinus31 A B C ∧
      ProperlyEquivalent (a,b,c) (A,B,C) := by
  have aux : ∀ n:ℕ, ∀ a b c:ℤ,
      a.toNat=n → 0<a → b^2-4*a*c=-31 →
      ∃ (A B C:ℤ), ReducedMinus31 A B C ∧
        ProperlyEquivalent (a,b,c) (A,B,C) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b c hn ha hDisc
      let m : ℤ := shearChoice a b
      let B : ℤ := b+2*a*m
      let C : ℤ := c+b*m+a*m^2
      have hB : -a<B ∧ B≤a := shearChoice_short a b ha
      have hDisc1 : B^2-4*a*C=-31 := by
        calc
          B^2-4*a*C = b^2-4*a*c := by dsimp [B,C]; ring
          _ = -31 := hDisc
      have hCpos : 0<C := by
        by_contra hnC
        have hCnon : C≤0 := le_of_not_gt hnC
        have hmul : 4*a*C≤0 :=
          mul_nonpos_of_nonneg_of_nonpos (by omega) hCnon
        nlinarith [sq_nonneg B]
      have hAbs : |B|≤a := abs_le.mpr ⟨le_of_lt hB.1,hB.2⟩
      have hShear : ProperlyEquivalent (a,b,c) (a,B,C) :=
        properlyEquivalent_shear a b c m
      have hTrans : ProperlyEquivalent (a,b,c) (C,-B,a) :=
        properlyEquivalent_transitive (a,b,c) (a,B,C) (C,-B,a)
          hShear (properlyEquivalent_swap a B C)
      by_cases hCsmall : C<a
      · have hk : C.toNat < n := by omega
        have hDiscSwap : (-B)^2-4*C*a=-31 := by nlinarith [hDisc1]
        obtain ⟨A',B',C',hReduced,hEquiv'⟩ :=
          ih (C.toNat) hk C (-B) a rfl hCpos hDiscSwap
        exact ⟨A',B',C',hReduced,
          properlyEquivalent_transitive (a,b,c) (C,-B,a)
            (A',B',C') hTrans hEquiv'⟩
      · have hCge : a≤C := le_of_not_gt hCsmall
        by_cases hTieBad : C=a ∧ B<0
        · have hReduced : ReducedMinus31 C (-B) a := by
            refine ⟨hCpos,?_,?_,?_,?_⟩
            · simpa only [abs_neg,hTieBad.1] using hAbs
            · omega
            · nlinarith [hDisc1]
            · intro _; omega
          exact ⟨C,-B,a,hReduced,hTrans⟩
        · have hReduced : ReducedMinus31 a B C := by
            refine ⟨ha,hAbs,hCge,hDisc1,?_⟩
            intro ht
            rcases ht with hEqAbs|hEq
            · by_contra hneg
              have hh : B<0 := lt_of_not_ge hneg
              have hb_abs : |B|=-B := abs_of_neg hh
              omega
            · by_contra hneg
              have hh : B<0 := lt_of_not_ge hneg
              exact hTieBad ⟨hEq.symm,hh⟩
          exact ⟨a,B,C,hReduced,hShear⟩
  exact aux a.toNat a b c rfl ha hDisc

#print axioms any_discriminant_minus31_form_reduces
end GPT6CM31GaussDescent
