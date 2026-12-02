import ActualFiniteKummer
import InfiniteTrueKolyvaginLocalGroup
/-! Specialization to the reduction of the integral short model of E2605. -/
namespace CrossCloseArithmetic
noncomputable section
variable (F : Type) [Field F] [DecidableEq F] (l : ℕ) [Fact l.Prime] [CharP F l] [IsAlgClosed F]
local instance : Algebra (ZMod l) F := ZMod.algebra F l

theorem E2605_aux_congruence (hm : l ≡ 11 [MOD 372]) : l % 12 = 11 := by
  change l % 372 = 11 at hm
  omega

theorem E2605_aux_b_nonzero (hm : l ≡ 11 [MOD 372]) : (2605 : ZMod l)^2 ≠ 0 := by
  apply pow_ne_zero
  intro hz
  have hd : l ∣ 2605 := (CharP.cast_eq_zero_iff (ZMod l) l 2605).mp hz
  apply BSDInfiniteKolyvagin.true_kolyvagin_prime_away_from_conductor l Fact.out hm
  exact_mod_cast hd

def E2605_actual_aux_Kummer_equiv (hm : l ≡ 11 [MOD 372]) :=
  actualFiniteKummerEquiv F l ((2605 : ZMod l)^2)
    (E2605_aux_congruence l hm) (E2605_aux_b_nonzero l hm)

#print axioms E2605_aux_congruence
#print axioms E2605_aux_b_nonzero
#print axioms E2605_actual_aux_Kummer_equiv
end
end CrossCloseArithmetic
