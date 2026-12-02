import FearlessSquarefreeCoeff
import FearlessSquarefreeAnalytic
import Mathlib
/-! DIRECT FULL E34 WEAK BSD analytic input attack.  We derive the
ACTUAL 136-conductor quadratic twist; then directly target the
Hasse-Weil continuation and exact order 2, no assumed A1 or sorry. -/
namespace E34DirectAnalytic
open FearlessSquarefreeCoeff

private def chi8N : ℕ →* ℤ where
  toFun n := ZMod.χ₈ (n : ZMod 8)
  map_one' := by decide
  map_mul' a b := by
    change ZMod.χ₈ (((a*b:ℕ):ZMod 8)) =
      ZMod.χ₈ (a:ZMod 8) * ZMod.χ₈ (b:ZMod 8)
    rw [Nat.cast_mul]
    exact map_mul (ZMod.χ₈.toMonoidHom) _ _

private def chi34 : ℕ →* ℤ := chi8N * χJ 17

private theorem chi34_good_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
  chi34 p = quadraticChar (ZMod p) (34 : ZMod p) := by
  have ha := legendreSym.at_two (p:=p) hp2
  have hb := chiJ_reciprocity 17 (by decide) p hp2
  simp only [legendreSym, Int.cast_ofNat] at ha
  norm_cast at hb
  change ZMod.χ₈ (p:ZMod 8) * χJ 17 p = _
  rw [←ha, hb, show (34 : ZMod p) = 2*17 by norm_num, map_mul]

#print axioms chi34_good_prime
end E34DirectAnalytic
