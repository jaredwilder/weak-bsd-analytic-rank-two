import Mathlib
/-!
EXACT COMPLETE GAUSS REDUCED FORM ENUMERATION FOR D=-31.

Independent of peer partial 'three representatives', prove that EVERY
positive definite primitive-or-not binary quadratic INTEGER form
(a,b,c) of discriminant -31 satisfying Gauss reduction
  a>0, |b|<=a<=c,
with standard tie normalization b>=0 when |b|=a or a=c,
is *ONE OF EXACTLY THREE*:
  (1,1,8), (2,-1,4), (2,1,4).

The key uniform inequality 3*a^2 <=31 bounds a<=3,
and exact integer divisibility excludes every other b.
There is NO classgroup correspondence or reduction-existence
theorem assumed here; this is honest completeness of REDUCED triples,
not yet a proof |ClassGroup(O)|=3 or BSD.
-/
namespace GPT6CM31AllReduced
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

def ReducedMinus31 (a b c:ℤ) : Prop :=
  0<a ∧ |b|≤a ∧ a≤c ∧ b^2-4*a*c=-31 ∧
  ((|b|=a ∨ a=c) → 0≤b)

theorem reduced_minus31_has_only_three_triples
    (a b c:ℤ) (h:ReducedMinus31 a b c) :
    (a=1 ∧ b=1 ∧ c=8) ∨
    (a=2 ∧ b=-1 ∧ c=4) ∨
    (a=2 ∧ b=1 ∧ c=4) := by
  obtain ⟨ha,hb,hac,hDisc,hTie⟩:=h
  have hbLow : -a≤b := (abs_le.mp hb).1
  have hbUp : b≤a := (abs_le.mp hb).2
  have hMul : 0≤(a-b)*(a+b) :=
    mul_nonneg (by omega) (by omega)
  have hBsq : b^2≤a^2 := by nlinarith
  have hAc : a^2≤a*c := by
    nlinarith [mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hac)]
  have hASq : 3*a^2≤31 := by nlinarith
  have haBound : 1≤a ∧ a≤3 := by
    constructor
    · omega
    · nlinarith
  have hbBound : -3≤b ∧ b≤3 := by constructor <;> omega
  have haLo : 1 ≤ a := haBound.1
  have haHi : a ≤ 3 := haBound.2
  have hbLo : -3 ≤ b := hbBound.1
  have hbHi : b ≤ 3 := hbBound.2
  interval_cases a <;> interval_cases b <;>
    norm_num [ReducedMinus31] at * <;> omega

theorem reduced_minus31_three_instances :
    ReducedMinus31 1 1 8 ∧
    ReducedMinus31 2 (-1) 4 ∧
    ReducedMinus31 2 1 4 := by
  norm_num [ReducedMinus31]

#print axioms reduced_minus31_has_only_three_triples
#print axioms reduced_minus31_three_instances
end GPT6CM31AllReduced
