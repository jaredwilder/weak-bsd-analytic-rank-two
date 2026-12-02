import LevelHeegnerExactNonprincipal
import HeegnerFormsToCMIdeals31
import Mathlib
/-!
CONSISTENCY CHECK: exact class-group scaling of the 3 actual E2605
Heegner conductor-N ideals is compatible with a SINGLE oriented local
cyclic N-isogeny. We use the PLUS orientation because our canonical
integer ideal formula is (A,(B+sqrtD)/2). The sibling used the
MINUS orientation for (A,(-B+sqrtD)/2); the two are conjugate, NOT
identical. This proof prevents a dangerous orientation sign mismatch.
-/
namespace GPT6CMHeegnerScale
open GPT6GZKFullStrike GPT6CMClass31
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The two actual CM generators for the first two huge forms
vanish under the + conductor root, and the third one does also. -/
theorem T0_plus_orientation : cmPlusHom T0=0 := by
  change cmEvalRoot cmRootPlus T0=0
  norm_num [cmEvalRoot,cmRootPlus,T0,cmOmega,
    QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]

theorem T2_plus_orientation : cmPlusHom T2=0 := by
  change cmEvalRoot cmRootPlus T2=0
  norm_num [cmEvalRoot,cmRootPlus,T2,cmOmega,
    QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  decide

/-- Each of the 3 genuinely big Heegner-class ideals lies inside
the same conductor-level oriented PLUS root kernel. -/
theorem level0_oriented_plus : levelIdeal0 ≤ orientedPlusIdeal := by
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with h|h
  · subst x
    change cmPlusHom (217152800:O)=0
    decide
  · subst x
    exact T0_plus_orientation

theorem level1_oriented_plus : levelIdeal1 ≤ orientedPlusIdeal := by
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with h|h
  · subst x
    change cmPlusHom (1520069600:O)=0
    decide
  · subst x
    exact T0_plus_orientation

theorem level2_oriented_plus : levelIdeal2 ≤ orientedPlusIdeal := by
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with h|h
  · subst x
    change cmPlusHom (1520069600:O)=0
    decide
  · subst x
    exact T2_plus_orientation

/-- ACTUAL Galois conjugation sends any member of the three plus
conductor level ideals into the other-oriented minus kernel,
compatible with the peer class-group anti-involution. -/
theorem all_three_conjugate_into_minus (i:Fin 3) (z:O)
    (hz:z∈![levelIdeal0,levelIdeal1,levelIdeal2] i) :
  cmConjugate z∈orientedMinusIdeal := by
  have hplus : cmPlusHom z=0 := by
    fin_cases i
    · exact level0_oriented_plus hz
    · exact level1_oriented_plus hz
    · exact level2_oriented_plus hz
  change cmMinusHom (cmConjugate z)=0
  rwa [cmConj_sends_minus_to_plus]

#print axioms T0_plus_orientation
#print axioms T2_plus_orientation
#print axioms level0_oriented_plus
#print axioms level1_oriented_plus
#print axioms level2_oriented_plus
#print axioms all_three_conjugate_into_minus
end GPT6CMHeegnerScale
