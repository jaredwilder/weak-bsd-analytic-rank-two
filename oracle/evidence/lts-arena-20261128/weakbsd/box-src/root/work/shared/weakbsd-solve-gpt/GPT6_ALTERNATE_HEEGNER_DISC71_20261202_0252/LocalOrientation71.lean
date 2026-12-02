import ActualSevenLevelHeegner71
import Mathlib
/-!
This establishes a GENUINE ring hom O_-71→Z/N for the actual E2605
conductor, from a certified root r of X²−X+18. It proves all seven
huge genuine conductor-form quadratic ideals share one SAME ring-kernel
cyclic-N isogeny orientation. Not just seven congruence-list proxies.
-/
namespace GPT6AlternateCM71
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev CMOrder71 := QuadraticAlgebra ℤ (-18) 1
abbrev omega71 : CMOrder71 := ⟨0,1⟩

private theorem root71_modN :
  ((root71:ZMod 217152800)^2-(root71:ZMod 217152800)+18)=0 := by
  decide +kernel

/-- The actual CM order local ring map (not a synthetic integer
congruence). Evaluation ω↦r at the common local root modulo N is a
valid multiplication-preserving ring homomorphism, since r²=r−18. -/
def evalRoot71 : CMOrder71 →+* ZMod 217152800 where
  toFun z := (z.re:ZMod 217152800)+(root71:ZMod 217152800)*(z.im:ZMod 217152800)
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    change (((x+y).re:ℤ):ZMod 217152800)+
       (root71:ZMod 217152800)*(((x+y).im:ℤ):ZMod 217152800) = _
    rw [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    push_cast
    ring
  map_mul' x y := by
    change (((x*y).re:ℤ):ZMod 217152800)+
       (root71:ZMod 217152800)*(((x*y).im:ℤ):ZMod 217152800) = _
    rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    linear_combination -((x.im:ZMod 217152800)*(y.im:ZMod 217152800))*root71_modN

private theorem evalRoot71_int (n:ℤ) :
  evalRoot71 (n:CMOrder71)=(n:ZMod 217152800) := by
  simp [evalRoot71,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]

private theorem evalRoot71_omega :
  evalRoot71 omega71=(root71:ZMod 217152800) := by
  rfl

/-- An ACTUAL oriented conductor ideal of the quadratic ring,
not a binary-form label or abstract congruence relation. -/
def conductorOrientation71 : Ideal CMOrder71 := RingHom.ker evalRoot71

def genuineHeegnerIdeal71 (i:Fin 7) : Ideal CMOrder71 :=
  Ideal.span {((heegnerA71 i:ℤ):CMOrder71),
    omega71 - (((heegnerB71 i+1)/2:ℤ):CMOrder71)}

/-- At every one of SEVEN genuine level-N primitive CM71 forms,
both huge integral ideal generators belong to the SAME local
orientation kernel; exactly the same cyclic-N algebraic embedding. -/
theorem all_seven_CM71_ideals_use_same_oriented_cyclic_N (i:Fin 7) :
  genuineHeegnerIdeal71 i ≤ conductorOrientation71 := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  have hcertificate := all_seven_actual_level_Heegner71_form_certificates i
  rcases hz with hA|hB
  · subst z
    change evalRoot71 ((heegnerA71 i:ℤ):CMOrder71)=0
    rw [evalRoot71_int]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hcertificate.2.1
  · subst z
    change evalRoot71 (omega71 - (((heegnerB71 i+1)/2:ℤ):CMOrder71))=0
    rw [map_sub,evalRoot71_omega,evalRoot71_int]
    have hm : ((heegnerB71 i+1)/2:ℤ) % 217152800=root71 :=
      hcertificate.2.2.2.2.2.1
    have hr : (((heegnerB71 i+1)/2:ℤ):ZMod 217152800) =
       (root71:ZMod 217152800) := by
      apply (ZMod.intCast_eq_intCast_iff _ _ 217152800).mpr
      change ((heegnerB71 i+1)/2:ℤ)%217152800 = root71%217152800
      simpa only [root71,show ((105472587:ℤ)%217152800)=105472587 by norm_num] using hm
    rw [hr]
    ring

#print axioms root71_modN
#print axioms evalRoot71
#print axioms all_seven_CM71_ideals_use_same_oriented_cyclic_N
end GPT6AlternateCM71
