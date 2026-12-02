import E34ActualBad17
import Mathlib
/-! Native 2-adic minimal-model obstruction for original even
congruent-number curve E34: no integral r,s,t allow a u=2
Weierstrass variable change because the transformed a2,a3,a4
must be integral. This is the actual p2 coefficient wall.
The bridge from Z2-integrality to these integer residue constraints
is a separate number-field local-model theorem, not assumed here. -/
namespace E34ComplexPeriod
set_option maxHeartbeats 1500000
noncomputable section

private def q4 : ZMod 16 →+* ZMod 4 := ZMod.castHom (by norm_num : 4∣16) (ZMod 4)

private theorem no_mod16_for_E34_variable_scale2 :
  ∀ r s t:ZMod 16,
    ¬ (q4 (3*r - s^2)=0 ∧ q4 t=0 ∧
        ((-1156:ZMod 16)+3*r^2-2*s*t=0)) := by
  decide +kernel

theorem E34_no_integral_weierstrass_halving
 (r s t:ℤ)
 (ha2:(4:ℤ) ∣ 3*r-s^2)
 (ha3:(4:ℤ) ∣ t)
 (ha4:(16:ℤ) ∣ -1156+3*r^2-2*s*t) : False := by
  have h2: q4 (3*(r:ZMod 16)-(s:ZMod 16)^2)=0 := by
    have he: (((3*r-s^2):ℤ):ZMod 4)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ha2
    have h3c : q4 (3:ZMod 16)=(3:ZMod 4) := by decide +kernel
    have heq : q4 (3*(r:ZMod 16)-(s:ZMod 16)^2) =
       3*(r:ZMod 4)-(s:ZMod 4)^2 := by
       simp only [map_sub,map_mul,map_pow,map_intCast]
       rw [h3c]
    exact heq.trans (by simpa only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using he)
  have h3: q4 (t:ZMod 16)=0 := by
    have he: ((t:ℤ):ZMod 4)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ha3
    simpa [q4] using he
  have h4:((-1156:ZMod 16)+3*(r:ZMod 16)^2-2*(s:ZMod 16)*(t:ZMod 16)=0) := by
    have he: (((-1156+3*r^2-2*s*t):ℤ):ZMod 16)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr ha4
    simpa using he
  exact no_mod16_for_E34_variable_scale2 _ _ _ ⟨h2,h3,h4⟩

#print axioms E34_no_integral_weierstrass_halving
end
end E34ComplexPeriod
