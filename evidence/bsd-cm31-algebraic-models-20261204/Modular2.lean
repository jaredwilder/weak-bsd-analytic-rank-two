import Discriminant
/-! The exact degree-two modular polynomial on true Weierstrass invariants. -/
namespace BSDCM
open Complex PeriodPair
noncomputable section
set_option maxHeartbeats 10000000
def j (L:PeriodPair) : ℂ := 1728*L.g₂^3/(L.g₂^3-27*L.g₃^2)
def Phi {R:Type*} [CommRing R] (x y:R) : R :=
  x^3+y^3-x^2*y^2+1488*x*y*(x+y)-162000*(x^2+y^2)+40773375*x*y+
    8748000000*(x+y)-157464000000000
theorem Phi_symm {R:Type*} [CommRing R] (x y:R) : Phi x y=Phi y x := by unfold Phi; ring
theorem Phi_zero {R:Type*} [CommRing R] (y:R) : Phi 0 y=(y-54000)^3 := by unfold Phi; ring
def homPhi (a b c d:ℂ) : ℂ :=
  a^3*d^3+c^3*b^3-a^2*c^2*b*d+
  1488*(a^2*c*b*d^2+a*c^2*b^2*d)-162000*(a^2*b*d^3+c^2*b^3*d)+
  40773375*a*c*b^2*d^2+8748000000*(a*b^2*d^3+c*b^3*d^2)-157464000000000*b^3*d^3
theorem clearPhi (a b c d:ℂ) (hb:b≠0) (hd:d≠0) :
    Phi (a/b) (c/d)*(b^3*d^3)=homPhi a b c d := by
  unfold Phi homPhi
  field_simp
  <;> ring
theorem Phi_two (L:PeriodPair) : Phi (j L) (j (double L))=0 := by
  let M := double L
  let e := M.weierstrassP L.ω₁
  obtain ⟨h3,h2',h3'⟩:=transform L
  change M.g₃=4*e^3-M.g₂*e at h3
  change L.g₂=60*e^2-4*M.g₂ at h2'
  change L.g₃=88*e^3-8*M.g₂*e at h3'
  change Phi (j L) (j M)=0
  let a:=1728*L.g₂^3
  let b:=L.g₂^3-27*L.g₃^2
  let c:=1728*M.g₂^3
  let d:=M.g₂^3-27*M.g₃^2
  have H := clearPhi a b c d (disc_ne L) (disc_ne M)
  have he : homPhi a b c d=0 := by
    dsimp [a,b,c,d,homPhi]
    rw [h2',h3',h3]
    ring
  rw [he] at H
  exact (mul_eq_zero.mp H).resolve_right (mul_ne_zero (pow_ne_zero _ (disc_ne L)) (pow_ne_zero _ (disc_ne M)))
theorem j_cycle : j L3=j base := by
  unfold j
  rw [g2_scale,g3_scale]
  field_simp [t_ne,disc_ne base,disc_ne L3]
  <;> ring
theorem CM31_triangle : Phi (j base) (j L1)=0 ∧ Phi (j L1) (j L2)=0 ∧ Phi (j L2) (j base)=0 := by
  refine ⟨Phi_two base,Phi_two L1,?_⟩
  rw [←j_cycle]
  exact Phi_two L2
#print axioms Phi_two
#print axioms j_cycle
#print axioms CM31_triangle
end
end BSDCM
