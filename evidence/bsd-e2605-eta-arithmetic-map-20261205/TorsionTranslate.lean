import GlobalMatch
/-! Remove the unknown additive normalization up to a 2-torsion point. -/
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries Filter Set FearlessGeometry
open scoped Topology Manifold ModularForm
noncomputable section
set_option maxHeartbeats 1500000
theorem Xr_T2 (w:ℂ) : Xr (w+2)=Xr w := by
  have H1 := eta_add_nat w 2
  have H2 := eta_add_nat (2*w) 4
  push_cast at H1 H2
  unfold Xr
  rw [show 2*(w+2)=2*w+4 by ring,H1,H2,mul_div_mul_comm, mul_pow]
  have h : (cexp (2*Real.pi*I*2/24)/cexp (2*Real.pi*I*4/24))^12=1 := by
    rw [←Complex.exp_sub,←Complex.exp_nat_mul]
    push_cast
    rw [show (12:ℂ)*(2*Real.pi*I*2/24-2*Real.pi*I*4/24)= -(2*Real.pi*I) by ring,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  rw [h,one_mul]
theorem G_T2 (w:ℂ) (hw:0<w.im) : BSDTwist.G (w+2)= -BSDTwist.G w := by
  have hw1 : 0<(w+1).im := by simpa using hw
  rw [show w+2=w+1+1 by ring,BSDTwist.G_T _ hw1,BSDTwist.G_T _ hw,←mul_assoc,I_mul_I,neg_one_mul]
theorem g2_T2 (w:ℂ) : g2 (w+2)= -g2 w := by
  rw [show w+2=w+1+1 by ring,g2_T,g2_T,←mul_assoc,I_mul_I,neg_one_mul]
theorem Yc_T2 (w:UpperHalfPlane) : Yc ((w:ℂ)+2)= -Yc w := by
  let z:UpperHalfPlane:=⟨(w:ℂ)+2,by simpa using w.im_pos⟩
  have H1:= (Xr_ode z).comp (w:ℂ) ((hasDerivAt_id (w:ℂ)).add_const 2)
  have he : (Xr ∘ fun t:ℂ=>t+2)=Xr := funext Xr_T2
  change HasDerivAt (Xr ∘ fun t:ℂ=>t+2) _ (w:ℂ) at H1
  rw [he] at H1
  have H:=H1.unique (Xr_ode w)
  change K*g2 ((w:ℂ)+2)*Yc ((w:ℂ)+2)* 1=K*g2 w*Yc w at H
  rw [g2_T2] at H
  apply mul_left_cancel₀ (mul_ne_zero K_ne (g2_nonzero w))
  linear_combination -H
theorem torsion_translate_match : ∃ b:ℂ, b+b∈square.lattice ∧
    ∀ w:UpperHalfPlane, W b w∉square.lattice ∧
      X 1 (by decide) (W b w)=Xr w ∧ Y 1 (by decide) (W b w)=Yc w := by
  obtain ⟨b,hb⟩:=global_match
  let w:UpperHalfPlane:=⟨I,by simp⟩
  let z:UpperHalfPlane:=⟨(w:ℂ)+2,by simpa using w.im_pos⟩
  have hz:=hb z
  have hw:=hb w
  have hp : point 1 (by decide) (W b z) = -point 1 (by decide) (W b w) := by
    unfold point
    rw [dif_neg hz.1,dif_neg hw.1,WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    rw [hz.2.1,hz.2.2,hw.2.1,hw.2.2]
    constructor
    · exact Xr_T2 w
    · rw [EC_eq]
      simpa [WeierstrassCurve.Affine.negY] using Yc_T2 w
  have hs : W b z+W b w=b+b := by
    unfold W
    change a*BSDTwist.G ((w:ℂ)+2)+b+(a*BSDTwist.G w+b)=_
    rw [G_T2 _ w.im_pos]
    ring
  refine ⟨b,?_,hb⟩
  apply (point_zero_iff 1 (by decide) _).mp
  rw [←hs,GPT62Night.peer_point_add,hp,neg_add_cancel]
#print axioms torsion_translate_match
end
end BSDArith
