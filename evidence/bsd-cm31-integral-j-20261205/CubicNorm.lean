import AlgebraicModel
namespace BSDCM
noncomputable section
set_option maxHeartbeats 10000000
def norm3 {R:Type*} [CommRing R] (A B C d e f:R) : R :=
  let b0 := -d*C
  let b1 := f-d*B
  let b2 := e-d*A
  let c0 := -b2*C
  let c1 := b0-b2*B
  let c2 := b1-b2*A
  f*(b1*c2-b2*c1)-b0*(e*c2-d*c1)+c0*(e*b2-d*b1)
theorem norm3_zero {R:Type*} [CommRing R] (A B C d e f z:R)
    (h:z^3+A*z^2+B*z+C=0) (g:d*z^2+e*z+f=0) :
    norm3 A B C d e f=0 := by
  let b0 := -d*C
  let b1 := f-d*B
  let b2 := e-d*A
  let c0 := -b2*C
  let c1 := b0-b2*B
  let c2 := b1-b2*A
  have hb : b2*z^2+b1*z+b0=0 := by
    dsimp [b2,b1,b0]
    linear_combination z*g-d*h
  have hc : c2*z^2+c1*z+c0=0 := by
    dsimp [c2,c1,c0]
    linear_combination z*hb-b2*h
  change f*(b1*c2-b2*c1)-b0*(e*c2-d*c1)+c0*(e*b2-d*b1)=0
  linear_combination (b1*c2-b2*c1)*g-(e*c2-d*c1)*hb+(e*b2-d*b1)*hc
def A (x:ℂ) := -x^2+1488*x-162000
def B (x:ℂ) := 1488*x^2+40773375*x+8748000000
def C0 (x:ℂ) := x^3-162000*x^2+8748000000*x-157464000000000
theorem phi_eq (x y:ℂ) : Phi x y=y^3+A x*y^2+B x*y+C0 x := by unfold Phi A B C0; ring
theorem triangle_norm (x y z:ℂ) (hx:Phi x z=0) (hy:Phi y z=0) :
    norm3 (A x) (B x) (C0 x) (A y-A x) (B y-B x) (C0 y-C0 x)=0 := by
  rw [phi_eq] at hx hy
  exact norm3_zero _ _ _ _ _ _ z hx (by linear_combination hy-hx)
#print axioms norm3_zero
#print axioms triangle_norm
end
end BSDCM
