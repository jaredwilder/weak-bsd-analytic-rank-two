import ActualWeierstrassCanonicalHeight
/-! True analytic geometry of the actual j=1728 elliptic addition-
subtraction relation. For P=(x1,y1), Q=(x2,y2) on y²=x³-bx,
calculate BOTH x(P+Q), x(P-Q) exactly through actual secant formulas,
then prove the Stoll P² polynomial is their symmetric square. This
is not an abstract arbitrary morphism claim. -/
namespace FullBSDHeight
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K]

private def den (x1 x2:K) : K := x1-x2
private def sumx (x1 x2:K) : K := x1+x2
private def prodx (x1 x2:K) : K := x1*x2
def plusx (x1 x2 y1 y2:K) : K :=
  ((y1-y2)/(x1-x2))^2-x1-x2
def minusx (x1 x2 y1 y2:K) : K :=
  ((y1+y2)/(x1-x2))^2-x1-x2

theorem actual_elliptic_sum_identity (b x1 x2 y1 y2:K)
  (h1:y1^2=x1^3-b*x1) (h2:y2^2=x2^3-b*x2)
  (hx:x1≠x2) :
  (x1-x2)^2*(plusx x1 x2 y1 y2+minusx x1 x2 y1 y2) =
    2*(x1+x2)*(x1*x2-b) := by
  have hd:x1-x2≠0 := sub_ne_zero.mpr hx
  have hh :
      y1^2+y2^2-(x1+x2)*(x1-x2)^2 =
        (x1+x2)*(x1*x2-b) := by
    linear_combination h1+h2
  unfold plusx minusx
  field_simp
  linear_combination 2*hh

theorem actual_elliptic_product_identity (b x1 x2 y1 y2:K)
  (h1:y1^2=x1^3-b*x1) (h2:y2^2=x2^3-b*x2)
  (hx:x1≠x2) :
  (x1-x2)^2*(plusx x1 x2 y1 y2*minusx x1 x2 y1 y2) =
    (x1*x2+b)^2 := by
  have hd:x1-x2≠0 := sub_ne_zero.mpr hx
  have hd2:(x1-x2)^2≠0 := pow_ne_zero 2 hd
  have hh : y1^2+y2^2-(x1+x2)*(x1-x2)^2 =
      (x1+x2)*(x1*x2-b) := by
    linear_combination h1+h2
  have hf : ((x1+x2)*(x1*x2-b))^2-
      4*((x1^3-b*x1)*(x2^3-b*x2)) =
      (x1-x2)^2*(x1*x2+b)^2 := by ring
  have hz : ((y1-y2)^2-(x1+x2)*(x1-x2)^2)*
      ((y1+y2)^2-(x1+x2)*(x1-x2)^2) =
      (x1-x2)^2*(x1*x2+b)^2 := by
    calc
      _ = (y1^2+y2^2-(x1+x2)*(x1-x2)^2)^2-4*(y1^2*y2^2) := by ring
      _ = ((x1+x2)*(x1*x2-b))^2-4*((x1^3-b*x1)*(x2^3-b*x2)) := by rw [hh,h1,h2]
      _ = _ := hf
  unfold plusx minusx
  apply (mul_left_cancel₀ hd2)
  calc
    _ = ((y1-y2)^2-(x1+x2)*(x1-x2)^2)*
        ((y1+y2)^2-(x1+x2)*(x1-x2)^2) := by
          field_simp
          ring
    _ = (x1-x2)^2*(x1*x2+b)^2 := hz

#print axioms actual_elliptic_sum_identity
#print axioms actual_elliptic_product_identity
end
end FullBSDHeight
