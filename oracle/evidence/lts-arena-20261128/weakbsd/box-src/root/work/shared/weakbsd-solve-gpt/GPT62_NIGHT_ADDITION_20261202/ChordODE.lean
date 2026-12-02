import AnalyticODE
/-! Exact differential compatibility of the chord map with the elliptic
vector field (2y,3x²+A). Works for arbitrary complex short Weierstrass curves. -/
namespace GPT62Night
open Complex Filter Set
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def slope (x y u v : ℂ) := (y-v)/(x-u)
noncomputable def chordX (x y u v : ℂ) := slope x y u v ^ 2-x-u
noncomputable def chordY (x y u v : ℂ) := -y+slope x y u v*(x-chordX x y u v)

theorem slope_relation {A B x y u v : ℂ} (hx : x≠u)
    (hxy : y^2=x^3+A*x+B) (huv : v^2=u^3+A*u+B) :
    (x-u)*(x-chordX x y u v)=3*x^2+A-2*y*slope x y u v := by
  let m := slope x y u v
  have hm : m*(x-u)=y-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  have he : m*(y+v)=x^2+x*u+u^2+A := by
    apply (mul_right_cancel₀ (sub_ne_zero.mpr hx))
    calc
      _ = (m*(x-u))*(y+v) := by ring
      _ = _ := by rw [hm]; linear_combination hxy-huv
  have hh : m^2*(x-u)=m*(y-v) := by rw [pow_two,mul_assoc,hm]
  change (x-u)*(x-(m^2-x-u))=3*x^2+A-2*y*m
  linear_combination he-hh

theorem chord_ode {A B u v z : ℂ} {x y : ℂ→ℂ}
    (hx : x z≠u)
    (hxy : y z^2=x z^3+A*x z+B) (huv : v^2=u^3+A*u+B)
    (hdx : HasDerivAt x (2*y z) z) (hdy : HasDerivAt y (3*x z^2+A) z) :
    HasDerivAt (fun t => chordX (x t) (y t) u v) (2*chordY (x z) (y z) u v) z ∧
    HasDerivAt (fun t => chordY (x t) (y t) u v) (3*chordX (x z) (y z) u v^2+A) z := by
  let m : ℂ→ℂ := fun t => slope (x t) (y t) u v
  let X : ℂ→ℂ := fun t => chordX (x t) (y t) u v
  let Y : ℂ→ℂ := fun t => chordY (x t) (y t) u v
  have hrel := slope_relation hx hxy huv
  change (x z-u)*(x z-X z)=3*x z^2+A-2*y z*m z at hrel
  have hM : HasDerivAt m (x z-X z) z := by
    have hh := (hdy.sub_const v).div (hdx.sub_const u) (sub_ne_zero.mpr hx)
    convert hh using 1 <;> try rfl
    change x z-X z = ((3*x z^2+A)*(x z-u)-(y z-v)*(2*y z))/(x z-u)^2
    have hm : m z*(x z-u)=y z-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
    field_simp [sub_ne_zero.mpr hx]
    linear_combination (x z-u)*hrel-2*y z*hm
  have hX : HasDerivAt X (2*Y z) z := by
    have hh := ((hM.pow 2).sub hdx).sub_const u
    convert hh using 1 <;> try rfl
    change 2*(-y z+m z*(x z-X z)) = _
    ring
  have hY : HasDerivAt Y (3*(X z)^2+A) z := by
    have hh := hdy.neg.add (hM.mul (hdx.sub hX))
    convert hh using 1 <;> try rfl
    simp only [Pi.sub_apply]
    change 3*(X z)^2+A = -(3*x z^2+A)+((x z-X z)*(x z-X z)+m z*(2*y z-2*Y z))
    have hXeq : X z=(m z)^2-x z-u := rfl
    have hYeq : Y z= -y z+m z*(x z-X z) := rfl
    rw [hYeq]
    linear_combination -2*hrel-2*(x z-X z)*hXeq
  exact ⟨hX,hY⟩

#print axioms slope_relation
#print axioms chord_ode
end GPT62Night
