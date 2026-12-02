import ScaleGroup
/-! True bijective homomorphism on actual Mathlib native elliptic
point groups for arbitrary short curves under fourth-power twists.
This proves both directions, not only coordinates or an assumed
Weierstrass-variable-change action on points. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
variable {K:Type*} [Field K] [CharZero K] [DecidableEq K]

theorem scaleHom_surj (b u:K) (hb:b≠0) (hu:u≠0) :
  Function.Surjective (scaleHom b u hb hu) := by
  intro P
  cases P with
  | zero =>
    refine ⟨0,?_⟩
    rfl
  | some x y h =>
    have hb' : b*u^4≠0 := mul_ne_zero hb (pow_ne_zero 4 hu)
    have hpar : (b*u^4)*(u⁻¹)^4=b := by
      field_simp [hu]
    have hh := scale_nonsingular (b*u^4) u⁻¹ hb' (inv_ne_zero hu) h
    have hQ : (W b).Nonsingular ((u⁻¹)^2*x) ((u⁻¹)^3*y) := by
      simpa only [hpar] using hh
    refine ⟨Point.some ((u⁻¹)^2*x) ((u⁻¹)^3*y) hQ,?_⟩
    change Point.some (u^2*((u⁻¹)^2*x)) (u^3*((u⁻¹)^3*y)) _ =
      Point.some x y h
    apply (Point.some.injEq ..).mpr
    constructor <;> field_simp [hu]

noncomputable def scaleEquiv (b u:K) (hb:b≠0) (hu:u≠0) :
    (W b).Point ≃+ (W (b*u^4)).Point :=
  AddEquiv.ofBijective (scaleHom b u hb hu)
    ⟨scalePt_injective b u hb hu,scaleHom_surj b u hb hu⟩

#print axioms scaleHom_surj
#print axioms scaleEquiv
end
end GPT6TrueTwistScale
