import ResidualCard
/-! All nine genuine 3-torsion points, using the explicit separability
certificate and the bijective coordinate/sign code. -/
namespace CrossCloseOdd
open Polynomial WeierstrassCurve WeierstrassCurve.Affine CrossCloseKummerFp
variable {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

theorem psiPoly_derivative (b : K) :
    (psiPoly b).derivative = C 12*(X^3-C b*X) := by
  simp only [psiPoly,derivative_sub,derivative_mul,derivative_C,derivative_X_pow,
    zero_mul,zero_add,sub_zero]
  norm_num
  simp only [map_mul,map_pow,map_ofNat]
  ring

theorem psiPoly_separable (b : K) (hb : b≠0) : (psiPoly b).Separable := by
  rw [separable_def']
  have hb4 : (4*b^3:K)≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hb)
  refine ⟨C ((4*b^3)⁻¹)*(C (-4*b)+C 3*X^2),
    C ((48*b^3)⁻¹)*(C (21*b)*X-C 9*X^3),?_⟩
  rw [psiPoly_derivative]
  have h : ((C (21*b)*X-C 9*X^3)*(X^3-C b*X) +
      (C (-4*b)+C 3*X^2)*psiPoly b) = C (4*b^3) := by
    unfold psiPoly
    simp only [map_mul,map_neg,map_pow,map_ofNat]
    ring
  have he : C ((48*b^3)⁻¹)*C 12 = C ((4*b^3)⁻¹) := by
    rw [← map_mul]
    congr 1
    field_simp [hb]
    <;> ring
  calc
    _ = C ((4*b^3)⁻¹)*((C (21*b)*X-C 9*X^3)*(X^3-C b*X) +
        (C (-4*b)+C 3*X^2)*psiPoly b) := by rw [← he]; ring
    _ = 1 := by rw [h,←map_mul,inv_mul_cancel₀ hb4,map_one]

theorem roots3_card (b : K) (hb : b≠0) : (roots3 b).card=4 := by
  unfold roots3
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (psiPoly_separable b hb)),
    IsAlgClosed.card_roots_eq_natDegree,psiPoly_degree]

theorem root_f_nonzero (b u : K) (hb : b≠0) (hp : psi b u=0) :
    f b u≠0 := by
  intro hf
  have h := psi_f_bezout b u
  rw [hp,hf,mul_zero,mul_zero,zero_add] at h
  exact (mul_ne_zero (by norm_num : (4:K)≠0) (pow_ne_zero _ hb)) h.symm

theorem torsionCode_surjective (b : K) (hb : b≠0) :
    Function.Surjective (torsionCode b) := by
  intro x
  cases x with
  | none => exact ⟨0,rfl⟩
  | some x =>
    obtain ⟨u,i⟩ := x
    have hu := (mem_roots3 b u.val).mp u.property
    have hf := root_f_nonzero b u.val hb hu
    haveI : (curve b).IsElliptic := curve_elliptic b hb
    let v := if i then sqroot b u.val else -sqroot b u.val
    have hv : v^2=f b u.val := by
      cases i <;> simp [v,sqroot_eq]
    have hne : sqroot b u.val≠0 := by
      intro hz
      have hh := sqroot_eq b u.val
      rw [hz,zero_pow (by decide : (2:ℕ)≠0)] at hh
      exact hf hh.symm
    have hneg : -sqroot b u.val≠sqroot b u.val := by
      intro hh
      exact hne (CharZero.eq_neg_self_iff.mp hh.symm)
    have h : (curve b).toAffine.Nonsingular u.val v :=
      equation_iff_nonsingular.mp ((equation_f b u.val v).mpr hv)
    let P : torsion (curve b).toAffine.Point 3 :=
      ⟨Point.some u.val v h,three_torsion_converse b u.val v h hb hu⟩
    refine ⟨P,?_⟩
    change some (⟨u.val,_⟩,if v=sqroot b u.val then true else false)=some (u,i)
    apply congrArg some
    apply Prod.ext
    · exact Subtype.ext rfl
    · cases i <;> simp [v,hneg]

theorem torsion_card_nine (b : K) (hb : b≠0) :
    Nat.card (torsion (curve b).toAffine.Point 3)=9 := by
  classical
  rw [Nat.card_congr (Equiv.ofBijective (torsionCode b)
    ⟨torsionCode_injective b,torsionCode_surjective b hb⟩),
    Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_bool,roots3_card b hb]

#print axioms psiPoly_separable
#print axioms roots3_card
#print axioms torsionCode_surjective
#print axioms torsion_card_nine
end CrossCloseOdd
