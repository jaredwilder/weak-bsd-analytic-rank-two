import ResidualThree
/-! Exact finite geometry upper bound for genuine E[3]. Polynomial
roots and the two possible square-root signs are counted directly. -/
namespace CrossCloseOdd
open Polynomial WeierstrassCurve WeierstrassCurve.Affine CrossCloseKummerFp
variable {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
noncomputable def psiPoly (b : K) : K[X] := C 3*X^4-C (6*b)*X^2-C (b^2)

theorem psiPoly_eval (b u : K) : (psiPoly b).eval u=psi b u := by
  simp [psiPoly,psi]
theorem psiPoly_coeff4 (b : K) : (psiPoly b).coeff 4=3 := by
  simp only [psiPoly,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
  norm_num
theorem psiPoly_ne (b : K) : psiPoly b≠0 := by
  intro h
  have hh := psiPoly_coeff4 b
  rw [h,coeff_zero] at hh
  norm_num at hh
theorem psiPoly_degree (b : K) : (psiPoly b).natDegree=4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [psiPoly,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
    simp [show n≠4 by omega,show n≠2 by omega,show n≠0 by omega,
      show 4≠n by omega,show 2≠n by omega]
  · rw [psiPoly_coeff4]; norm_num
noncomputable def roots3 (b : K) : Finset K := (psiPoly b).roots.toFinset

theorem mem_roots3 (b u : K) : u∈roots3 b ↔ psi b u=0 := by
  classical
  rw [roots3,Multiset.mem_toFinset,mem_roots (psiPoly_ne b)]
  change (psiPoly b).eval u=0 ↔ _
  rw [psiPoly_eval]

theorem roots3_card_le (b : K) : (roots3 b).card≤4 := by
  have h := Multiset.toFinset_card_le (m:=(psiPoly b).roots)
  have h2 := card_roots' (p:=psiPoly b)
  rw [psiPoly_degree] at h2
  exact h.trans h2

noncomputable def sqroot (b u : K) : K :=
  (IsAlgClosed.exists_pow_nat_eq (f b u) (n:=2) (by decide)).choose
theorem sqroot_eq (b u : K) : (sqroot b u)^2=f b u :=
  (IsAlgClosed.exists_pow_nat_eq (f b u) (n:=2) (by decide)).choose_spec

noncomputable def torsionCode (b : K) (P : torsion (curve b).toAffine.Point 3) :
    Option (↥(roots3 b) × Bool) :=
  match P with
  | ⟨Point.zero,_⟩ => none
  | ⟨Point.some u v h,ht⟩ =>
      some (⟨u,(mem_roots3 b u).mpr (three_torsion_psi b u v h ht)⟩,
        if v=sqroot b u then true else false)

theorem torsionCode_injective (b : K) : Function.Injective (torsionCode b) := by
  rintro ⟨P,ht⟩ ⟨Q,ht'⟩ hh
  cases P <;> cases Q
  · rfl
  · change none=some _ at hh; contradiction
  · change some _=none at hh; contradiction
  · rename_i x y h u v h'
    change some _=some _ at hh
    have he := Option.some.inj hh
    have hx : x=u := congrArg (fun p : ↥(roots3 b) × Bool => p.1.val) he
    subst u
    have hsign := congrArg Prod.snd he
    have hy : y^2=f b x := (equation_f b x y).mp h.1
    have hv : v^2=f b x := (equation_f b x v).mp h'.1
    have hq := sqroot_eq b x
    have hyy : y=sqroot b x ∨ y= -sqroot b x := sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hq.symm)
    have hvv : v=sqroot b x ∨ v= -sqroot b x := sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans hq.symm)
    have heq : y=v := by
      by_cases hys : y=sqroot b x
      · simp [hys] at hsign
        exact hys.trans hsign.symm
      · have hvs : v≠sqroot b x := by
          intro hvs
          simp [hys,hvs] at hsign
        exact (hyy.resolve_left hys).trans (hvv.resolve_left hvs).symm
    subst v
    rfl

theorem torsion_card_le_nine (b : K) : Nat.card (torsion (curve b).toAffine.Point 3)≤9 := by
  classical
  have h := Nat.card_le_card_of_injective (torsionCode b) (torsionCode_injective b)
  haveI : Fintype (torsion (curve b).toAffine.Point 3) :=
    Fintype.ofInjective _ (torsionCode_injective b)
  have h2 : Nat.card (Option (↥(roots3 b) × Bool)) ≤ 9 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,
      Fintype.card_coe,Fintype.card_bool]
    have := roots3_card_le b
    omega
  exact h.trans h2

theorem torsion_nonzero (b : K) (hb : b≠0) :
    ∃ P : torsion (curve b).toAffine.Point 3, P≠0 := by
  have hd : (psiPoly b).degree≠0 := by
    intro he
    have hn : (psiPoly b).natDegree=0 := natDegree_eq_of_degree_eq_some he
    rw [psiPoly_degree] at hn
    contradiction
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (psiPoly b) hd
  change (psiPoly b).eval u=0 at hu
  rw [psiPoly_eval] at hu
  let v := sqroot b u
  haveI : (curve b).IsElliptic := curve_elliptic b hb
  have h : (curve b).toAffine.Nonsingular u v :=
    equation_iff_nonsingular.mp ((equation_f b u v).mpr (sqroot_eq b u))
  refine ⟨⟨Point.some u v h,three_torsion_converse b u v h hb hu⟩,?_⟩
  intro hz
  exact Point.some_ne_zero h (congrArg Subtype.val hz)

#print axioms roots3_card_le
#print axioms torsionCode_injective
#print axioms torsion_card_le_nine
#print axioms torsion_nonzero
end CrossCloseOdd
