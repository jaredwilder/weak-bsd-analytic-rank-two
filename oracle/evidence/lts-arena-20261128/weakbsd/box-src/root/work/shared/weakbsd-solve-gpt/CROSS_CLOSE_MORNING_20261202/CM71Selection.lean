import ProjectedSelection
import CM71AlternateRelease
/-! Genuine prescribed projected evaluations over Q(sqrt(-71)), the
alternate Heegner field chosen by the other sessions. The field-specific
residual hypotheses are discharged. No arithmetic Frobenius theorem here. -/
namespace CrossCloseMorning
open CrossCloseOdd CrossCloseSah CrossCloseKummerFp CrossCloseElliptic
open CrossCloseKrull CrossCloseFiniteLevel GPT62NullHeegner groupCohomology
open WeierstrassCurve WeierstrassCurve.Affine
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev K71 := QuadraticAlgebra ℚ (-71) 0
local instance : Fact (∀ r : ℚ, r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
theorem K71_three_nonsquare : ¬ IsSquare (3:K71) := by
  rintro ⟨z,hz⟩
  have hre := congrArg QuadraticAlgebra.re hz
  have him := congrArg QuadraticAlgebra.im hz
  change (3:ℚ)=z.re*z.re+(-71)*z.im*z.im at hre
  change (0:ℚ)=z.re*z.im+z.im*z.re+0*z.im*z.im at him
  have hz0 : z.re*z.im=0 := by linarith
  rcases mul_eq_zero.mp hz0 with h|h
  · rw [h] at hre
    nlinarith [sq_nonneg z.im]
  · rw [h] at hre
    apply CrossCloseHeegner31.rational_three_nonsquare
    exact ⟨z.re,by linarith⟩
noncomputable section
abbrev L71 := AlgebraicClosure K71
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
abbrev G71 := L71 ≃ₐ[K71] L71
abbrev B71 : K71 := 6786025
abbrev T71 := T3 (L:=L71) B71
abbrev R71 := Rep.ofDistribMulAction F G71 T71
abbrev C71 := cocycles₁ R71

theorem K71_residual_card : Nat.card T71=9 :=
  base_torsion_card B71 (by norm_num)
theorem K71_residual_scalar : ∃ g : G71, ∀ t : T71, g • t= -t :=
  actual_scalar_minus_one B71 (by norm_num) K71_three_nonsquare
theorem K71_no_line (P:T71) (hn:P≠0) :
    ¬ ∀ g:G71,g • P=P ∨ g • P= -P := by
  intro h
  apply no_stable_three_line (L:=L71) B71 (by norm_num) K71_three_nonsquare
    P.val P.property (fun he => hn (Subtype.ext he))
  intro g
  rcases h g with h|h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)
theorem K71_full_image (c:C71) (hc:H1π _ c≠0) :
    ∀ P:T71,∃ n∈actionKernel G71 T71,(c:G71→T71) n=P := by
  obtain ⟨z,hz⟩ := K71_residual_scalar
  exact full_image K71_residual_card K71_no_line z hz c hc

theorem K71_pair_independent (c d:C71) (hc : H1π _ c ≠ 0)
    (hd : H1π _ d ∉ Submodule.span F ({H1π _ c} : Set (H1 R71))) :
    ∀ a b : F, a ≠ 0 ∨ b ≠ 0 → H1π _ (a • c+b • d)≠0 := by
  intro a b hab hz
  change (H1π R71).hom (a • c+b • d)=0 at hz
  rw [map_add,map_smul,map_smul] at hz
  by_cases hb : b=0
  · subst b
    rw [zero_smul,add_zero] at hz
    exact (hab.resolve_right (not_ne_iff.mpr rfl)) ((smul_eq_zero.mp hz).resolve_right hc)
  · apply hd
    apply Submodule.mem_span_singleton.mpr
    refine ⟨-(b⁻¹*a),?_⟩
    have hh : b • (H1π R71).hom d = -(a • (H1π R71).hom c) :=
      eq_neg_of_add_eq_zero_right hz
    have hh' := congrArg (fun x : H1 R71 => b⁻¹ • x) hh
    simpa [smul_smul,hb,smul_neg,neg_smul] using hh'.symm

/-- Finite normal coset witnessing the missing first selection pattern:
seed has nonzero scalar localization and independent test is zero.
Actual Frobenius realization is still a separate arithmetic premise. -/
theorem K71_seed_test_finite_coset
    (c d : C71) (hc : H1π _ c≠0)
    (hd : H1π _ d ∉ Submodule.span F ({H1π _ c} : Set (H1 R71)))
    (hcc : LocallyConstantMap G71 T71 (c:G71→T71))
    (hdd : LocallyConstantMap G71 T71 (d:G71→T71))
    (l : T71 →ₗ[F] F) (hl : l≠0) (g:G71) :
    ∃ E:IntermediateField K71 L71, FiniteDimensional K71 E ∧ Normal K71 E ∧
      ∃ n∈actionKernel G71 T71, ∀ q∈E.fixingSubgroup,
        n*q∈actionKernel G71 T71 ∧
        l ((c:G71→T71) (g*(n*q)))=1 ∧ l ((d:G71→T71) (g*(n*q)))=0 := by
  let cf:G71→T71 := c
  let df:G71→T71 := d
  have hf:IsCocycle₁ cf := isCocycle₁_of_mem_cocycles₁ (k:=F) _ c.property
  have hd':IsCocycle₁ df := isCocycle₁_of_mem_cocycles₁ (k:=F) _ d.property
  obtain ⟨E,hfin,hnorm,hzero⟩ :=
    finite_normal_level_with_residual B71 (by norm_num) cf df hf hd' hcc hdd
  obtain ⟨n,hn,hc',hd''⟩ := projected_pair_coset_surj c d
    (K71_pair_independent c d hc hd) K71_full_image l hl g 1 0
  refine ⟨E,hfin,hnorm,n,hn,fun q hq => ⟨Subgroup.mul_mem _ hn (hzero q hq).1,?_⟩⟩
  change l (cf (g*(n*q)))=1 ∧ l (df (g*(n*q)))=0
  rw [←mul_assoc,right_coset_constant B71 cf hf E (fun q hq => (hzero q hq).2.1) (g*n) q hq,
    right_coset_constant B71 df hd' E (fun q hq => (hzero q hq).2.2) (g*n) q hq]
  exact ⟨hc',hd''⟩

#print axioms K71_three_nonsquare
#print axioms K71_residual_card
#print axioms K71_residual_scalar
#print axioms K71_no_line
#print axioms K71_full_image
#print axioms K71_pair_independent
#print axioms K71_seed_test_finite_coset
end
end CrossCloseMorning
