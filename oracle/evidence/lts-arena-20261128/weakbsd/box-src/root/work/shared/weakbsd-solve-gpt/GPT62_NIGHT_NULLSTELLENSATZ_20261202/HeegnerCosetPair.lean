import HeegnerFullResidual
/-! Simultaneous nonzero projected evaluations in any prescribed residual coset.
The third candidate is the affine reflection n₁ n₂⁻¹ n₁. Over F₃ it
avoids both zero hyperplanes, even when the cocycles are dependent. -/
namespace GPT62NullHeegner
open CrossCloseSah CrossCloseOdd CrossCloseHeegner31 CrossCloseKummerFp CrossCloseElliptic groupCohomology
open CrossCloseKrull CrossCloseFiniteLevel
set_option maxHeartbeats 10000000
noncomputable section
section Generic
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
  [DistribMulAction G M] [SMulCommClass G (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem coset_reflection (f:G→M) (hf:IsCocycle₁ f)
    (g n m:G) (hn:n∈actionKernel G M) (hm:m∈actionKernel G M) :
    f (g*(n*m⁻¹*n))=f (g*n)+f (g*n)-f (g*m) := by
  have h := coc_mul f hf m m⁻¹ hm
  rw [mul_inv_cancel,map_one_of_isCocycle₁ hf] at h
  have hi : f m⁻¹ = - f m := eq_neg_of_add_eq_zero_right h.symm
  have hnm : n*m⁻¹∈actionKernel G M :=
    Subgroup.mul_mem _ hn (Subgroup.inv_mem _ hm)
  rw [hf g (n*m⁻¹*n),coc_mul f hf (n*m⁻¹) n hnm,coc_mul f hf n m⁻¹ hn,hi,
    hf g n,hf g m,smul_add,smul_add,smul_neg]
  abel
theorem coset_pair_projected_nonzero (f d:G→M) (hf:IsCocycle₁ f) (hd:IsCocycle₁ d)
    (hs:∀ P:M,∃ n∈actionKernel G M,f n=P)
    (ht:∀ P:M,∃ n∈actionKernel G M,d n=P)
    (l k:M→ₗ[ZMod 3] ZMod 3) (hl:l≠0) (hk:k≠0) (g:G) :
    ∃ n∈actionKernel G M,l (f (g*n))≠0 ∧ k (d (g*n))≠0 := by
  obtain ⟨P,hP⟩ : ∃ P:M,l P≠0 := by
    by_contra h
    push_neg at h
    exact hl (LinearMap.ext h)
  obtain ⟨Q,hQ⟩ : ∃ Q:M,k Q≠0 := by
    by_contra h
    push_neg at h
    exact hk (LinearMap.ext h)
  obtain ⟨n,hn,hen⟩ := coset_full_image f hf hs g P
  obtain ⟨m,hm,hem⟩ := coset_full_image d hd ht g Q
  by_cases hdn : k (d (g*n))=0
  · by_cases hfm : l (f (g*m))=0
    · refine ⟨n*m⁻¹*n,Subgroup.mul_mem _ (Subgroup.mul_mem _ hn (Subgroup.inv_mem _ hm)) hn,?_,?_⟩
      · rw [coset_reflection f hf g n m hn hm,map_sub,map_add,hen,hfm,sub_zero,←two_mul]
        exact mul_ne_zero (by decide) hP
      · rw [coset_reflection d hd g n m hn hm,map_sub,map_add,hdn,hem,zero_add,zero_sub]
        exact neg_ne_zero.mpr hQ
    · exact ⟨m,hm,hfm,by rwa [hem]⟩
  · exact ⟨n,hn,by rwa [hen],hdn⟩
end Generic
local instance : Fact (∀ r : ℚ, r^2≠(-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K31 L31 := AlgebraicClosure.instAlgebra K31
local instance : DecidableEq K31 := Classical.decEq _
local instance : DecidableEq L31 := Classical.decEq _
local instance : IsGalois K31 L31 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem heegner_projected_pair_in_coset
    (c d:cocycles₁ (Rep.ofDistribMulAction (ZMod 3) G31 T))
    (hc:H1π _ c≠0) (hd:H1π _ d≠0)
    (l k:T→ₗ[ZMod 3] ZMod 3) (hl:l≠0) (hk:k≠0) (g:G31) :
    ∃ n∈actionKernel G31 T,l ((c:G31→T) (g*n))≠0 ∧ k ((d:G31→T) (g*n))≠0 := by
  let f:G31→T := c
  let e:G31→T := d
  have hf:IsCocycle₁ f := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ c.property
  have he:IsCocycle₁ e := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ d.property
  exact coset_pair_projected_nonzero f e hf he (heegner_full_image c hc) (heegner_full_image d hd) l k hl hk g

theorem heegner_projected_pair_finite_coset
    (c d:cocycles₁ (Rep.ofDistribMulAction (ZMod 3) G31 T))
    (hc:H1π _ c≠0) (hd:H1π _ d≠0)
    (hcc:LocallyConstantMap G31 T (c:G31→T)) (hdd:LocallyConstantMap G31 T (d:G31→T))
    (l k:T→ₗ[ZMod 3] ZMod 3) (hl:l≠0) (hk:k≠0) (g:G31) :
    ∃ E:IntermediateField K31 L31, FiniteDimensional K31 E ∧ Normal K31 E ∧
      ∃ n∈actionKernel G31 T,∀ q∈E.fixingSubgroup,
        n*q∈actionKernel G31 T ∧
        l ((c:G31→T) (g*(n*q)))≠0 ∧ k ((d:G31→T) (g*(n*q)))≠0 := by
  let f:G31→T := c
  let e:G31→T := d
  have hf:IsCocycle₁ f := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ c.property
  have he:IsCocycle₁ e := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ d.property
  obtain ⟨E,hfin,hnorm,hzero⟩ := finite_normal_level_with_residual B (by norm_num) f e hf he hcc hdd
  obtain ⟨n,hn,hc',hd'⟩ := heegner_projected_pair_in_coset c d hc hd l k hl hk g
  refine ⟨E,hfin,hnorm,n,hn,fun q hq => ⟨Subgroup.mul_mem _ hn (hzero q hq).1,?_⟩⟩
  change l (f (g*(n*q)))≠0 ∧ k (e (g*(n*q)))≠0
  rw [←mul_assoc,right_coset_constant B f hf E (fun q hq => (hzero q hq).2.1) (g*n) q hq,
    right_coset_constant B e he E (fun q hq => (hzero q hq).2.2) (g*n) q hq]
  exact ⟨hc',hd'⟩
end
#print axioms coset_reflection
#print axioms coset_pair_projected_nonzero
#print axioms heegner_projected_pair_in_coset
#print axioms heegner_projected_pair_finite_coset
end GPT62NullHeegner
