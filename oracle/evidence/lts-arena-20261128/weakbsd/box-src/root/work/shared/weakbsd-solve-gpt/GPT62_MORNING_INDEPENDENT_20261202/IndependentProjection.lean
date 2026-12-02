import HeegnerCosetPair
/-! Annihilate a test class and detect an independent seed at a prescribed
residual coset. Uses actual restriction surjectivity for every nonzero
linear combination, rather than a scalar endomorphism-ring assumption. -/
namespace GPT62Morning
open groupCohomology CrossCloseSah GPT62NullHeegner
set_option maxHeartbeats 10000000
section Generic
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
 [DistribMulAction G M] [SMulCommClass G (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev C := cocycles₁ (Rep.ofDistribMulAction (ZMod 3) G M)
variable (c d : C (G:=G) (M:=M))
variable (l:M→ₗ[ZMod 3] ZMod 3)
def evalFun (c : C (G:=G) (M:=M)) : G→M := c
theorem eval_sub_smul (r:ZMod 3) (g:G) :
    evalFun (c-r • d) g=evalFun c g-r • evalFun d g := rfl
theorem eval_coc (c : C (G:=G) (M:=M)) : IsCocycle₁ (evalFun c) :=
  isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ c.property
theorem projected_mul (g h:G) (hg:g∈actionKernel G M) :
    l (evalFun c (g*h))=l (evalFun c g)+l (evalFun c h) := by
  rw [coc_mul _ (eval_coc c) g h hg,map_add]
theorem projected_inv (g:G) (hg:g∈actionKernel G M) :
    l (evalFun c g⁻¹)= -l (evalFun c g) := by
  have hh := projected_mul c l g g⁻¹ hg
  rw [mul_inv_cancel,map_one_of_isCocycle₁ (eval_coc c),map_zero] at hh
  exact eq_neg_of_add_eq_zero_right hh.symm

theorem scalar_projection_surj
    (hs:∀ P:M,∃ n∈actionKernel G M,evalFun d n=P) (hl:l≠0) :
    ∀ x:ZMod 3,∃ n∈actionKernel G M,l (evalFun d n)=x := by
  obtain ⟨P,hP⟩ : ∃ P:M,l P≠0 := by
    by_contra h
    push_neg at h
    exact hl (LinearMap.ext h)
  intro x
  obtain ⟨n,hn,he⟩ := hs ((x/(l P)) • P)
  refine ⟨n,hn,?_⟩
  rw [he,map_smul,smul_eq_mul,div_mul_cancel₀ _ hP]

theorem independent_kernel_selection
    (hfull:∀ e:C (G:=G) (M:=M), H1π _ e≠0 →
       ∀ P:M,∃ n∈actionKernel G M,evalFun e n=P)
    (hind:∀ r:ZMod 3,H1π _ (c-r • d)≠0) (hd:H1π _ d≠0) (hl:l≠0) :
    ∃ n∈actionKernel G M,l (evalFun c n)≠0 ∧ l (evalFun d n)=0 := by
  by_contra! h
  obtain ⟨m,hm,hdm⟩ := scalar_projection_surj d l (hfull d hd) hl 1
  let r := l (evalFun c m)
  have he (n:G) (hn:n∈actionKernel G M) :
      l (evalFun c n)=r*l (evalFun d n) := by
    have hv : ∀ v:ZMod 3,v=0 ∨ v=1 ∨ v=2 := by decide
    rcases hv (l (evalFun d n)) with h0|h1|h2
    ·
      have hh := h n hn
      have hc : l (evalFun c n)=0 := by by_contra hh'; exact (hh hh') h0
      rw [hc,h0,mul_zero]
    ·
      have hN : n*m⁻¹∈actionKernel G M := Subgroup.mul_mem _ hn (Subgroup.inv_mem _ hm)
      have hdN : l (evalFun d (n*m⁻¹))=0 := by
        rw [projected_mul d l n m⁻¹ hn,projected_inv d l m hm,h1,hdm,add_neg_cancel]
      have hcN : l (evalFun c (n*m⁻¹))=0 := by
        by_contra hh
        exact (h _ hN hh) hdN
      rw [projected_mul c l n m⁻¹ hn,projected_inv c l m hm] at hcN
      change l (evalFun c n)+ -r=0 at hcN
      rw [h1,mul_one]
      exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hcN : l (evalFun c n)-r=0)
    ·
      have hN : n*m∈actionKernel G M := Subgroup.mul_mem _ hn hm
      have hdN : l (evalFun d (n*m))=0 := by
        rw [projected_mul d l n m hn,h2,hdm]
        decide
      have hcN : l (evalFun c (n*m))=0 := by
        by_contra hh
        exact (h _ hN hh) hdN
      rw [projected_mul c l n m hn] at hcN
      change l (evalFun c n)+r=0 at hcN
      have hr : r*2= -r := by
        rw [show (2:ZMod 3)= -1 by decide,mul_neg_one]
      rw [h2,hr]
      exact eq_neg_of_add_eq_zero_left hcN
  obtain ⟨P,hP⟩ : ∃ P:M,l P≠0 := by
    by_contra h
    push_neg at h
    exact hl (LinearMap.ext h)
  obtain ⟨n,hn,hN⟩ := hfull (c-r • d) (hind r) P
  apply hP
  rw [← hN,eval_sub_smul,map_sub,map_smul,smul_eq_mul,he n hn,sub_self]

theorem projected_pair_surj
    (hfull:∀ e:C (G:=G) (M:=M), H1π _ e≠0 →
       ∀ P:M,∃ n∈actionKernel G M,evalFun e n=P)
    (hind:∀ r:ZMod 3,H1π _ (c-r • d)≠0) (hd:H1π _ d≠0) (hl:l≠0) :
    ∀ x y:ZMod 3,∃ n∈actionKernel G M,l (evalFun c n)=x ∧ l (evalFun d n)=y := by
  obtain ⟨n,hn,hcn,hdn⟩ := independent_kernel_selection c d l hfull hind hd hl
  obtain ⟨m,hm,hdm⟩ := scalar_projection_surj d l (hfull d hd) hl
    1
  intro x y
  have hnscale (a:ZMod 3) : ∃ t∈actionKernel G M,
      l (evalFun c t)=a*l (evalFun c n) ∧ l (evalFun d t)=0 := by
    have hh : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ a:ZMod 3,a=0 ∨ a=1 ∨ a=2) a
    rcases hh with rfl|rfl|rfl
    · exact ⟨1,Subgroup.one_mem _,by rw [map_one_of_isCocycle₁ (eval_coc c),map_zero,zero_mul],
        by rw [map_one_of_isCocycle₁ (eval_coc d),map_zero]⟩
    · exact ⟨n,hn,by rw [one_mul],hdn⟩
    · refine ⟨n*n,Subgroup.mul_mem _ hn hn,?_,?_⟩
      · rw [projected_mul c l n n hn,two_mul]
      · rw [projected_mul d l n n hn,hdn,zero_add]
  obtain ⟨u,hu,hy⟩ := scalar_projection_surj d l (hfull d hd) hl y
  obtain ⟨t,ht,htc,htd⟩ := hnscale ((x-l (evalFun c u))/(l (evalFun c n)))
  refine ⟨t*u,Subgroup.mul_mem _ ht hu,?_,?_⟩
  · rw [projected_mul c l t u ht,htc,div_mul_cancel₀ _ hcn,sub_add_cancel]
  · rw [projected_mul d l t u ht,htd,zero_add,hy]

noncomputable def translatedProjection (g:G) : M→ₗ[ZMod 3] ZMod 3 :=
  l.comp (DistribMulAction.toLinearMap (ZMod 3) M g)

theorem translatedProjection_ne (hl:l≠0) (g:G) : translatedProjection l g≠0 := by
  intro h
  apply hl
  ext P
  have he := LinearMap.congr_fun h (g⁻¹ • P)
  change l (g • (g⁻¹ • P))=0 at he
  rwa [smul_smul,mul_inv_cancel,one_smul] at he

theorem independent_pair_in_any_coset
    (hfull:∀ e:C (G:=G) (M:=M), H1π _ e≠0 →
       ∀ P:M,∃ n∈actionKernel G M,evalFun e n=P)
    (hind:∀ r:ZMod 3,H1π _ (c-r • d)≠0) (hd:H1π _ d≠0) (hl:l≠0)
    (g:G) (x y:ZMod 3) :
    ∃ n∈actionKernel G M,l (evalFun c (g*n))=x ∧ l (evalFun d (g*n))=y := by
  obtain ⟨n,hn,hcn,hdn⟩ := projected_pair_surj c d (translatedProjection l g)
      hfull hind hd (translatedProjection_ne l hl g)
      (x-l (evalFun c g)) (y-l (evalFun d g))
  change l (g • evalFun c n)=x-l (evalFun c g) at hcn
  change l (g • evalFun d n)=y-l (evalFun d g) at hdn
  refine ⟨n,hn,?_,?_⟩
  · rw [eval_coc c g n,map_add,hcn,sub_add_cancel]
  · rw [eval_coc d g n,map_add,hdn,sub_add_cancel]

theorem class_independence_of_not_span
    (h : H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _)) :
    ∀ r:ZMod 3,H1π _ (c-r • d)≠0 := by
  intro r hr
  apply h
  apply Submodule.mem_span_singleton.mpr
  refine ⟨r,?_⟩
  let f := (H1π (Rep.ofDistribMulAction (ZMod 3) G M)).hom
  change f (c-r • d)=0 at hr
  rw [map_sub,map_smul,sub_eq_zero] at hr
  exact hr.symm

#print axioms independent_kernel_selection
#print axioms projected_pair_surj
#print axioms independent_pair_in_any_coset
#print axioms class_independence_of_not_span
end Generic
end GPT62Morning
