import PairLinear
/-! Genuine scalar selection for independent H¹ classes on any residual
coset. The same projection is used for both classes. -/
namespace CrossCloseMorning
open CrossCloseSah GPT62NullHeegner groupCohomology
variable {G M : Type} [Group G] [AddCommGroup M] [Module F M]
  [DistribMulAction G M] [SMulCommClass G F M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev Coc (G M : Type) [Group G] [AddCommGroup M] [Module F M]
  [DistribMulAction G M] [SMulCommClass G F M] :=
  cocycles₁ (Rep.ofDistribMulAction F G M)

noncomputable def pairImage (c d : G → M) (hc : IsCocycle₁ c) (hd : IsCocycle₁ d)
    (l : M →ₗ[F] F) : Submodule F (F × F) where
  carrier := {v | ∃ n ∈ actionKernel G M, (l (c n),l (d n))=v}
  zero_mem' := ⟨1,Subgroup.one_mem _,by
    simp [map_one_of_isCocycle₁ hc,map_one_of_isCocycle₁ hd]⟩
  add_mem' := by
    rintro u v ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    refine ⟨n*m,Subgroup.mul_mem _ hn hm,?_⟩
    rw [coc_mul c hc n m hn,coc_mul d hd n m hn,map_add,map_add]
    rfl
  smul_mem' := by
    rintro r v ⟨n,hn,rfl⟩
    fin_cases r
    · change ∃ m ∈ actionKernel G M, (l (c m),l (d m))=(0:F) • (l (c n),l (d n))
      rw [zero_smul]
      exact ⟨1,Subgroup.one_mem _,by simp [map_one_of_isCocycle₁ hc,map_one_of_isCocycle₁ hd]⟩
    · change ∃ m ∈ actionKernel G M, (l (c m),l (d m))=(1:F) • (l (c n),l (d n))
      rw [one_smul]
      exact ⟨n,hn,rfl⟩
    · change ∃ m ∈ actionKernel G M, (l (c m),l (d m))=(2:F) • (l (c n),l (d n))
      rw [two_smul]
      refine ⟨n*n,Subgroup.mul_mem _ hn hn,?_⟩
      rw [coc_mul c hc n n hn,coc_mul d hd n n hn,map_add,map_add]
      rfl

theorem projected_pair_surj
    (c d : Coc G M)
    (hind : ∀ a b : F, a ≠ 0 ∨ b ≠ 0 → H1π _ (a • c+b • d)≠0)
    (hfull : ∀ e : Coc G M, H1π _ e≠0 →
       ∀ P : M, ∃ n ∈ actionKernel G M, (e : G → M) n=P)
    (l : M →ₗ[F] F) (hl : l≠0) :
    ∀ x y : F, ∃ n ∈ actionKernel G M,
      l ((c : G → M) n)=x ∧ l ((d : G → M) n)=y := by
  let cf : G → M := c
  let df : G → M := d
  have hc : IsCocycle₁ cf := isCocycle₁_of_mem_cocycles₁ (k:=F) _ c.property
  have hd : IsCocycle₁ df := isCocycle₁_of_mem_cocycles₁ (k:=F) _ d.property
  have htop : pairImage cf df hc hd l = ⊤ := by
    apply pair_submodule_full
    intro a b hab
    obtain ⟨P,hP⟩ : ∃ P : M, l P≠0 := by
      by_contra h
      push_neg at h
      exact hl (LinearMap.ext h)
    obtain ⟨n,hn,he⟩ := hfull (a • c+b • d) (hind a b hab) P
    refine ⟨(l (cf n),l (df n)),⟨n,hn,rfl⟩,?_⟩
    have hh : a • cf n+b • df n=P := he
    have hh' := congrArg l hh
    rw [map_add,map_smul,map_smul] at hh'
    change a*l (cf n)+b*l (df n)=l P at hh'
    exact hh' ▸ hP
  intro x y
  have h : (x,y)∈pairImage cf df hc hd l := by rw [htop]; trivial
  obtain ⟨n,hn,he⟩ := h
  exact ⟨n,hn,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem projected_pair_coset_surj
    (c d : Coc G M)
    (hind : ∀ a b : F, a ≠ 0 ∨ b ≠ 0 → H1π _ (a • c+b • d)≠0)
    (hfull : ∀ e : Coc G M, H1π _ e≠0 →
       ∀ P : M, ∃ n ∈ actionKernel G M, (e : G → M) n=P)
    (l : M →ₗ[F] F) (hl : l≠0) (g : G) (x y : F) :
    ∃ n ∈ actionKernel G M, l ((c : G → M) (g*n))=x ∧
      l ((d : G → M) (g*n))=y := by
  let cf : G → M := c
  let df : G → M := d
  have hc : IsCocycle₁ cf := isCocycle₁_of_mem_cocycles₁ (k:=F) _ c.property
  have hd : IsCocycle₁ df := isCocycle₁_of_mem_cocycles₁ (k:=F) _ d.property
  let l' : M →ₗ[F] F := l.comp (DistribSMul.toLinearMap F M g)
  have hl' : l'≠0 := by
    intro h
    apply hl
    ext P
    have he := DFunLike.congr_fun h (g⁻¹ • P)
    change l (g • (g⁻¹ • P))=0 at he
    simpa [smul_smul] using he
  obtain ⟨n,hn,hx,hy⟩ := projected_pair_surj c d hind hfull l' hl'
    (x-l (cf g)) (y-l (df g))
  change l (g • cf n)=x-l (cf g) at hx
  change l (g • df n)=y-l (df g) at hy
  refine ⟨n,hn,?_⟩
  change l (cf (g*n))=x ∧ l (df (g*n))=y
  rw [hc g n,hd g n,map_add,map_add,hx,hy,sub_add_cancel,sub_add_cancel]
  exact ⟨rfl,rfl⟩

#print axioms pairImage
#print axioms projected_pair_surj
#print axioms projected_pair_coset_surj
end CrossCloseMorning
