import ResidualFiniteLevel
/-! Full residual image over the actual Heegner field (not just Q).
A single nonzero class restricts surjectively to the torsion-field kernel.
This is the algebraic prerequisite for prescribing residual evaluations
inside any chosen residual Frobenius coset. -/
namespace GPT62NullHeegner
open CrossCloseSah CrossCloseOdd CrossCloseHeegner31 CrossCloseKummerFp CrossCloseElliptic groupCohomology
set_option maxHeartbeats 10000000
noncomputable section
section Generic
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
  [DistribMulAction G M] [SMulCommClass G (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem coc_mul (f:G→M) (hf:IsCocycle₁ f) (n m:G) (hn:n∈actionKernel G M) :
    f (n*m)=f n+f m := by
  rw [hf,(show ∀ x:M,n • x=x from hn),add_comm]
theorem coc_conj (f:G→M) (hf:IsCocycle₁ f) (g n:G) (hn:n∈actionKernel G M) :
    f (g*n*g⁻¹)=g • f n := by
  have h := hf g g⁻¹
  rw [mul_inv_cancel,map_one_of_isCocycle₁ hf] at h
  rw [hf (g*n) g⁻¹,hf g n,mul_smul,(show ∀ x:M,n • x=x from hn)]
  calc
    _ = (g • f g⁻¹ + f g) + g • f n := by abel
    _ = _ := by rw [←h,zero_add]
theorem conj_mem (g n:G) (hn:n∈actionKernel G M) :
    g*n*g⁻¹∈actionKernel G M := by
  intro t
  rw [mul_smul,mul_smul,(show ∀ x:M,n • x=x from hn),smul_smul,mul_inv_cancel,one_smul]
noncomputable def image (f:G→M) (hf:IsCocycle₁ f) : Submodule (ZMod 3) M where
  carrier := {t | ∃ n∈actionKernel G M,f n=t}
  zero_mem' := ⟨1,Subgroup.one_mem _,map_one_of_isCocycle₁ hf⟩
  add_mem' := by
    rintro P Q ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    exact ⟨n*m,Subgroup.mul_mem _ hn hm,coc_mul f hf n m hn⟩
  smul_mem' := by
    rintro r P ⟨n,hn,rfl⟩
    fin_cases r
    · change ∃ m∈actionKernel G M,f m=(0:ZMod 3) • f n
      rw [zero_smul]
      exact ⟨1,Subgroup.one_mem _,map_one_of_isCocycle₁ hf⟩
    · change ∃ m∈actionKernel G M,f m=(1:ZMod 3) • f n
      rw [one_smul]
      exact ⟨n,hn,rfl⟩
    · change ∃ m∈actionKernel G M,f m=(2:ZMod 3) • f n
      rw [two_smul]
      exact ⟨n*n,Subgroup.mul_mem _ hn hn,coc_mul f hf n n hn⟩
theorem image_stable (f:G→M) (hf:IsCocycle₁ f) (g:G) {P:M} (hp:P∈image f hf) :
    g • P∈image f hf := by
  obtain ⟨n,hn,rfl⟩ := hp
  exact ⟨g*n*g⁻¹,conj_mem g n hn,coc_conj f hf g n hn⟩
theorem independent_pair (P:M) (hn:P≠0)
    (hline:¬ ∀ g:G,g • P=P ∨ g • P= -P) :
    ∃ g:G, LinearIndependent (ZMod 3) ![P,g • P] := by
  push_neg at hline
  obtain ⟨g,hg,hng⟩ := hline
  have hnz : g • P≠0 := by
    intro h
    apply hn
    calc
      P = g⁻¹ • (g • P) := (inv_smul_smul g P).symm
      _ = 0 := by rw [h,smul_zero]
  have hspan : g • P∉Submodule.span (ZMod 3) {P} := by
    intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    fin_cases r
    · change (0:ZMod 3) • P=g • P at hr
      rw [zero_smul] at hr
      exact hnz hr.symm
    · change (1:ZMod 3) • P=g • P at hr
      rw [one_smul] at hr
      exact hg hr.symm
    · have h2 : (2:ZMod 3)= -1 := by decide
      change (2:ZMod 3) • P=g • P at hr
      rw [h2,neg_one_smul] at hr
      exact hng hr.symm
  refine ⟨g,LinearIndependent.pair_iff.mpr ?_⟩
  intro s t h
  have ht : t=0 := by
    by_contra ht
    apply hspan
    apply Submodule.mem_span_singleton.mpr
    refine ⟨-(t⁻¹*s),?_⟩
    have hh : t • (g • P) = -(s • P) := eq_neg_of_add_eq_zero_right h
    have hhh := congrArg (fun q:M => t⁻¹ • q) hh
    simpa [smul_smul,ht,smul_neg,neg_smul] using hhh.symm
  subst t
  have hs : s • P=0 := by simpa using h
  exact ⟨(smul_eq_zero.mp hs).resolve_right hn,rfl⟩
theorem stable_top (hcard:Nat.card M=9)
    (hline:∀ P:M,P≠0 → ¬ ∀ g:G,g • P=P ∨ g • P= -P)
    (S:Submodule (ZMod 3) M) (hstable:∀ g:G,∀ P∈S,g • P∈S)
    (P:M) (hP:P∈S) (hn:P≠0) : S=⊤ := by
  letI : Finite M := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  letI := Fintype.ofFinite M
  obtain ⟨g,hg⟩ := independent_pair P hn (hline P hn)
  let f : ZMod 3 × ZMod 3 → S := fun q =>
    ⟨q.1 • P+q.2 • (g • P),S.add_mem (S.smul_mem _ hP) (S.smul_mem _ (hstable g P hP))⟩
  have hf : Function.Injective f := by
    intro q r he
    have h := congrArg Subtype.val he
    change q.1 • P+q.2 • (g • P)=r.1 • P+r.2 • (g • P) at h
    have hh : (q.1-r.1) • P+(q.2-r.2) • (g • P)=0 := by
      rw [sub_smul,sub_smul]
      rw [show (q.1 • P-r.1 • P)+(q.2 • (g • P)-r.2 • (g • P))=
        (q.1 • P+q.2 • (g • P))-(r.1 • P+r.2 • (g • P)) by abel,h,sub_self]
    have h' := LinearIndependent.pair_iff.mp hg _ _ hh
    exact Prod.ext (sub_eq_zero.mp h'.1) (sub_eq_zero.mp h'.2)
  have hlo := Nat.card_le_card_of_injective f hf
  have hhi := Nat.card_le_card_of_injective (fun q:S => q.val) Subtype.val_injective
  have h9 : Nat.card (ZMod 3 × ZMod 3)=9 := by simp [Nat.card_eq_fintype_card,ZMod.card]
  rw [h9] at hlo
  rw [hcard] at hhi
  have hc : Nat.card S=Nat.card M := by rw [hcard]; omega
  have hsurj : Function.Surjective (fun q:S => q.val) := by
    letI := Fintype.ofFinite S
    exact ((Fintype.bijective_iff_injective_and_card (fun q:S => q.val)).mpr
      ⟨Subtype.val_injective,by simpa only [Nat.card_eq_fintype_card] using hc⟩).2
  apply top_unique
  intro q hq
  obtain ⟨r,rfl⟩ := hsurj q
  exact r.property
theorem full_image (hcard:Nat.card M=9)
    (hline:∀ P:M,P≠0 → ¬ ∀ g:G,g • P=P ∨ g • P= -P)
    (z:G) (hz:∀ P:M,z • P= -P)
    (c:cocycles₁ (Rep.ofDistribMulAction (ZMod 3) G M))
    (hc:H1π _ c≠0) : ∀ P:M,∃ n∈actionKernel G M,(c:G→M) n=P := by
  let f:G→M := c
  have hf:IsCocycle₁ f := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ c.property
  obtain ⟨n,hn,hv⟩ := nonzero_detected_actual_kernel (by decide : (2:ZMod 3)≠0) z hz c hc
  have ht := stable_top hcard hline (image f hf) (fun g P h => image_stable f hf g h)
    (f n) ⟨n,hn,rfl⟩ hv
  intro P
  have hP:P∈image f hf := by rw [ht]; trivial
  exact hP
theorem coset_full_image (f:G→M) (hf:IsCocycle₁ f)
    (hs:∀ P:M,∃ n∈actionKernel G M,f n=P)
    (g:G) (P:M) : ∃ n∈actionKernel G M,f (g*n)=P := by
  obtain ⟨n,hn,he⟩ := hs (g⁻¹ • (P-f g))
  refine ⟨n,hn,?_⟩
  rw [hf,he,smul_smul,mul_inv_cancel,one_smul,sub_add_cancel]
end Generic

local instance : Fact (∀ r : ℚ, r^2≠(-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K31 L31 := AlgebraicClosure.instAlgebra K31
local instance : DecidableEq K31 := Classical.decEq _
local instance : DecidableEq L31 := Classical.decEq _
local instance : IsGalois K31 L31 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem heegner_no_line (P:T) (hn:P≠0) :
    ¬ ∀ g:G31,g • P=P ∨ g • P= -P := by
  intro h
  apply no_stable_three_line (L:=L31) B (by norm_num) heegner_three_nonsquare
    P.val P.property (fun he => hn (Subtype.ext he))
  intro g
  rcases h g with h|h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)
theorem heegner_full_image
    (c:cocycles₁ (Rep.ofDistribMulAction (ZMod 3) G31 T))
    (hc:H1π _ c≠0) : ∀ P:T,∃ n∈actionKernel G31 T,(c:G31→T) n=P := by
  obtain ⟨z,hz⟩ := heegner_residual_scalar
  exact full_image heegner_residual_card heegner_no_line z hz c hc
theorem heegner_full_image_in_coset
    (c:cocycles₁ (Rep.ofDistribMulAction (ZMod 3) G31 T))
    (hc:H1π _ c≠0) (g:G31) (P:T) :
    ∃ n∈actionKernel G31 T,(c:G31→T) (g*n)=P := by
  let f:G31→T := c
  have hf:IsCocycle₁ f := isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) _ c.property
  exact coset_full_image f hf (heegner_full_image c hc) g P
end
#print axioms full_image
#print axioms coset_full_image
#print axioms heegner_full_image
#print axioms heegner_full_image_in_coset
end GPT62NullHeegner
