import ActualResidualScalar
import SahRestriction
/-! Genuine restriction detection for the actual E2605 residual
representation. The central scalar premise is discharged. -/
namespace GPT62Null
open CrossCloseKummerFp CrossCloseE2605 CrossCloseElliptic groupCohomology
set_option maxHeartbeats 10000000
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _
abbrev T3 := torsion Geo 3
abbrev Rep3 := Rep.ofDistribMulAction (ZMod 3) G T3
abbrev Coc := cocycles₁ Rep3

noncomputable def residualKernel : Subgroup G where
  carrier := {g | ∀ P:T3,g • P=P}
  one_mem' P := one_smul G P
  mul_mem' ha hb P := by rw [mul_smul,hb P,ha P]
  inv_mem' {a} ha P := by
    have hh := congrArg (fun Q:T3 => a⁻¹ • Q) (ha P)
    simpa [smul_smul] using hh.symm

theorem residualKernel_act (n:G) (hn:n∈residualKernel) (P:T3) : n • P=P := hn P

theorem residualKernel_conj (g n:G) (hn:n∈residualKernel) :
    g*n*g⁻¹∈residualKernel := by
  intro P
  rw [mul_smul,mul_smul,hn,smul_smul,mul_inv_cancel,one_smul]

theorem central_mod_kernel (z:G) (hz:∀ P:T3,z • P= -P) (g:G) :
    (g*z)⁻¹*(z*g)∈residualKernel := by
  intro P
  rw [mul_smul]
  have h : (z*g) • P=(g*z) • P := by
    rw [mul_smul,mul_smul,hz,hz,smul_neg]
  rw [h,smul_smul,inv_mul_cancel,one_smul]

theorem actual_H1_detected (c:Coc) (hn:H1π Rep3 c≠0) :
    ∃ n∈residualKernel,(c : G→T3) n≠0 := by
  obtain ⟨z,hz⟩ := actual_scalar_minus_one
  exact CrossCloseSah.H1_nonzero_detected_on_subgroup (by decide : (2:ZMod 3)≠0)
    residualKernel z hz (central_mod_kernel z hz) c hn

theorem isCoc (c:Coc) : IsCocycle₁ (G:=G) (A:=T3) (c:G→T3) :=
  isCocycle₁_of_mem_cocycles₁ (k:=ZMod 3) (A:=T3) _ c.property
section Generic
variable {A M : Type} [Group A] [AddCommGroup M] [DistribMulAction A M]
theorem gen_one (f:A→M) (hf:IsCocycle₁ f) : f 1=0 := by
  have h := hf 1 1
  rw [mul_one,one_smul] at h
  exact add_left_cancel (show f 1+f 1=f 1+0 by rw [add_zero,←h])
theorem gen_mul (f:A→M) (hf:IsCocycle₁ f) (n m:A) (hn:∀ x:M,n • x=x) :
    f (n*m)=f n+f m := by rw [hf,hn,add_comm]
theorem gen_conj (f:A→M) (hf:IsCocycle₁ f) (g n:A) (hn:∀ x:M,n • x=x) :
    f (g*n*g⁻¹)=g • f n := by
  have h := hf g g⁻¹
  rw [mul_inv_cancel,gen_one f hf] at h
  rw [hf (g*n) g⁻¹,hf g n,mul_smul,hn]
  calc
    _ = (g • f g⁻¹ + f g) + g • f n := by abel
    _ = _ := by rw [←h,zero_add]
end Generic
theorem coc_one (c:Coc) : (c:G→T3) 1=0 := gen_one (M:=T3) (c:G→T3) (isCoc c)
theorem coc_mul_kernel (c:Coc) {n m:G} (hn:n∈residualKernel) :
    (c:G→T3) (n*m)=(c:G→T3) n+(c:G→T3) m :=
  gen_mul (M:=T3) (c:G→T3) (isCoc c) n m (residualKernel_act n hn)
theorem coc_conjugate (c:Coc) (g n:G) (hn:n∈residualKernel) :
    (c:G→T3) (g*n*g⁻¹)= (SMul.smul g ((c:G→T3) n) : T3) :=
  gen_conj (M:=T3) (c:G→T3) (isCoc c) g n (residualKernel_act n hn)

noncomputable def restrictedImage (c:Coc) : Submodule (ZMod 3) T3 where
  carrier := {P | ∃ n∈residualKernel,(c:G→T3) n=P}
  zero_mem' := ⟨1,residualKernel.one_mem,coc_one c⟩
  add_mem' := by
    rintro P Q ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    exact ⟨n*m,residualKernel.mul_mem hn hm,coc_mul_kernel c hn⟩
  smul_mem' := by
    rintro r P ⟨n,hn,rfl⟩
    fin_cases r
    · change ∃ m∈residualKernel,(c:G→T3) m=(0:ZMod 3) • (c:G→T3) n
      rw [zero_smul]
      exact ⟨1,residualKernel.one_mem,coc_one c⟩
    · change ∃ m∈residualKernel,(c:G→T3) m=(1:ZMod 3) • (c:G→T3) n
      rw [one_smul]
      exact ⟨n,hn,rfl⟩
    · change ∃ m∈residualKernel,(c:G→T3) m=(2:ZMod 3) • (c:G→T3) n
      rw [two_smul]
      exact ⟨n*n,residualKernel.mul_mem hn hn,coc_mul_kernel c hn⟩

theorem restrictedImage_stable (c:Coc) (g:G) {P:T3} (hP:P∈restrictedImage c) :
    g • P∈restrictedImage c := by
  obtain ⟨n,hn,rfl⟩ := hP
  exact ⟨g*n*g⁻¹,residualKernel_conj g n hn,coc_conjugate c g n hn⟩

theorem stable_submodule_top (S:Submodule (ZMod 3) T3)
    (hstable:∀ g:G,∀ P∈S,g • P∈S) (P:T3) (hP:P∈S) (hn:P≠0) : S=⊤ := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI := actual_torsion_finite 3 (by decide)
  letI := Fintype.ofFinite T3
  obtain ⟨g,hg⟩ := independent_orbit_pair P hn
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
  rw [actual_three_torsion_card] at hhi
  have hcard : Nat.card S=Nat.card T3 := by rw [actual_three_torsion_card]; omega
  have hsurj : Function.Surjective (fun q:S => q.val) := by
    letI := Fintype.ofFinite S
    exact ((Fintype.bijective_iff_injective_and_card (fun q:S => q.val)).mpr
      ⟨Subtype.val_injective,by simpa only [Nat.card_eq_fintype_card] using hcard⟩).2
  apply top_unique
  intro q hq
  obtain ⟨r,rfl⟩ := hsurj q
  exact r.property

theorem actual_nonzero_class_full_residual_image (c:Coc) (hn:H1π Rep3 c≠0) :
    ∀ P:T3,∃ n∈residualKernel,(c:G→T3) n=P := by
  obtain ⟨n,hn0,hn1⟩ := actual_H1_detected c hn
  have htop : restrictedImage c=⊤ := stable_submodule_top _
    (fun g P h => restrictedImage_stable c g h) ((c:G→T3) n) ⟨n,hn0,rfl⟩ hn1
  intro P
  have hP : P∈restrictedImage c := by rw [htop]; trivial
  exact hP
end
#print axioms actual_H1_detected
#print axioms coc_conjugate
#print axioms actual_nonzero_class_full_residual_image
end GPT62Null
