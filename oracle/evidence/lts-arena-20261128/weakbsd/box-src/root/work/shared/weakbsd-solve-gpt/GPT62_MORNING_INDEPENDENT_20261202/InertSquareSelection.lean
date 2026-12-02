import IndependentProjection
/-! The inert-prime square constraint. An involution of the rational
Galois group normalizing the quadratic subgroup gives a square in the
quadratic group. Parity is required only on the residual kernel.
The arithmetic Frobenius realization is NOT part of this theorem. -/
namespace GPT62Morning
open groupCohomology CrossCloseSah GPT62NullHeegner
set_option maxHeartbeats 10000000
section Generic
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod 3) M]
  [DistribMulAction G M] [SMulCommClass G (ZMod 3) M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (H : Subgroup G) (t:G) (ht:t*t=1)
variable (hnorm:∀ n:H,t*n.val*t⁻¹∈H)
def conjElt (n:H) : H := ⟨t*n.val*t⁻¹,hnorm n⟩
def squareElt (n:H) : H := conjElt H t hnorm n * n

include ht in
theorem squareElt_val (n:H) :
    (squareElt H t hnorm n).val=(t*n.val)^2 := by
  have ht' : t⁻¹=t := by
    calc
      t⁻¹ = t⁻¹*1 := by rw [mul_one]
      _ = t⁻¹*(t*t) := by rw [ht]
      _ = t := by group
  change t*n.val*t⁻¹*n.val=(t*n.val)^2
  rw [ht',pow_two]
  group

theorem conj_kernel (n:H) (hn:n∈actionKernel H M) :
    conjElt H t hnorm n∈actionKernel H M := by
  intro P
  change (t*n.val*t⁻¹) • P=P
  rw [mul_smul,mul_smul]
  have he : n.val • (t⁻¹ • P)=t⁻¹ • P := hn _
  rw [he,smul_smul,mul_inv_cancel,one_smul]

theorem square_kernel (n:H) (hn:n∈actionKernel H M) :
    squareElt H t hnorm n∈actionKernel H M :=
  Subgroup.mul_mem _ (conj_kernel H t hnorm n hn) hn

variable (f:H→M) (hf:IsCocycle₁ f)
variable (s:ZMod 3)
variable (hpar:∀ n:H,n∈actionKernel H M → f (conjElt H t hnorm n)=s • (t • f n))

include hf hpar in
theorem square_eval (n:H) (hn:n∈actionKernel H M) :
    f (squareElt H t hnorm n)=s • (t • f n)+f n := by
  unfold squareElt
  rw [coc_mul f hf _ n (conj_kernel H t hnorm n hn),hpar n hn]

include hf hpar in
theorem square_projected (l:M→ₗ[ZMod 3] ZMod 3)
    (hs:s*s=1) (hl:∀ P:M,l (t • P)=s*l P)
    (n:H) (hn:n∈actionKernel H M) :
    l (f (squareElt H t hnorm n))=2*l (f n) := by
  rw [square_eval H t hnorm f hf s hpar n hn,map_add,map_smul,smul_eq_mul,hl]
  rw [←mul_assoc,hs,one_mul,two_mul]

include ht in
theorem same_sign_inert_square_select
    (c d:C (G:=H) (M:=M))
    (hfull:∀ e:C (G:=H) (M:=M), H1π _ e≠0 →
       ∀ P:M,∃ n∈actionKernel H M,evalFun e n=P)
    (hind:∀ r:ZMod 3,H1π _ (c-r • d)≠0) (hd:H1π _ d≠0)
    (s:ZMod 3) (hs:s*s=1)
    (hcpar:∀ n:H,n∈actionKernel H M → evalFun c (conjElt H t hnorm n)=s • (t • evalFun c n))
    (hdpar:∀ n:H,n∈actionKernel H M → evalFun d (conjElt H t hnorm n)=s • (t • evalFun d n))
    (l:M→ₗ[ZMod 3] ZMod 3) (hl:l≠0) (heig:∀ P:M,l (t • P)=s*l P) :
    ∃ n∈actionKernel H M,
      (squareElt H t hnorm n).val=(t*n.val)^2 ∧
      squareElt H t hnorm n∈actionKernel H M ∧
      l (evalFun c (squareElt H t hnorm n))=1 ∧
      l (evalFun d (squareElt H t hnorm n))=0 := by
  obtain ⟨n,hn,hc,hd'⟩ := projected_pair_surj c d l hfull hind hd hl 2 0
  refine ⟨n,hn,squareElt_val H t ht hnorm n,square_kernel H t hnorm n hn,?_,?_⟩
  · rw [square_projected H t hnorm _ (eval_coc c) s hcpar l hs heig n hn,hc]
    decide
  · rw [square_projected H t hnorm _ (eval_coc d) s hdpar l hs heig n hn,hd',mul_zero]

include ht in
theorem opposite_sign_inert_square_select
    (c d:C (G:=H) (M:=M))
    (hcfull:∀ P:M,∃ n∈actionKernel H M,evalFun c n=P)
    (hdfull:∀ P:M,∃ n∈actionKernel H M,evalFun d n=P)
    (s r:ZMod 3) (hs:s*s=1) (hr:r*r=1)
    (hcpar:∀ n:H,n∈actionKernel H M → evalFun c (conjElt H t hnorm n)=s • (t • evalFun c n))
    (hdpar:∀ n:H,n∈actionKernel H M → evalFun d (conjElt H t hnorm n)=r • (t • evalFun d n))
    (l k:M→ₗ[ZMod 3] ZMod 3) (hl:l≠0) (hk:k≠0)
    (heig:∀ P:M,l (t • P)=s*l P) (keig:∀ P:M,k (t • P)=r*k P) :
    ∃ n∈actionKernel H M,
      (squareElt H t hnorm n).val=(t*n.val)^2 ∧
      squareElt H t hnorm n∈actionKernel H M ∧
      l (evalFun c (squareElt H t hnorm n))≠0 ∧
      k (evalFun d (squareElt H t hnorm n))≠0 := by
  obtain ⟨n,hn,hc,hd'⟩ := coset_pair_projected_nonzero
    (evalFun c) (evalFun d) (eval_coc c) (eval_coc d) hcfull hdfull l k hl hk (1:H)
  rw [one_mul] at hc hd'
  refine ⟨n,hn,squareElt_val H t ht hnorm n,square_kernel H t hnorm n hn,?_,?_⟩
  · rw [square_projected H t hnorm _ (eval_coc c) s hcpar l hs heig n hn]
    exact mul_ne_zero (by decide) hc
  · rw [square_projected H t hnorm _ (eval_coc d) r hdpar k hr keig n hn]
    exact mul_ne_zero (by decide) hd'
end Generic
#print axioms squareElt_val
#print axioms square_eval
#print axioms same_sign_inert_square_select
#print axioms opposite_sign_inert_square_select
end GPT62Morning
