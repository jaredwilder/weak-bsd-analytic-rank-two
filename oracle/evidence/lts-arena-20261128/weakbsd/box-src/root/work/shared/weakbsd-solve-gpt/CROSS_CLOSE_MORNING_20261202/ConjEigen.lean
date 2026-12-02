import K71FrobeniusCoset
/-! Genuine complex conjugation is not a scalar on the actual E2605[3]:
the division polynomial has a nonreal x-coordinate. -/
namespace CrossCloseMorning
open GPT62Morning WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseOdd CrossCloseKummerFp
noncomputable section
local instance : Fact (∀ r:ℚ,r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem sqrt3_positive_emb : ∃ s:L71,s^2=3 ∧ (embedding71 s).im=0 ∧ (3/2:ℝ)<(embedding71 s).re := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (3:L71) (n:=2) (by decide)
  let z:=embedding71 s
  have hz : z*z=3 := by
    change embedding71 s * embedding71 s=_
    rw [←map_mul,←pow_two,hs]
    exact map_ofNat _ _
  have hr:=congrArg Complex.re hz
  have hi:=congrArg Complex.im hz
  rw [Complex.mul_re] at hr
  rw [Complex.mul_im] at hi
  norm_num at hr hi
  have hprod:z.re*z.im=0 := by linarith
  have him:z.im=0 := by
    rcases mul_eq_zero.mp hprod with h|h
    · rw [h] at hr
      nlinarith [sq_nonneg z.im]
    · exact h
  have hrsq:z.re*z.re=3 := by rw [him] at hr; linarith
  by_cases hp:0≤z.re
  · exact ⟨s,hs,him,by nlinarith⟩
  · refine ⟨-s,by simpa using hs,?_,?_⟩
    · rw [map_neg,Complex.neg_im,him,neg_zero]
    · rw [map_neg,Complex.neg_re]
      nlinarith
theorem nonreal_psi_root : ∃ x:L71,psi (6786025:L71) x=0 ∧ complexConj71 x≠x := by
  obtain ⟨s,hs,hsi,hsr⟩ := sqrt3_positive_emb
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((6786025:L71)*(1-2*s/3)) (n:=2) (by decide)
  refine ⟨x,?_,?_⟩
  · unfold psi
    rw [show x^4=(x^2)^2 by ring,hx]
    linear_combination ((4: L71)*6786025^2/3)*hs
  · intro h
    have hc:=conj_embedding x
    rw [h] at hc
    have him:=congrArg Complex.im hc
    rw [Complex.star_def,Complex.conj_im] at him
    have hi : (embedding71 x).im=0 := by linarith
    have he:=congrArg embedding71 hx
    simp only [map_pow,map_mul,map_sub,map_one,map_ofNat,map_div₀] at he
    have hr:=congrArg Complex.re he
    rw [pow_two,Complex.mul_re,hi] at hr
    simp [Complex.mul_re,Complex.sub_re,Complex.div_re,hsi] at hr
    nlinarith [sq_nonneg (embedding71 x).re]
theorem conj_nonscalar : ∃ P:VQ71, complexConj71 • P≠P ∧ complexConj71 • P≠ -P := by
  obtain ⟨x,hx,hxc⟩ := nonreal_psi_root
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (f (6786025:L71) x) (n:=2) (by decide)
  haveI : (curve (6786025:L71)).IsElliptic := curve_elliptic _ (by norm_num)
  have hn : (curve (6786025:L71)).toAffine.Nonsingular x y :=
    equation_iff_nonsingular.mp ((equation_f _ _ _).mpr hy)
  have ht := three_torsion_converse _ _ _ hn (by norm_num) hx
  have he : EQ71.baseChange L71=(curve (6786025:L71)).toAffine := by
    rw [base_curve_eq]
    norm_num
  have hn' : (EQ71.baseChange L71).Nonsingular x y := he ▸ hn
  have ht' : 3 • (Point.some x y hn')=0 := by
    have hh : ∀ (hn' : (EQ71.baseChange L71).Nonsingular x y),
      3 • (Point.some x y hn')=0 := by
      rw [he]
      intro h
      exact ht
    exact hh hn'
  let P:VQ71 := ⟨Point.some x y hn',ht'⟩
  refine ⟨P,?_,?_⟩
  · intro h
    have hh:=congrArg Subtype.val h
    change complexConj71 • (Point.some x y hn')=Point.some x y hn' at hh
    rw [galois_smul_eq,Point.map_some] at hh
    exact hxc (Point.some.inj hh).1
  · intro h
    have hh:=congrArg Subtype.val h
    change complexConj71 • (Point.some x y hn')= -Point.some x y hn' at hh
    rw [galois_smul_eq,Point.map_some,Point.neg_some] at hh
    exact hxc (Point.some.inj hh).1

theorem conj_eigenfunctional_both (s:ZMod 3) (hs:s*s=1) :
    ∃ l:VQ71→ₗ[ZMod 3] ZMod 3,l≠0 ∧ ∀ P:VQ71,l (complexConj71 • P)=s*l P := by
  let T:=DistribMulAction.toLinearMap (ZMod 3) VQ71 complexConj71
  let L:=LinearMap.id+s • T
  have ht (P:VQ71) : T (T P)=P := by
    change complexConj71 • (complexConj71 • P)=P
    rw [←mul_smul,conj_order_two,one_smul]
  obtain ⟨P,hp,hm⟩ := conj_nonscalar
  have hL : L P≠0 := by
    have hsign : s=1 ∨ s= -1 := by
      have hh := mul_self_sub_mul_self s 1
      have he : (s+1)*(s-1)=0 := by rw [←hh,hs]; simp
      rcases mul_eq_zero.mp he with he|he
      · right; exact eq_neg_of_add_eq_zero_left he
      · left; exact sub_eq_zero.mp he
    change P+s • (complexConj71 • P)≠0
    rcases hsign with rfl|rfl
    · simp only [one_smul]
      intro h
      exact hm (eq_neg_of_add_eq_zero_right h)
    · simp only [neg_smul,one_smul]
      intro h
      exact hp (sub_eq_zero.mp (show P-complexConj71 • P=0 from h)).symm
  let b:=Module.Free.chooseBasis (ZMod 3) VQ71
  obtain ⟨i,hi⟩ : ∃ i,b.repr (L P) i≠0 := by
    by_contra h
    push_neg at h
    apply hL
    apply b.repr.injective
    ext i
    simpa using h i
  let l:VQ71→ₗ[ZMod 3] ZMod 3 := (b.coord i).comp L
  refine ⟨l,?_,?_⟩
  · intro h
    apply hi
    have hh:=LinearMap.congr_fun h P
    exact hh
  · intro Q
    have he : L (T Q)=s • L Q := by
      change T Q+s • T (T Q)=s • (Q+s • T Q)
      rw [ht,smul_add,smul_smul,hs,one_smul,add_comm]
    change l (T Q)=s*l Q
    change b.coord i (L (T Q))=s*b.coord i (L Q)
    rw [he,map_smul,smul_eq_mul]

open groupCohomology CrossCloseSah CrossCloseKrull
theorem finite_coset_inert_square_actual_eigen
    (c d:CH71)
    (hc:H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _))
    (hd:H1π _ d≠0)
    (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hdd:LocallyConstantMap H71 VQ71 (evalFun d))
    (s:ZMod 3) (hs:s*s=1)
    (hcpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun c n))
    (hdpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun d (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun d n))
    :
    ∃ l:VQ71→ₗ[ZMod 3] ZMod 3,l≠0 ∧
    ∃ E:IntermediateField ℚ L71,FiniteDimensional ℚ E ∧ Normal ℚ E ∧
      ∃ g:GQ71,g∉H71 ∧ ∀ q∈E.fixingSubgroup,
        g*q∉H71 ∧ ∃ h:(g*q)^2∈H71,
          (⟨(g*q)^2,h⟩:H71)∈actionKernel H71 VQ71 ∧
          l (evalFun c ⟨(g*q)^2,h⟩)=1 ∧ l (evalFun d ⟨(g*q)^2,h⟩)=0 := by
  obtain ⟨l,hl,heig⟩ := conj_eigenfunctional_both s hs
  exact ⟨l,hl,finite_coset_inert_square c d hc hd hcc hdd s hs hcpar hdpar l hl heig⟩

#print axioms sqrt3_positive_emb
#print axioms nonreal_psi_root
#print axioms conj_nonscalar
#print axioms conj_eigenfunctional_both
#print axioms finite_coset_inert_square_actual_eigen
end
end CrossCloseMorning
