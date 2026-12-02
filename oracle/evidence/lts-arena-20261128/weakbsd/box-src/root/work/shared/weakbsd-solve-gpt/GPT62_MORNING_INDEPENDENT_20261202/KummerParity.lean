import K71ActualSquare
/-! The conjugation parity of actual Kummer cocycles on the residual
kernel is forced by the parity of the point, independent of the chosen
division point and cohomology representative. -/
namespace GPT62Morning
open groupCohomology CrossCloseSah CrossCloseKummerFp
section Generic
variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable (H:Subgroup G) (t:G) (ht:t*t=1)
variable (hnorm:∀ n:H,t*n.val*t⁻¹∈H)
variable (Q:A) (hQ:3 • Q∈fixed H A)

theorem inv_eq_self (t:G) (ht:t*t=1) : t⁻¹=t := by
  calc
    _ = t⁻¹*1 := by rw [mul_one]
    _ = t⁻¹*(t*t) := by rw [ht]
    _ = t := by group

include ht in
theorem plus_kummer_parity (hP:t • (3 • Q)=3 • Q)
    (n:H) (hn:n∈actionKernel H (torsion A 3)) :
    evalFun (cocycle 3 Q hQ) (conjElt H t hnorm n)=
       t • evalFun (cocycle 3 Q hQ) n := by
  let T:torsion A 3 := ⟨t • Q-Q,by
    change 3 • (t • Q-Q)=0
    rw [nsmul_sub,←action_nsmul,hP,sub_self]⟩
  have he := congrArg Subtype.val (hn T)
  change n.val • (t • Q-Q)=t • Q-Q at he
  rw [smul_sub] at he
  apply Subtype.ext
  change (t*n.val*t⁻¹) • Q-Q=t • (n.val • Q-Q)
  rw [inv_eq_self t ht,mul_smul,mul_smul,smul_sub]
  have h : n.val • (t • Q)=n.val • Q+t • Q-Q := by
    calc
      _ = t • Q-Q+n.val • Q := eq_add_of_sub_eq he
      _ = _ := by abel
  have htt : t • (t • Q)=Q := by rw [←mul_smul,ht,one_smul]
  rw [h,smul_sub,smul_add,htt]
  abel

include ht in
theorem minus_kummer_parity (hP:t • ((3:ℕ) • Q)= -((3:ℕ) • Q : A))
    (n:H) (hn:n∈actionKernel H (torsion A 3)) :
    evalFun (cocycle 3 Q hQ) (conjElt H t hnorm n)=
       -(t • evalFun (cocycle 3 Q hQ) n) := by
  let T:torsion A 3 := ⟨t • Q+Q,by
    change 3 • (t • Q+Q)=0
    rw [nsmul_add,←action_nsmul,hP,neg_add_cancel]⟩
  have he := congrArg Subtype.val (hn T)
  change n.val • (t • Q+Q)=t • Q+Q at he
  rw [smul_add] at he
  apply Subtype.ext
  change (t*n.val*t⁻¹) • Q-Q= -(t • (n.val • Q-Q))
  rw [inv_eq_self t ht,mul_smul,mul_smul,smul_sub]
  have h : n.val • (t • Q)=t • Q+Q-n.val • Q := by
    exact eq_sub_of_add_eq he
  have htt : t • (t • Q)=Q := by rw [←mul_smul,ht,one_smul]
  rw [h,smul_sub,smul_add,htt]
  abel

theorem cohomology_equal_on_kernel
    (c d:C (G:=H) (M:=torsion A 3)) (he:H1π _ c=H1π _ d)
    (n:H) (hn:n∈actionKernel H (torsion A 3)) :
    evalFun c n=evalFun d n := by
  rw [H1π_eq_iff] at he
  obtain ⟨P,hP⟩ := isCoboundary₁_of_mem_coboundaries₁ (k:=ZMod 3) (A:=torsion A 3) _ he
  have hh := hP n
  change n • P-P=evalFun c n-evalFun d n at hh
  rw [show n • P=P from hn P,sub_self] at hh
  exact sub_eq_zero.mp hh.symm

include ht in
theorem plus_parity_class
    (hP:t • (3 • Q)=3 • Q)
    (c:C (G:=H) (M:=torsion A 3)) (he:H1π _ c=H1π _ (cocycle 3 Q hQ))
    (n:H) (hn:n∈actionKernel H (torsion A 3)) :
    evalFun c (conjElt H t hnorm n)=t • evalFun c n := by
  rw [cohomology_equal_on_kernel H c _ he _ (conj_kernel H t hnorm n hn),
    cohomology_equal_on_kernel H c _ he n hn]
  exact plus_kummer_parity H t ht hnorm Q hQ hP n hn

include ht in
theorem minus_parity_class
    (hP:t • ((3:ℕ) • Q)= -((3:ℕ) • Q : A))
    (c:C (G:=H) (M:=torsion A 3)) (he:H1π _ c=H1π _ (cocycle 3 Q hQ))
    (n:H) (hn:n∈actionKernel H (torsion A 3)) :
    evalFun c (conjElt H t hnorm n)= -(t • evalFun c n) := by
  rw [cohomology_equal_on_kernel H c _ he _ (conj_kernel H t hnorm n hn),
    cohomology_equal_on_kernel H c _ he n hn]
  exact minus_kummer_parity H t ht hnorm Q hQ hP n hn

#print axioms plus_kummer_parity
#print axioms minus_kummer_parity
#print axioms cohomology_equal_on_kernel
#print axioms plus_parity_class
#print axioms minus_parity_class
end Generic
end GPT62Morning
