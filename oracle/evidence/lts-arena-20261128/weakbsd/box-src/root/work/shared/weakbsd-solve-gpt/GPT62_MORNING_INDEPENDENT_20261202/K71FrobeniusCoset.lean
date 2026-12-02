import K71RationalFiniteLevel
/-! An actual finite normal rational extension and an outside-quadratic
coset whose squares retain the two prescribed cohomological values.
This is a Galois-coset theorem; it does not assert existence of a prime. -/
namespace GPT62Morning
open groupCohomology CrossCloseSah CrossCloseKrull CrossCloseKummerFp CrossCloseElliptic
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

theorem finite_coset_inert_square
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
    (l:VQ71→ₗ[ZMod 3] ZMod 3) (hl:l≠0)
    (heig:∀ P:VQ71,l (complexConj71 • P)=s*l P) :
    ∃ E:IntermediateField ℚ L71,FiniteDimensional ℚ E ∧ Normal ℚ E ∧
      ∃ g:GQ71,g∉H71 ∧ ∀ q∈E.fixingSubgroup,
        g*q∉H71 ∧ ∃ h:(g*q)^2∈H71,
          (⟨(g*q)^2,h⟩:H71)∈actionKernel H71 VQ71 ∧
          l (evalFun c ⟨(g*q)^2,h⟩)=1 ∧ l (evalFun d ⟨(g*q)^2,h⟩)=0 := by
  obtain ⟨E,hfin,hnorm,hzero⟩ := rational_finite_level c d hcc hdd
  obtain ⟨n,hn,hout,hval,hker,hc',hd'⟩ :=
    actual_same_sign_square c d hc hd s hs hcpar hdpar l hl heig
  let g := complexConj71*n.val
  let a := squareElt H71 complexConj71 conj_normalizes_H71 n
  letI : Normal ℚ E := hnorm
  letI : IsGalois ℚ E := IsGalois.mk
  have hnE : E.fixingSubgroup.Normal := @IsGalois.fixingSubgroup_normal_of_isGalois ℚ L71 _ _ _ E (inferInstance : IsGalois ℚ L71) this
  refine ⟨E,hfin,hnorm,g,hout,fun q hq => ?_⟩
  obtain ⟨hqres,hqH,hqc,hqd⟩ := hzero q hq
  have hout' : g*q∉H71 := by
    intro h
    apply hout
    have hh := H71.mul_mem h (H71.inv_mem hqH)
    simpa [mul_assoc] using hh
  let r := g⁻¹*q*g*q
  have hr : r∈E.fixingSubgroup := Subgroup.mul_mem _ (hnE.conj_mem' q hq g) hq
  obtain ⟨hrres,hrH,hrc,hrd⟩ := hzero r hr
  let b:H71 := ⟨r,hrH⟩
  have hv : (a*b).val=(g*q)^2 := by
    change a.val*r=(g*q)^2
    rw [show a.val=g^2 from hval]
    dsimp [r]
    rw [pow_two]
    group <;> simp [pow_two,mul_assoc]
  have hb : b∈actionKernel H71 VQ71 := fun P => hrres P
  have hk : a*b∈actionKernel H71 VQ71 := Subgroup.mul_mem _ hker hb
  have hc'' : l (evalFun c (a*b))=1 := by
    rw [projected_mul c l a b hker,show evalFun c b=0 from hrc,map_zero,add_zero]
    exact hc'
  have hd'' : l (evalFun d (a*b))=0 := by
    rw [projected_mul d l a b hker,show evalFun d b=0 from hrd,map_zero,add_zero]
    exact hd'
  have hsquare : (g*q)^2∈H71 := hv ▸ (a*b).property
  have he : (⟨(g*q)^2,hsquare⟩:H71)=a*b := Subtype.ext hv.symm
  exact ⟨hout',hsquare,by rw [he]; exact ⟨hk,hc'',hd''⟩⟩

end
#print axioms finite_coset_inert_square
end GPT62Morning
