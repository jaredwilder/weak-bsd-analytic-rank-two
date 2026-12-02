import K71RationalAction
/-! Full residual image for the actual quadratic subgroup acting on
the rational geometric model, together with actual inert-square
selection (conditional only on the specified parity/eigenfunctionals
and nonzero independent cohomology classes). -/
namespace GPT62Morning
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseKummerFp CrossCloseOdd
open groupCohomology CrossCloseSah GPT62NullHeegner
noncomputable section
local instance : Fact (∀ r:ℚ,r^2≠(-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev CH71 := C (G:=H71) (M:=VQ71)

theorem H71_card : Nat.card VQ71=9 := by
  rw [Nat.card_congr torsionEquiv71.toEquiv]
  exact base_torsion_card B71 (by norm_num)
theorem H71_no_line (P:VQ71) (hn:P≠0) :
    ¬∀ g:H71,g • P=P ∨ g • P= -P := by
  intro h
  have hn' : torsionEquiv71 P≠0 := by
    intro he
    apply hn
    exact torsionEquiv71.injective (he.trans (map_zero _).symm)
  apply no_line_general B71 (by norm_num) K71_three_nonsquare (torsionEquiv71 P) hn'
  intro g
  rcases h (H71Equiv g) with hp|hp
  · left
    have hh := congrArg torsionEquiv71 hp
    change torsionEquiv71 (restrictQ71 g • P)=torsionEquiv71 P at hh
    rwa [action_torsion_compat] at hh
  · right
    have hh := congrArg torsionEquiv71 hp
    change torsionEquiv71 (restrictQ71 g • P)=torsionEquiv71 (-P) at hh
    rwa [action_torsion_compat,map_neg] at hh
theorem H71_scalar : ∃ g:H71,∀ P:VQ71,g • P= -P := by
  obtain ⟨g,hg⟩ := CrossCloseOdd.actual_scalar_minus_one (L:=L71) B71 (by norm_num) K71_three_nonsquare
  refine ⟨H71Equiv g,fun P => torsionEquiv71.injective ?_⟩
  change torsionEquiv71 (restrictQ71 g • P)=torsionEquiv71 (-P)
  rw [action_torsion_compat,hg,map_neg]
theorem H71_full_image (c:CH71) (hc:H1π _ c≠0) :
    ∀ P:VQ71,∃ n∈actionKernel H71 VQ71,evalFun c n=P := by
  obtain ⟨g,hg⟩ := H71_scalar
  exact full_image H71_card H71_no_line g hg c hc

theorem actual_same_sign_square
    (c d:CH71)
    (hc:H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _))
    (hd:H1π _ d≠0)
    (s:ZMod 3) (hs:s*s=1)
    (hcpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun c n))
    (hdpar:∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun d (conjElt H71 complexConj71 conj_normalizes_H71 n)=s • (complexConj71 • evalFun d n))
    (l:VQ71→ₗ[ZMod 3] ZMod 3) (hl:l≠0)
    (heig:∀ P:VQ71,l (complexConj71 • P)=s*l P) :
    ∃ n∈actionKernel H71 VQ71,
      complexConj71*n.val∉H71 ∧
      (squareElt H71 complexConj71 conj_normalizes_H71 n).val=(complexConj71*n.val)^2 ∧
      squareElt H71 complexConj71 conj_normalizes_H71 n∈actionKernel H71 VQ71 ∧
      l (evalFun c (squareElt H71 complexConj71 conj_normalizes_H71 n))=1 ∧
      l (evalFun d (squareElt H71 complexConj71 conj_normalizes_H71 n))=0 := by
  obtain ⟨n,hn,hv,hk,hc',hd'⟩ := same_sign_inert_square_select H71 complexConj71 conj_order_two
    conj_normalizes_H71 c d H71_full_image (class_independence_of_not_span c d hc) hd s hs hcpar hdpar l hl heig
  exact ⟨n,hn,genuine_inert_outside n,hv,hk,hc',hd'⟩
end
#print axioms H71_card
#print axioms H71_no_line
#print axioms H71_scalar
#print axioms H71_full_image
#print axioms actual_same_sign_square
end GPT62Morning
