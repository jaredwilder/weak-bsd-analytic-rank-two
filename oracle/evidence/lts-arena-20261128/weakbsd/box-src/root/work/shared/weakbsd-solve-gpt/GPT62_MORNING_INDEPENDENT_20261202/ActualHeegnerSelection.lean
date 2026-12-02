import IndependentProjection
/-! Genuine finite-level selection of independent projected cohomology classes. -/
namespace GPT62Morning
open groupCohomology CrossCloseSah CrossCloseOdd CrossCloseHeegner31
open CrossCloseKummerFp CrossCloseElliptic GPT62NullHeegner CrossCloseKrull CrossCloseFiniteLevel
set_option maxHeartbeats 10000000
noncomputable section
section General
open WeierstrassCurve WeierstrassCurve.Affine
variable {k L : Type} [Field k] [CharZero k] [Field L] [CharZero L]
  [Algebra k L] [IsGalois k L] [Algebra.IsIntegral k L]
  [DecidableEq k] [DecidableEq L] [IsAlgClosed L]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (b:k)
abbrev Gal := L ≃ₐ[k] L
abbrev Tors := T3 (L:=L) b
theorem no_line_general (hb:b≠0) (h3:¬IsSquare (3:k))
    (P:Tors (L:=L) b) (hn:P≠0) :
    ¬∀ g:Gal (k:=k) (L:=L),g • P=P ∨ g • P= -P := by
  intro h
  apply no_stable_three_line (L:=L) b hb h3 P.val P.property (fun e => hn (Subtype.ext e))
  intro g
  rcases h g with h|h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)
theorem full_general (hb:b≠0) (h3:¬IsSquare (3:k))
    (c:C (G:=Gal (k:=k) (L:=L)) (M:=Tors (L:=L) b)) (hc:H1π _ c≠0) :
    ∀ P:Tors (L:=L) b,∃ n∈actionKernel (Gal (k:=k) (L:=L)) (Tors (L:=L) b),evalFun c n=P := by
  obtain ⟨z,hz⟩ := CrossCloseOdd.actual_scalar_minus_one (L:=L) b hb h3
  exact full_image (base_torsion_card (L:=L) b hb) (no_line_general b hb h3) z hz c hc

theorem independent_pair_actual_finite
    (hb:b≠0) (h3:¬IsSquare (3:k))
    (c d:C (G:=Gal (k:=k) (L:=L)) (M:=Tors (L:=L) b))
    (hc:H1π _ c ∉ Submodule.span (ZMod 3) ({H1π _ d}:Set _))
    (hd:H1π _ d≠0)
    (hcc:LocallyConstantMap _ _ (evalFun c)) (hdd:LocallyConstantMap _ _ (evalFun d))
    (l:Tors (L:=L) b →ₗ[ZMod 3] ZMod 3) (hl:l≠0)
    (g:Gal (k:=k) (L:=L)) (x y:ZMod 3) :
    ∃ E:IntermediateField k L,FiniteDimensional k E ∧ Normal k E ∧
      ∃ n∈actionKernel (Gal (k:=k) (L:=L)) (Tors (L:=L) b),
      ∀ q∈E.fixingSubgroup,
        n*q∈actionKernel (Gal (k:=k) (L:=L)) (Tors (L:=L) b) ∧
        l (evalFun c (g*(n*q)))=x ∧ l (evalFun d (g*(n*q)))=y := by
  obtain ⟨E,hfin,hnorm,hzero⟩ := finite_normal_level_with_residual b hb
     (evalFun c) (evalFun d) (eval_coc c) (eval_coc d) hcc hdd
  obtain ⟨n,hn,hc',hd'⟩ := independent_pair_in_any_coset c d l
     (full_general b hb h3) (class_independence_of_not_span c d hc) hd hl g x y
  refine ⟨E,hfin,hnorm,n,hn,fun q hq => ⟨Subgroup.mul_mem _ hn (hzero q hq).1,?_⟩⟩
  rw [←mul_assoc,right_coset_constant b (evalFun c) (eval_coc c) E
      (fun q hq => (hzero q hq).2.1) (g*n) q hq,
      right_coset_constant b (evalFun d) (eval_coc d) E
      (fun q hq => (hzero q hq).2.2) (g*n) q hq]
  exact ⟨hc',hd'⟩
end General
end
#print axioms full_general
#print axioms independent_pair_actual_finite
end GPT62Morning
