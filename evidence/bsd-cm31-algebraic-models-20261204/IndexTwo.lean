import CuspMap
import WeierstrassODE
/-! Exact index-two lattice decomposition for genuine Eisenstein sums. -/
namespace BSDCM
open Complex PeriodPair Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 8000000
def double (L:PeriodPair) : PeriodPair where
  ω₁ := 2*L.ω₁
  ω₂ := L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have H := (LinearIndependent.pair_iff.mp L.indep) (2*a) b (by
      change ((2*a:ℝ):ℂ)*L.ω₁+(b:ℂ)*L.ω₂=0
      change (a:ℂ)*(2*L.ω₁)+(b:ℂ)*L.ω₂=0 at h
      push_cast
      linear_combination h)
    exact ⟨by linarith [H.1],H.2⟩
def parityFun : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ
  | .inl (a,b) => (2*a,b)
  | .inr (a,b) => (2*a-1,b)
def parityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  Equiv.ofBijective parityFun (by
    constructor
    · intro a q h
      rcases a with ⟨a,b⟩|⟨a,b⟩ <;> rcases q with ⟨c,d⟩|⟨c,d⟩ <;>
        simp [parityFun,Prod.mk.injEq] at h ⊢ <;> omega
    · rintro ⟨a,b⟩
      rcases Int.emod_two_eq_zero_or_one a with h|h
      · exact ⟨Sum.inl (a/2,b),by simp [parityFun]; omega⟩
      · exact ⟨Sum.inr ((a+1)/2,b),by simp [parityFun]; omega⟩)
def latticeSplit (L:PeriodPair) : (double L).lattice ⊕ (double L).lattice ≃ L.lattice :=
  ((Equiv.sumCongr (double L).latticeEquivProd.toEquiv (double L).latticeEquivProd.toEquiv).trans
    parityEquiv).trans L.latticeEquivProd.symm.toEquiv
theorem split_even (L:PeriodPair) (l:(double L).lattice) :
    (latticeSplit L (.inl l):ℂ)=(l:ℂ) := by
  let p := (double L).latticeEquivProd l
  have H := (double L).latticeEquiv_symm_apply p
  simp only [p,LinearEquiv.symm_apply_apply] at H
  change _ = (p.1:ℂ)*(2*L.ω₁)+(p.2:ℂ)*L.ω₂ at H
  change ((L.latticeEquivProd.symm (2*p.1,p.2):L.lattice):ℂ)=_
  rw [L.latticeEquiv_symm_apply,H]
  push_cast
  ring
theorem split_odd (L:PeriodPair) (l:(double L).lattice) :
    (latticeSplit L (.inr l):ℂ)=(l:ℂ)-L.ω₁ := by
  let p := (double L).latticeEquivProd l
  have H := (double L).latticeEquiv_symm_apply p
  simp only [p,LinearEquiv.symm_apply_apply] at H
  change _ = (p.1:ℂ)*(2*L.ω₁)+(p.2:ℂ)*L.ω₂ at H
  change ((L.latticeEquivProd.symm (2*p.1-1,p.2):L.lattice):ℂ)=_
  rw [L.latticeEquiv_symm_apply,H]
  push_cast
  ring
theorem G_split (L:PeriodPair) (n:ℕ) (hn:2<n) :
    L.G n=(double L).G n+(double L).sumInvPow L.ω₁ n := by
  let f : L.lattice → ℂ := fun l=>((l:ℂ)^n)⁻¹
  let g : (double L).lattice ⊕ (double L).lattice → ℂ := f ∘ latticeSplit L
  have hs : Summable (g ∘ Sum.inl) := by
    apply ((double L).hasSum_sumInvPow 0 hn).summable.congr
    intro l
    simp [g,f,split_even]
  have ht : Summable (g ∘ Sum.inr) := by
    apply ((double L).hasSum_sumInvPow L.ω₁ hn).summable.congr
    intro l
    simp [g,f,split_odd]
  change (∑' l:L.lattice,f l)=_
  rw [←(latticeSplit L).tsum_eq f]
  change (∑' l,g l)=_
  rw [Summable.tsum_sum hs ht]
  congr 1
  · exact tsum_congr fun l=>by simp [g,f,PeriodPair.G,split_even]
  · exact tsum_congr fun l=>by simp [g,f,PeriodPair.sumInvPow,split_odd]
#print axioms G_split
end
end BSDCM
