import CanonicalRationalKummer
/-! Detect the exact final real/eigenfunctionality obstruction in the
rational K71 Heegner inert-square prime selector. An involution on an
F3-module has a nonzero +1 eigenfunctional iff it is not scalar -1.
This is proved rather than assumed; remaining actual arithmetic task
is to show complex conjugation is not minus identity on E2605[3]. -/
namespace CrossCloseHardParity
open GPT62Morning CrossCloseSah CrossCloseKummerFp
noncomputable section
set_option maxHeartbeats 1500000
section Generic
variable {G V:Type*} [Group G] [AddCommGroup V] [Module (ZMod 3) V]
  [DistribMulAction G V] [SMulCommClass G (ZMod 3) V]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem exists_linear_functional_detects
    (v:V) (hv:v≠0) :
    ∃ f:V→ₗ[ZMod 3] ZMod 3,f v≠0 := by
  let b:=Module.Free.chooseBasis (ZMod 3) V
  have hh : ∃ i,b.repr v i≠0 := by
    by_contra hn
    push_neg at hn
    apply hv
    apply b.repr.injective
    ext i
    simpa using hn i
  obtain ⟨i,hi⟩ := hh
  exact ⟨b.coord i,hi⟩

theorem fixed_eigenfunctional_of_not_negative
    (τ:G) (hτ:τ*τ=1)
    (hnot:∃v:V,τ • v≠ -v) :
    ∃ l:V→ₗ[ZMod 3] ZMod 3,
      l≠0 ∧ ∀v:V,l (τ • v)=l v := by
  obtain ⟨v,hv⟩:=hnot
  let w:V:=v+τ • v
  have hw: w≠0 := by
    intro he
    exact hv (eq_neg_of_add_eq_zero_right he)
  have heig : τ • w=w := by
    dsimp [w]
    rw [smul_add,←mul_smul,hτ,one_smul]
    abel
  obtain ⟨f,hf⟩:=exists_linear_functional_detects w hw
  let T:V→ₗ[ZMod 3] V:=DistribMulAction.toLinearMap (ZMod 3) V τ
  let l:V→ₗ[ZMod 3] ZMod 3:=f+f.comp T
  have hlinv (z:V):l (τ•z)=l z := by
    change f (τ•z) + f (τ•(τ•z))=f z+f (τ•z)
    rw [←mul_smul,hτ,one_smul,add_comm]
  have hlw:l w≠0 := by
    change f w+f (τ•w)≠0
    rw [heig]
    have hn:(2:ZMod 3)*f w≠0 :=
      mul_ne_zero (by decide) hf
    simpa only [two_mul] using hn
  refine ⟨l,?_,hlinv⟩
  intro hl
  have hz : l w=0 := by rw [hl]; rfl
  exact hlw hz

theorem invariant_functional_iff_not_negative
    (τ:G) (hτ:τ*τ=1) :
    (∃ l:V→ₗ[ZMod 3] ZMod 3,
      l≠0 ∧ ∀v:V,l (τ • v)=l v) ↔
      (∃ v:V,τ • v≠ -v) := by
  constructor
  · rintro ⟨l,hl,hfixed⟩
    by_contra hn
    push_neg at hn
    have hz : l=0 := by
      ext v
      have hh := hfixed v
      rw [hn v,map_neg] at hh
      have h1:l v = -(l v) := hh.symm
      have h2: (2:ZMod 3)*l v=0 := by
        have hsum : l v+l v=0 := by
          calc
            l v+l v= -l v+l v := congrArg (fun z => z+l v) h1
            _=0:=neg_add_cancel _
        simpa only [two_mul] using hsum
      exact (mul_eq_zero.mp h2).resolve_left (by decide)
    exact hl hz
  · exact fixed_eigenfunctional_of_not_negative τ hτ

#print axioms exists_linear_functional_detects
#print axioms fixed_eigenfunctional_of_not_negative
#print axioms invariant_functional_iff_not_negative
end Generic
end
end CrossCloseHardParity
