import HeegnerCosetPair
/-! Two independent classes need not have independent full vector evaluations,
but their evaluations under the SAME nonzero scalar projection do fill F3².
The essential algebraic fact is proved directly, without absolute irreducibility. -/
namespace CrossCloseMorning
abbrev F := ZMod 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem pair_submodule_full (S : Submodule F (F × F))
    (h : ∀ a b : F, a ≠ 0 ∨ b ≠ 0 →
      ∃ v ∈ S, a*v.1+b*v.2 ≠ 0) : S=⊤ := by
  obtain ⟨v,hv,hv2⟩ := h 0 1 (Or.inr one_ne_zero)
  have hv2' : v.2≠0 := by simpa using hv2
  let w : F × F := v.2⁻¹ • v
  have hw : w∈S := S.smul_mem _ hv
  have hw2 : w.2=1 := by
    change v.2⁻¹ * v.2=1
    exact inv_mul_cancel₀ hv2'
  have he : ((1,0):F×F)∈S := by
    by_contra hn
    obtain ⟨u,hu,hu'⟩ := h 1 (-w.1) (Or.inl one_ne_zero)
    have hne : u.1-u.2*w.1≠0 := by
      intro hz
      apply hu'
      linear_combination hz
    let t : F×F := u-u.2 • w
    have ht : t∈S := S.sub_mem hu (S.smul_mem _ hw)
    have ht1 : t.1≠0 := hne
    have ht2 : t.2=0 := by
      change u.2-u.2*w.2=0
      rw [hw2,mul_one,sub_self]
    have hmem := S.smul_mem t.1⁻¹ ht
    apply hn
    have hEq : t.1⁻¹ • t = ((1,0):F×F) := by
      apply Prod.ext
      · exact inv_mul_cancel₀ ht1
      · change t.1⁻¹*t.2=0
        rw [ht2,mul_zero]
    rwa [hEq] at hmem
  have hf : ((0,1):F×F)∈S := by
    have hh := S.sub_mem hw (S.smul_mem w.1 he)
    have heq : w-w.1 • ((1,0):F×F)=((0,1):F×F) := by
      apply Prod.ext
      · change w.1-w.1*1=0
        simp
      · change w.2-w.1*0=1
        simp [hw2]
    rwa [heq] at hh
  apply top_unique
  intro u _
  have hh := S.add_mem (S.smul_mem u.1 he) (S.smul_mem u.2 hf)
  have heq : u.1 • ((1,0):F×F)+u.2 • ((0,1):F×F)=u := by
    apply Prod.ext <;> simp
  rwa [heq] at hh

#print axioms pair_submodule_full
end CrossCloseMorning
