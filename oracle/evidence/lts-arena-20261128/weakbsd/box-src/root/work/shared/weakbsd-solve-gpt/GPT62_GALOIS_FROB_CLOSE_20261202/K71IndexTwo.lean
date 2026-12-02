import AffineCoreFinite
import K71RationalFiniteLevel
/-! True index-two structure of the quadratic absolute Galois subgroup:
all rational automorphisms either fix sqrt(-71), or have its negative,
and the outside coset is represented by any chosen outside element. -/
namespace GPT62GeneralFrob
open GPT62Morning CrossCloseKrull
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71

private theorem gQ71_sq (k:GQ71) : k w71 * k w71 = (-71:L71) := by
  rw [←map_mul,w71_sq]
  norm_num
  exact map_ofNat _ _

private theorem gQ71_eq_or_neg (k:GQ71) : k w71 = w71 ∨ k w71 = -w71 := by
  have hw := w71_sq
  have hk := gQ71_sq k
  have hm : (k w71-w71)*(k w71+w71)=0 := by
    calc
      _ = k w71 * k w71 - w71*w71 := by ring
      _ = 0 := by rw [hk,hw,sub_self]
  rcases mul_eq_zero.mp hm with hm|hm
  · exact Or.inl (sub_eq_zero.mp hm)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hm)

private theorem fixing_w71_iff_H71 (k:GQ71) : k∈H71 ↔ k w71=w71 := by
  change k ∈ (H71 : Set GQ71) ↔ k w71 = w71
  rw [H71_stabilizer]
  exact MulAction.mem_stabilizer_iff

private theorem outside_neg_w71 (k:GQ71) (hk:k∉H71) : k w71 = -w71 := by
  rcases gQ71_eq_or_neg k with h|h
  · exact (hk ((fixing_w71_iff_H71 k).mpr h)).elim
  · exact h

/-- Genuine and explicit index-two coset cover needed by the normal-core
construction. Nothing about primes or Chebotarev is assumed. -/
theorem H71_outside_coset_covers (g:GQ71) (hg:g∉H71) :
  ∀ k:GQ71,k∈H71 ∨ k*g⁻¹∈H71 := by
  intro k
  by_cases hk:k∈H71
  · exact Or.inl hk
  · right
    apply (fixing_w71_iff_H71 _).mpr
    have hgw := outside_neg_w71 g hg
    have hkw := outside_neg_w71 k hk
    have hgi : g⁻¹ w71 = -w71 := by
      apply g.injective
      change g (g⁻¹ w71)=g (-w71)
      change g (g.symm w71)=g (-w71)
      rw [g.apply_symm_apply,map_neg,hgw,neg_neg]
    change k (g⁻¹ w71) = w71
    rw [hgi,map_neg,hkw,neg_neg]

#print axioms H71_outside_coset_covers
end
end GPT62GeneralFrob
