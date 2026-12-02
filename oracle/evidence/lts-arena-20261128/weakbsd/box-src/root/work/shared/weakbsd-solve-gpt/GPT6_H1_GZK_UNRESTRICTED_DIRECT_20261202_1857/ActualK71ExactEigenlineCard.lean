import ActualK71ExactEigenlines
/-! Native actual K=-71 elliptic mod3 Galois eigenspace CARDINALS.
Both rational and anti-rational complex-conjugation eigenlines of
the genuine E2605[3] consist of exactly THREE points. This discharges
a precise local linear-algebra dimension condition; reciprocity and
Euler-system derivative classes remain unproved. -/
namespace GPT6HardGZKEigenspace
open GPT62Morning CrossCloseMorning CrossCloseKummerFp
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem true_E2605_K71_both_signed_local_residual_spaces_card_three :
  Nat.card {P:VQ71 // tau P=P}=3 ∧
  Nat.card {P:VQ71 // tau P=-P}=3 := by
  obtain ⟨a,b,ha,hb,hap,hbm,hplus,hminus⟩ :=
    true_E2605_K71_exact_conjugation_eigenlines
  constructor
  · let f:F→{P:VQ71 // tau P=P} := fun s =>
      ⟨s • a,by rw [map_smul,hap]⟩
    have hf : Function.Injective f := by
      intro s t h
      have he : s • a = t • a := congrArg Subtype.val h
      have hz : (s-t) • a=0 := by rw [sub_smul,he,sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right ha)
    have hs : Function.Surjective f := by
      intro P
      obtain ⟨s,hs⟩ := (hplus P.val).mp P.property
      exact ⟨s,Subtype.ext hs.symm⟩
    have he := Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
    exact he.symm.trans (Nat.card_zmod 3)
  · let f:F→{P:VQ71 // tau P=-P} := fun t =>
      ⟨t • b,by rw [map_smul,hbm,smul_neg]⟩
    have hf : Function.Injective f := by
      intro s t h
      have he : s • b = t • b := congrArg Subtype.val h
      have hz : (s-t) • b=0 := by rw [sub_smul,he,sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hb)
    have hs : Function.Surjective f := by
      intro P
      obtain ⟨t,ht⟩ := (hminus P.val).mp P.property
      exact ⟨t,Subtype.ext ht.symm⟩
    have he := Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
    exact he.symm.trans (Nat.card_zmod 3)

#print axioms true_E2605_K71_both_signed_local_residual_spaces_card_three
end
end GPT6HardGZKEigenspace
