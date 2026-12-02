import ActualK71ThreeTorsionEigenBasis
/-! Finish actual mod-3 signed residual representation at E2605:
for the TRUE absolute-rational Galois complex conjugation, the plus
and minus sign eigenspaces each have exactly 3 points and are exactly
1-dimensional over F3. Explicit basis and signed coordinate formula.
This is the precise local finite/singular rank-one linear-algebra
part of GZK descent, but not any of the missing reciprocity. -/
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

private theorem smul_twice_zero (x:VQ71) (h:(x+x)=0) : x=0 := by
  have ht:(2:F) • x=0 := by simpa only [two_smul] using h
  exact (smul_eq_zero.mp ht).resolve_left (by decide)

/-- Exact Galois sign eigenspace coordinate characterization for
actual 3-torsion of E2605 over Qbar at K=-71, no extra assumptions. -/
theorem true_E2605_K71_exact_conjugation_eigenlines :
  ∃ (a b:VQ71), a≠0 ∧ b≠0 ∧ tau a=a ∧ tau b=-b ∧
   (∀ P:VQ71, tau P=P ↔ ∃ s:F,P=s • a) ∧
   (∀ P:VQ71, tau P=-P ↔ ∃ t:F,P=t • b) := by
  obtain ⟨v,ha,hb,_,hspan⟩ := true_E2605_K71_exact_plus_minus_eigenbasis
  refine ⟨wPlus v,wMinus v,ha,hb,plus_eigen v,minus_eigen v,?_,?_⟩
  · intro P
    constructor
    · intro hp
      obtain ⟨s,t,hst⟩ := hspan P
      have he : s • wPlus v - t • wMinus v =
          s • wPlus v + t • wMinus v := by
        have hh := hp
        rw [hst] at hh
        simpa [map_add,map_smul,plus_eigen,minus_eigen,
          smul_neg,sub_eq_add_neg] using hh
      have htw : t • wMinus v=0 := by
        apply smul_twice_zero
        calc
          (t • wMinus v)+(t • wMinus v) =
            (s • wPlus v+t • wMinus v)-
              (s • wPlus v-t • wMinus v) := by abel
          _ = 0 := by rw [he]; simp
      have ht : t=0 := (smul_eq_zero.mp htw).resolve_right hb
      refine ⟨s,?_⟩
      simpa [ht] using hst
    · rintro ⟨s,rfl⟩
      rw [map_smul,plus_eigen]
  · intro P
    constructor
    · intro hp
      obtain ⟨s,t,hst⟩ := hspan P
      have he : s • wPlus v - t • wMinus v =
          -(s • wPlus v+t • wMinus v) := by
        have hh := hp
        rw [hst] at hh
        simpa [map_add,map_smul,plus_eigen,minus_eigen,
          smul_neg,sub_eq_add_neg] using hh
      have hsw : s • wPlus v=0 := by
        apply smul_twice_zero
        calc
          (s • wPlus v)+(s • wPlus v) =
             (s • wPlus v-t • wMinus v)+
              (s • wPlus v+t • wMinus v) := by abel
          _ = 0 := by rw [he]; simp
      have hs : s=0 := (smul_eq_zero.mp hsw).resolve_right ha
      refine ⟨t,?_⟩
      simpa [hs] using hst
    · rintro ⟨t,rfl⟩
      rw [map_smul,minus_eigen,smul_neg]

#print axioms true_E2605_K71_exact_conjugation_eigenlines
end
end GPT6HardGZKEigenspace
