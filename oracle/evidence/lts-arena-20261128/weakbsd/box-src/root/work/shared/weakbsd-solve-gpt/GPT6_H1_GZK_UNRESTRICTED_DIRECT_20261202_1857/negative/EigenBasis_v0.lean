import ConjEigen
import K71ActualSquare
import Mathlib
/-! Hard remaining local Selmer input: true E2605[3] under complex
conjugation is not just nonscalar. It admits a genuine + and - eigen
basis, with each sign line exactly one F3 dimension. This is the
residual representation required to form finite/singular local
Kolyvagin rank-one eigenspaces. No Heegner height asserted. -/
namespace GPT6HardGZKEigenspace
open GPT62Morning CrossCloseMorning CrossCloseKummerFp
open scoped BigOperators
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

abbrev F := ZMod 3
noncomputable def tau : VQ71 →ₗ[F] VQ71 :=
   DistribMulAction.toLinearMap F VQ71 complexConj71

theorem tau_sq (P:VQ71) : tau (tau P)=P := by
  change complexConj71 • (complexConj71 • P)=P
  rw [←mul_smul,conj_order_two,one_smul]

noncomputable def wPlus (v:VQ71) : VQ71 := v+tau v
noncomputable def wMinus (v:VQ71) : VQ71 := v-tau v

theorem plus_eigen (v:VQ71) : tau (wPlus v)=wPlus v := by
  simp [wPlus,tau_sq,map_add,add_comm]

theorem minus_eigen (v:VQ71) : tau (wMinus v)=-(wMinus v) := by
  simp [wMinus,tau_sq,map_sub]

theorem exists_true_plus_minus_nonzero :
  ∃ v:VQ71, wPlus v≠0 ∧ wMinus v≠0 := by
  obtain ⟨v,hp,hm⟩ := conj_nonscalar
  refine ⟨v,?_,?_⟩
  · intro h
    apply hm
    exact eq_neg_of_add_eq_zero_right h
  · intro h
    apply hp
    exact (sub_eq_zero.mp h).symm

/-- Actual 2x2 Kummer residual representation has an explicitly
constructed plus/minus pair of independent torsion eigenvectors. -/
theorem true_plus_minus_independent
  (v:VQ71) (ha:wPlus v≠0) (hb:wMinus v≠0) :
  LinearIndependent F ![wPlus v,wMinus v] := by
  apply LinearIndependent.pair_iff.mpr
  intro s t h
  have hw1 := plus_eigen v
  have hw2 := minus_eigen v
  have ht := congrArg tau h
  rw [map_add, map_smul, map_smul,hw1,hw2,map_zero] at ht
  have ht' : s • wPlus v - t • wMinus v=0 := by
    simpa [smul_neg,sub_eq_add_neg] using ht
  have h2 : (t • wMinus v)+(t • wMinus v)=0 := by
    calc
      (t • wMinus v)+(t • wMinus v) =
        (s • wPlus v +t • wMinus v) -
          (s • wPlus v -t • wMinus v) := by abel
      _ = 0 := by rw [h,ht']; simp
  have htw : t • wMinus v=0 := by
    have htw2 : (2:F) • (t • wMinus v)=0 := by
      simpa only [two_smul] using h2
    exact (smul_eq_zero.mp htw2).resolve_left (by decide)
  have t0 : t=0 := (smul_eq_zero.mp htw).resolve_right hb
  constructor
  · have hs : s • wPlus v=0 := by simpa [t0] using h
    exact (smul_eq_zero.mp hs).resolve_right ha
  · exact t0

theorem true_E2605_K71_exact_plus_minus_eigenbasis :
  ∃ v:VQ71,
    wPlus v≠0 ∧ wMinus v≠0 ∧
    LinearIndependent F ![wPlus v,wMinus v] ∧
    ∀ P:VQ71, ∃ s t:F, P=s • wPlus v+t • wMinus v := by
  obtain ⟨v,hpa,hmi⟩ := exists_true_plus_minus_nonzero
  have hLI := true_plus_minus_independent v hpa hmi
  let f:F×F→VQ71 := fun q => q.1 • wPlus v+q.2 • wMinus v
  have hf : Function.Injective f := by
    intro a b hab
    have hzero : (a.1-b.1) • wPlus v+(a.2-b.2) • wMinus v=0 := by
      change a.1 • wPlus v+a.2 • wMinus v =
         b.1 • wPlus v+b.2 • wMinus v at hab
      rw [sub_smul,sub_smul]
      calc
        (a.1 • wPlus v-b.1 • wPlus v)+
          (a.2 • wMinus v-b.2 • wMinus v) =
             (a.1 • wPlus v+a.2 • wMinus v)-
               (b.1 • wPlus v+b.2 • wMinus v) := by abel
        _ = 0 := by rw [hab]; simp
    obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp hLI _ _ hzero
    exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
  haveI : Finite VQ71 := Nat.finite_of_card_ne_zero (by rw [H71_card]; decide)
  letI : Fintype VQ71 := Fintype.ofFinite VQ71
  letI : Fintype (F×F) := Fintype.ofFinite (F×F)
  have hc : Fintype.card (F×F)=Fintype.card VQ71 := by
    have hh : Nat.card (F×F)=9 := by simp [Nat.card_prod,Nat.card_zmod]
    simpa only [Nat.card_eq_fintype_card] using hh.trans H71_card.symm
  have hs : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩).2
  refine ⟨v,hpa,hmi,hLI,?_⟩
  intro P
  obtain ⟨⟨s,t⟩,hp⟩ := hs P
  exact ⟨s,t,hp.symm⟩

#print axioms true_plus_minus_independent
#print axioms true_E2605_K71_exact_plus_minus_eigenbasis

#print axioms tau_sq
#print axioms plus_eigen
#print axioms minus_eigen
#print axioms exists_true_plus_minus_nonzero
end
end GPT6HardGZKEigenspace
