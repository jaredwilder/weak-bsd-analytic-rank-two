import E34GenuineComplexManin
import ClaudeE34FareyClose
import Mathlib
/-!
Direct conductor-136 Farey period theorem for ACTUAL complex-valued modular
symbols, extending the Claude certificate which only had M:Vertex→ℤ.
Unlike an integrality reduction, this is valid for period integrals M:Vertex→ℂ.

The 336 determinant-one Farey edges, χ136 character, P1(32) quotient,
and integer 40-row Manin certificate are EXACT CLAUDE artifacts.
The solely remaining analytic bridge to L(E34,1)=0 is to show the
original level32 modular-form period map satisfies these S/U laws
and that Birch's twisted Mellin-period formula identifies this weighted
Farey sum with the actual E34 Hasse-Weil central L-value.
-/
namespace E34ComplexPeriod
open E34ManinCertificate
set_option maxHeartbeats 1500000
noncomputable section
variable {A:Type*} [AddCommGroup A]

noncomputable def actualComplexFareyTwistSum (M:Vertex→A) : A :=
 ∑ a:Fin 136, quadraticCharacter136 a.val •
    (-((FareyPath a).map (fun e=>M e.idx)).sum)

private theorem weighted_vector_pointwise (v:Vertex) :
  weightedFareyVector v = twistVector v := by
  have h := true_Farey136_twist_vector
  have hmem : v ∈ List.finRange 48 := List.mem_finRange v
  have hv := (List.all_eq_true.mp h) v hmem
  simpa only [decide_eq_true_eq] using hv

private theorem generic_list_farey_sum_eq_count (M:Vertex→A) (l:List FareyEdge):
 ((l.map (fun e=>M e.idx)).sum) =
   ∑ v:Vertex, ((l.countP (fun e=>e.idx=v):ℤ)) • M v := by
 induction l with
 | nil => simp
 | cons e t ih =>
   simp only [List.map_cons,List.sum_cons,List.countP_cons]
   simp_rw [Nat.cast_add,add_zsmul]
   rw [Finset.sum_add_distrib,←ih]
   have h : (∑v:Vertex, ((if decide (e.idx=v) = true then 1 else 0 : ℕ):ℤ) • M v) = M e.idx := by
      simp
   rw [h]
   abel

private theorem fullFarey_sum_eq_weighted_vector (M:Vertex→A) :
  actualComplexFareyTwistSum M = weightedSymbol weightedFareyVector M := by
 unfold actualComplexFareyTwistSum weightedSymbol
 calc
   (∑ a:Fin 136, quadraticCharacter136 a.val •
     -((FareyPath a).map (fun e=>M e.idx)).sum) =
   (∑ a:Fin 136, ∑ v:Vertex, (-quadraticCharacter136 a.val *
     ((FareyPath a).countP (fun e=>e.idx=v):ℤ)) • M v) := by
       apply Finset.sum_congr rfl
       intro a ha
       rw [generic_list_farey_sum_eq_count]
       rw [←Finset.sum_neg_distrib]
       rw [Finset.smul_sum]
       apply Finset.sum_congr rfl
       intro v hv
       simp only [zsmul_neg,neg_zsmul,mul_zsmul]
   _ = (∑ v:Vertex, (∑ a:Fin 136,
       -quadraticCharacter136 a.val *
          ((FareyPath a).countP (fun e=>e.idx=v):ℤ)) • M v) := by
       rw [Finset.sum_comm]
       apply Finset.sum_congr rfl
       intro v hv
       rw [Finset.sum_smul]
   _ = ∑ v:Vertex, weightedFareyVector v • M v := by
       apply Finset.sum_congr rfl
       intro v hv
       unfold weightedFareyVector
       rw [←Finset.sum_neg_distrib]
       congr 1
       apply Finset.sum_congr rfl
       intro a ha
       ring

/-- Direct EXACT vanishing of the REAL conductor136 weighted Farey
period for ANY COMPLEX period assignment satisfying the actual
level32 S and U modular symbol relations. No false restriction to
integer periods, no modularity axioms, no floating-point data. -/
theorem true_E34_conductor136_actual_complex_Farey_vanish
 (M:Vertex→A)
 (hS:∀v:Vertex,M v+M (Sidx v)=0)
 (hU:∀v:Vertex,M v+M (Uidx v)+M (U2idx v)=0) :
 actualComplexFareyTwistSum M=0 := by
 rw [fullFarey_sum_eq_weighted_vector]
 unfold weightedSymbol
 simp_rw [weighted_vector_pointwise]
 exact true_complex_actual_level32_S_U_zero M hS hU

#print axioms true_E34_conductor136_actual_complex_Farey_vanish
end
end E34ComplexPeriod
