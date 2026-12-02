import ClaudeE34FareyVector
import Mathlib
namespace E34ManinCertificate
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem weighted_vector_pointwise (v:Vertex) :
  weightedFareyVector v = twistVector v := by
  have h := true_Farey136_twist_vector
  have hmem : v ∈ List.finRange 48 := List.mem_finRange v
  have hv := (List.all_eq_true.mp h) v hmem
  simpa only [decide_eq_true_eq] using hv

private theorem list_farey_sum_eq_count (M:Vertex→ℤ) (l:List FareyEdge):
 ((l.map (fun e=>M e.idx)).sum) =
   ∑ v:Vertex, ((l.countP (fun e=>e.idx=v):ℤ))*M v := by
 induction l with
 | nil => simp
 | cons e t ih =>
   simp only [List.map_cons,List.sum_cons,List.countP_cons]
   simp_rw [Nat.cast_add,add_mul]
   rw [Finset.sum_add_distrib,← ih]
   have h : (∑ v:Vertex, ((if decide (e.idx=v) = true then 1 else 0 : ℕ):ℤ)*M v) = M e.idx := by
     simp
   rw [h]
   abel

private theorem fullFarey_sum_eq_weighted_vector (M:Vertex→ℤ) :
  actualFareyTwistSum M = ∑ v:Vertex, weightedFareyVector v * M v := by
 unfold actualFareyTwistSum
 calc
   (∑ a:Fin 136, quadraticCharacter136 a.val *
     -((FareyPath a).map (fun e=> M e.idx)).sum) =
   (∑ a:Fin 136, ∑ v:Vertex, (-quadraticCharacter136 a.val *
     ((FareyPath a).countP (fun e=>e.idx=v):ℤ))*M v) := by
       apply Finset.sum_congr rfl
       intro a ha
       rw [list_farey_sum_eq_count]
       rw [←Finset.sum_neg_distrib]
       rw [Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro v hv
       ring
   _ = (∑ v:Vertex, (∑ a:Fin 136,
       -quadraticCharacter136 a.val *
          ((FareyPath a).countP (fun e=>e.idx=v):ℤ)) * M v) := by
       rw [Finset.sum_comm]
       apply Finset.sum_congr rfl
       intro v hv
       rw [Finset.sum_mul]
   _ = ∑ v:Vertex, weightedFareyVector v * M v := by
       apply Finset.sum_congr rfl
       intro v hv
       unfold weightedFareyVector
       rw [←Finset.sum_neg_distrib]
       congr 1
       apply Finset.sum_congr rfl
       intro a ha
       ring

/-- FINITE MANIN HOMOLOGY: actual determinant1 336-edge Farey path
from infinity to each cusp a/136, quadratic χ_136-weighted over all
a, annihilates *every* integer-valued modular symbol assignment
obeying genuine SL2Z S/U laws. No artificial symbol relations.

This is not yet a theorem about the real elliptic curve E34's central
L-value (need analytic period isomorphism E32 and Birch twist).
-/
theorem true_E34_actual_quadratic_character_Farey_period_cancellation
 (M:Vertex→ℤ) (h:FullManinRelations M):
 actualFareyTwistSum M=0 := by
 rw [fullFarey_sum_eq_weighted_vector]
 simp_rw [weighted_vector_pointwise]
 exact exact_34_twist_period_for_all_modular_symbols M h

#print axioms true_E34_actual_quadratic_character_Farey_period_cancellation
end E34ManinCertificate
