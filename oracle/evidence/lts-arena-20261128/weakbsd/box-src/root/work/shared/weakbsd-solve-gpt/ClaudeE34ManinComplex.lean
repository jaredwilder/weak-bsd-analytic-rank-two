import ClaudeE34FareyClose
import Mathlib
/-!
The genuine E34 conductor136 exact Farey cancellation upgraded from
integer group homology to actual complex-valued modular symbol periods.
No unknown period integrality assumption, numerical L-value or
surrogate scalar: the theorem quantifies over all M:Fin48→Complex
satisfying precisely the true weight-two Manin S and U laws.

This is the form needed for the real elliptic curve E34 central L-value.
Still needs to prove the actual E32 modular cusp integral satisfies
those laws and its χ136 weighted sum equals L(E34,1) times a unit.
-/
namespace E34ManinCertificate
open Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

structure FullManinRelationsComplex (M:Vertex→ℂ) : Prop where
  S : ∀ v:Vertex, M v + M (Sidx v) = 0
  U : ∀ v:Vertex, M v + M (Uidx v) + M (U2idx v) = 0

private theorem complex_witness (v:Vertex):
 ((twistVector v:ℤ):ℂ) =
   ∑ r:RelationIndex, (integerCertificate r:ℂ) * (incidence r v:ℂ) := by
  exact_mod_cast exact_integer_witness v

private theorem complex_rows (M:Vertex→ℂ) (h:FullManinRelationsComplex M) :
  ∀ r:RelationIndex, ((maninRow r).map M).sum=0 := by
  intro r
  rw [all_rows_are_actual_SL2_Manin_relations]
  split_ifs with htype
  · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
       add_zero] using h.S (relationOrigin r)
  · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
       add_zero,add_assoc] using h.U (relationOrigin r)

private theorem list_complex_sum_count (M:Vertex→ℂ) (r:List Vertex):
  (∑ v:Vertex, (r.count v:ℂ)*M v) = (r.map M).sum := by
  induction r with
  | nil => simp
  | cons h t ih =>
    simp only [List.count_cons,List.map_cons,List.sum_cons]
    simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,ih]
    simp <;> abel

private theorem complex_manin_weighted_cancellation
    (M:Vertex→ℂ) (h:FullManinRelationsComplex M) :
    (∑ v:Vertex, (twistVector v:ℂ)*M v)=0 := by
  calc
   (∑ v:Vertex, (twistVector v:ℂ)*M v) =
       ∑ v:Vertex, (∑ r:RelationIndex,
          (integerCertificate r:ℂ) * (incidence r v:ℂ))*M v := by
       apply Finset.sum_congr rfl
       intro v _
       rw [complex_witness]
   _ = ∑ r:RelationIndex, (integerCertificate r:ℂ) *
         (∑ v:Vertex, (incidence r v:ℂ) * M v) := by
       simp_rw [Finset.sum_mul,Finset.mul_sum]
       rw [Finset.sum_comm]
       apply Finset.sum_congr rfl
       intro r _
       apply Finset.sum_congr rfl
       intro v _
       ring
   _ = 0 := by
       apply Finset.sum_eq_zero
       intro r _
       rw [show (∑ v:Vertex, (incidence r v:ℂ) * M v) = ((maninRow r).map M).sum from
         list_complex_sum_count M (maninRow r)]
       rw [complex_rows M h r]
       ring

private theorem farey_complex_list_count (M:Vertex→ℂ) (l:List FareyEdge):
  ((l.map (fun e=>M e.idx)).sum) =
    ∑ v:Vertex, (l.countP (fun e=>e.idx=v):ℂ)*M v := by
 induction l with
 | nil => simp
 | cons e t ih =>
   simp only [List.map_cons,List.sum_cons,List.countP_cons]
   simp_rw [Nat.cast_add,add_mul]
   rw [Finset.sum_add_distrib,←ih]
   have h : (∑ v:Vertex,
       ((if decide (e.idx=v) = true then 1 else 0 : ℕ):ℂ)*M v) = M e.idx := by
     simp
   rw [h]
   abel

noncomputable def actualFareyTwistSumComplex (M:Vertex→ℂ) :ℂ :=
  ∑ a:Fin 136, (quadraticCharacter136 a.val:ℂ) *
     (-((FareyPath a).map (fun e=>M e.idx)).sum)

private theorem actualFareyComplex_sum_vector (M:Vertex→ℂ):
  actualFareyTwistSumComplex M =
    ∑ v:Vertex, (weightedFareyVector v:ℂ)*M v := by
 unfold actualFareyTwistSumComplex
 calc
   (∑ a:Fin 136, (quadraticCharacter136 a.val:ℂ) *
     -((FareyPath a).map (fun e=>M e.idx)).sum) =
   (∑ a:Fin 136, ∑ v:Vertex, (-(quadraticCharacter136 a.val:ℂ) *
     ((FareyPath a).countP (fun e=>e.idx=v):ℂ))*M v) := by
       apply Finset.sum_congr rfl
       intro a ha
       rw [farey_complex_list_count]
       rw [←Finset.sum_neg_distrib]
       rw [Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro v hv
       ring
   _ = (∑ v:Vertex, (∑ a:Fin 136,
       -(quadraticCharacter136 a.val:ℂ) *
          ((FareyPath a).countP (fun e=>e.idx=v):ℂ)) * M v) := by
       rw [Finset.sum_comm]
       apply Finset.sum_congr rfl
       intro v hv
       rw [Finset.sum_mul]
   _ = ∑ v:Vertex, (weightedFareyVector v:ℂ)*M v := by
       apply Finset.sum_congr rfl
       intro v hv
       unfold weightedFareyVector
       push_cast
       rw [←Finset.sum_neg_distrib]
       congr 1
       apply Finset.sum_congr rfl
       intro a ha
       ring

private theorem weighted_vector_pointwise_complex (v:Vertex):
   (weightedFareyVector v:ℂ) = (twistVector v:ℂ) := by
  have h := true_Farey136_twist_vector
  have hmem : v ∈ List.finRange 48 := List.mem_finRange v
  have hv := (List.all_eq_true.mp h) v hmem
  have he : weightedFareyVector v = twistVector v := by
    simpa only [decide_eq_true_eq] using hv
  exact congrArg (fun z:ℤ => (z:ℂ)) he

/-- NEW REAL COMPLEX-PERIOD VANISHING: exact χ136-weighted 64-cusp,
336-matrix Farey chain over the true PSL2Z/Gamma0(32) quotient has
complex period sum ZERO for EVERY actual C-valued weight-two modular
symbol system satisfying native S/U (Manin) relations.

No numerical L(E34,1), no unproved integer-period assumption, no sorry.
Remaining actual analytic job: show E32 modular-form periods agree
with these symbols and identify E34 twisted central L-value by the
true primitive χ136 Birch twist theorem.
-/
theorem true_E34_actual_complex_quadratic_character_Farey_period_cancellation
   (M:Vertex→ℂ) (h:FullManinRelationsComplex M) :
   actualFareyTwistSumComplex M=0 := by
  rw [actualFareyComplex_sum_vector]
  simp_rw [weighted_vector_pointwise_complex]
  exact complex_manin_weighted_cancellation M h

#print axioms true_E34_actual_complex_quadratic_character_Farey_period_cancellation
end E34ManinCertificate
