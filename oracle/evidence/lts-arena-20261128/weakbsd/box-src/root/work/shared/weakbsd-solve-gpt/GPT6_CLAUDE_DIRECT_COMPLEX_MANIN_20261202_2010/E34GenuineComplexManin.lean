import ClaudeE34ManinActions
import Mathlib
/-! Lift Claude's true integer Farey-Manin cancellation to any complex
modular SYMBOL periods, where the actual integral \int f dz takes values.
No integer-valued period or numerical integrality assumption. Uses
Claude's exact certified 40-row integer nullhomology witness, and
actual S,U projective-level32 relations verified independently.
It is not the analytic Birch/Mellin-period link. -/
namespace E34ComplexPeriod
open E34ManinCertificate
set_option maxHeartbeats 1500000
noncomputable section

variable {A:Type*} [AddCommGroup A]

def weightedSymbol (w:Vertex→ℤ) (M:Vertex→A) : A :=
  ∑ v:Vertex, (w v) • M v

def rowSymbol (r:RelationIndex) (M:Vertex→A) : A :=
  ((maninRow r).map M).sum

private theorem weighted_list_count (M:Vertex→A) (r:List Vertex) :
  (∑ v:Vertex, ((r.count v:ℕ):ℤ) • M v) = (r.map M).sum := by
  induction r with
  | nil => simp
  | cons h t ih =>
      simp only [List.count_cons, List.map_cons,List.sum_cons]
      simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      simp_rw [add_zsmul]
      rw [Finset.sum_add_distrib,ih]
      simp <;> abel

theorem true_complex_coefficient_40_row_cancellation
 (M:Vertex→A) (h:∀r:RelationIndex,rowSymbol r M=0) :
 weightedSymbol twistVector M=0 := by
  unfold weightedSymbol
  calc
   (∑v:Vertex,(twistVector v) • M v) =
      ∑ v:Vertex, (∑r:RelationIndex, integerCertificate r * incidence r v) • M v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [exact_integer_witness]
   _ = ∑ r:RelationIndex,(integerCertificate r) • (rowSymbol r M) := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        change (∑v:Vertex, (integerCertificate r * incidence r v) • M v) =
          integerCertificate r • rowSymbol r M
        simp_rw [mul_zsmul]
        rw [←Finset.smul_sum]
        congr 1
        exact weighted_list_count M (maninRow r)
   _ = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      rw [h r]
      simp

theorem true_complex_actual_level32_S_U_zero
 (M:Vertex→A)
 (hS:∀v:Vertex,M v+M (Sidx v)=0)
 (hU:∀v:Vertex,M v+M (Uidx v)+M (U2idx v)=0) :
 weightedSymbol twistVector M=0 := by
  apply true_complex_coefficient_40_row_cancellation M
  intro r
  unfold rowSymbol
  rw [all_rows_are_actual_SL2_Manin_relations]
  split_ifs with htype
  · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
       add_zero] using hS (relationOrigin r)
  · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
       add_zero,add_assoc] using hU (relationOrigin r)

#print axioms true_complex_actual_level32_S_U_zero
end
end E34ComplexPeriod
