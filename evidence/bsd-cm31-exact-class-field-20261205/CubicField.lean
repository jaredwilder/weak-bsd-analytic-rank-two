import ActualClass
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
/-! Irreducibility and distinctness of the three exact CM class roots. -/
namespace BSDClass
open BSDCM Polynomial
noncomputable section
set_option maxHeartbeats 8000000
def Pq : ℚ[X] := P31.map (algebraMap ℤ ℚ)
theorem P31_mod2 : P31.map (Int.castRingHom (ZMod 2)) = X^3+X^2+1 := by
  unfold P31
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C]
  have h1 : (Int.castRingHom (ZMod 2)) (39491307:ℤ)=1 := by decide +kernel
  have h2 : (Int.castRingHom (ZMod 2)) (58682638134:ℤ)=0 := by decide +kernel
  have h3 : (Int.castRingHom (ZMod 2)) (1566028350940383:ℤ)=1 := by decide +kernel
  rw [h1,h2,h3]
  simp
theorem P31_irred : Irreducible P31 := by
  apply P31_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
  rw [P31_mod2]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (X^3+X^2+1: (ZMod 2)[X]).natDegree=3 by
      apply le_antisymm
      · compute_degree
      · exact le_natDegree_of_ne_zero (show ((X^3+X^2+1 : (ZMod 2)[X]).coeff 3)≠0 by
          norm_num [coeff_add,coeff_X_pow,coeff_one])]
    decide
  · intro x
    fin_cases x
    · change ¬ (X^3+X^2+1:(ZMod 2)[X]).eval 0=0
      rw [eval_add,eval_add,eval_pow,eval_pow,eval_X,eval_one]
      decide
    · change ¬ (X^3+X^2+1:(ZMod 2)[X]).eval 1=0
      rw [eval_add,eval_add,eval_pow,eval_pow,eval_X,eval_one]
      decide
theorem Pq_irred : Irreducible Pq :=
  (P31_monic.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp P31_irred
theorem Pq_degree : Pq.natDegree=3 := by
  unfold Pq
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ),P31_degree]
theorem phi_diag (x:ℂ) : Phi x x= -(x-8000)*(x-1728)*(x+3375)^2 := by
  unfold Phi
  ring
theorem no_self_neighbor (x:ℂ) (hx:H31 x=0) : Phi x x≠0 := by
  rw [phi_diag]
  intro h
  simp only [mul_eq_zero,neg_eq_zero,pow_eq_zero_iff (by decide:(2:ℕ)≠0)] at h
  rcases h with ((h|h)|h)
  · rw [sub_eq_zero.mp h] at hx
    norm_num [H31] at hx
  · rw [sub_eq_zero.mp h] at hx
    norm_num [H31] at hx
  · have H : x= -3375 := eq_neg_of_add_eq_zero_left h
    rw [H] at hx
    norm_num [H31] at hx
theorem class_distinct : j base≠j L1 ∧ j L1≠j L2 ∧ j L2≠j base := by
  refine ⟨?_,?_,?_⟩
  · intro h
    exact no_self_neighbor _ J_H31 (h ▸ CM31_triangle.1)
  · intro h
    exact no_self_neighbor _ L1_H31 (h ▸ CM31_triangle.2.1)
  · intro h
    exact no_self_neighbor _ L2_H31 (h ▸ CM31_triangle.2.2)
theorem actual_distinct : Function.Injective (fun i:Fin 3=>j (actual i)) := by
  intro i k h
  fin_cases i <;> fin_cases k <;> try rfl
  all_goals first | change j (actual 0)=j (actual 1) at h | change j (actual 0)=j (actual 2) at h | change j (actual 1)=j (actual 0) at h | change j (actual 1)=j (actual 2) at h | change j (actual 2)=j (actual 0) at h | change j (actual 2)=j (actual 1) at h
  all_goals simp only [actual0_eq,actual1_eq,actual2_eq] at h
  all_goals exfalso
  all_goals first | exact class_distinct.1 h | exact class_distinct.1 h.symm | exact class_distinct.2.1 h | exact class_distinct.2.1 h.symm | exact class_distinct.2.2 h | exact class_distinct.2.2 h.symm
#print axioms P31_irred
#print axioms Pq_irred
#print axioms actual_distinct
end
end BSDClass
