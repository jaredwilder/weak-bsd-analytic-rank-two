import ExactField
/-! The exact six-dimensional source field and the three-dimensional real subfield. -/
namespace BSDClass
open BSDCM Polynomial IntermediateField
noncomputable section
set_option maxHeartbeats 8000000
abbrev F := IntermediateField.adjoin ℚ {x}
theorem F_degree : Module.finrank ℚ F=3 := by
  have hI : IsIntegral ℚ x := CM31_j_algebraic.isIntegral
  rw [IntermediateField.adjoin.finrank hI]
  have h : minpoly ℚ (j (actual 0))=Pq := actual_minpoly 0
  rw [actual0_eq] at h
  change (minpoly ℚ (j base)).natDegree=3
  rw [h,Pq_degree]
theorem F_real (a:ℂ) (ha:a∈F) : BSDReal.cj a=a := by
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha =>
    have h : a=x := Set.mem_singleton_iff.mp ha
    rw [h]
    change BSDReal.cj (j base)=j base
    rw [J_eq]
    exact Complex.conj_ofReal _
  | algebraMap a => simp [BSDReal.cj]
  | add a b ha hb h1 h2 => rw [map_add,h1,h2]
  | inv a ha h1 => rw [map_inv₀,h1]
  | mul a b ha hb h1 h2 => rw [map_mul,h1,h2]
theorem D_not_mem : BSDReal.D∉F := by
  intro h
  have H := F_real _ h
  rw [BSDReal.D_conj] at H
  have hn : BSDReal.D≠0 := by intro hz; have hh:=BSDReal.D_sq; rw [hz] at hh; norm_num at hh
  exact hn (by linear_combination -H/2)
def PD : F[X] := X^2+C 31
theorem PD_monic : PD.Monic := by
  unfold PD
  apply monic_of_natDegree_le_of_coeff_eq_one 2
  · compute_degree
  · norm_num [coeff_add,coeff_X_pow,coeff_C]
theorem PD_degree : PD.natDegree=2 := by
  apply le_antisymm
  · unfold PD; compute_degree
  · exact le_natDegree_of_ne_zero (show PD.coeff 2≠0 by unfold PD; norm_num [coeff_add,coeff_X_pow,coeff_C])
theorem PD_irred : Irreducible PD := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [PD_degree]; decide
  · intro a ha
    have H : a^2+31=0 := by
      change eval a PD=0 at ha
      unfold PD at ha
      rw [eval_add,eval_pow,eval_X,eval_C] at ha
      exact ha
    have hh := congrArg (algebraMap F ℂ) H
    simp only [map_add,map_pow,map_ofNat,map_zero] at hh
    change (a:ℂ)^2+31=0 at hh
    have he : (a:ℂ)^2=BSDReal.D^2 := by rw [BSDReal.D_sq]; linear_combination hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact D_not_mem (h ▸ a.property)
    · apply D_not_mem
      have hh := F.neg_mem a.property
      rw [h,neg_neg] at hh
      exact hh
theorem PD_eval : aeval BSDReal.D PD=0 := by
  unfold PD
  simp only [map_add,map_pow,aeval_X,aeval_C,map_ofNat]
  rw [BSDReal.D_sq]
  norm_num
theorem D_degree : Module.finrank F ↥(IntermediateField.adjoin F {BSDReal.D})=2 := by
  have hI : IsIntegral F BSDReal.D := ⟨PD,PD_monic,PD_eval⟩
  rw [IntermediateField.adjoin.finrank hI,←minpoly.eq_of_irreducible_of_monic PD_irred PD_eval PD_monic,PD_degree]
theorem FieldCM_degree : Module.finrank ℚ FieldCM=6 := by
  have H := Module.finrank_mul_finrank ℚ F ↥(IntermediateField.adjoin F {BSDReal.D})
  rw [F_degree,D_degree] at H
  have he : (IntermediateField.adjoin F {BSDReal.D}).restrictScalars ℚ = FieldCM :=
    IntermediateField.adjoin_simple_adjoin_simple ℚ x BSDReal.D
  have H' : Module.finrank ℚ ↥((IntermediateField.adjoin F {BSDReal.D}).restrictScalars ℚ)=6 := H.symm
  rw [he] at H'
  exact H'
#print axioms D_not_mem
#print axioms PD_irred
#print axioms FieldCM_degree
end
end BSDClass
