import CMAnnihilator
/-! An explicit degree-thirteen monic integer annihilator of the true CM source values. -/
namespace BSDCM
open Polynomial
noncomputable section
set_option maxHeartbeats 8000000
def P31 : ℤ[X] := X^3+C 39491307*X^2-C 58682638134*X+C 1566028350940383
def P23 : ℤ[X] := X^3+C 3491750*X^2-C 5151296875*X+C 12771880859375
def P15 : ℤ[X] := X^2-C 52250000*X+C 12167000000
def Pcm : ℤ[X] := (X-C 16581375)*(X-C 287496)*(X-C 8000)*(X-C 1728)*(X+C 3375)*P15*P23*P31
theorem P31_monic : P31.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3
  · unfold P31; compute_degree
  · unfold P31; norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
theorem P23_monic : P23.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3
  · unfold P23; compute_degree
  · unfold P23; norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
theorem P15_monic : P15.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 2
  · unfold P15; compute_degree
  · unfold P15; norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
theorem Pcm_monic : Pcm.Monic := by
  unfold Pcm
  exact (((((((monic_X_sub_C 16581375).mul (monic_X_sub_C 287496)).mul
    (monic_X_sub_C 8000)).mul (monic_X_sub_C 1728)).mul
    (monic_X_add_C 3375)).mul P15_monic).mul P23_monic).mul P31_monic
theorem aeval_Pcm (x:ℂ) : aeval x Pcm =
    (x-16581375)*(x-287496)*(x-8000)*(x-1728)*(x+3375)*H15 x*H23 x*H31 x := by
  unfold Pcm P15 P23 P31 H15 H23 H31
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat]
theorem annihilator_reduced (x:ℂ) (h:annihilator x=0) :
    aeval x Pcm=0 := by
  rw [aeval_Pcm]
  unfold annihilator at h
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),
    pow_eq_zero_iff (by decide : (5:ℕ)≠0),pow_eq_zero_iff (by decide : (12:ℕ)≠0)] at h ⊢
  exact h
theorem actual_CM_integral (i:Fin 3) : IsIntegral ℤ (j (actual i)) := by
  refine ⟨Pcm,Pcm_monic,?_⟩
  exact annihilator_reduced _ (actual_annihilator i)
#print axioms Pcm_monic
#print axioms actual_CM_integral
end
end BSDCM
namespace BSDCM
open Polynomial
theorem P31_degree : P31.natDegree=3 := by
  apply le_antisymm
  · unfold P31; compute_degree
  · exact le_natDegree_of_ne_zero (show P31.coeff 3≠0 by unfold P31; norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C])
theorem P23_degree : P23.natDegree=3 := by
  apply le_antisymm
  · unfold P23; compute_degree
  · exact le_natDegree_of_ne_zero (show P23.coeff 3≠0 by unfold P23; norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C])
theorem P15_degree : P15.natDegree=2 := by
  apply le_antisymm
  · unfold P15; compute_degree
  · exact le_natDegree_of_ne_zero (show P15.coeff 2≠0 by unfold P15; norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C])
theorem Pcm_degree : Pcm.natDegree=13 := by
  unfold Pcm
  rw [natDegree_mul (by exact (((((((monic_X_sub_C 16581375).mul (monic_X_sub_C 287496)).mul (monic_X_sub_C 8000)).mul (monic_X_sub_C 1728)).mul (monic_X_add_C 3375)).mul P15_monic).mul P23_monic).ne_zero) P31_monic.ne_zero,P31_degree]
  rw [natDegree_mul (by exact ((((((monic_X_sub_C 16581375).mul (monic_X_sub_C 287496)).mul (monic_X_sub_C 8000)).mul (monic_X_sub_C 1728)).mul (monic_X_add_C 3375)).mul P15_monic).ne_zero) P23_monic.ne_zero,P23_degree]
  rw [natDegree_mul (by exact (((((monic_X_sub_C 16581375).mul (monic_X_sub_C 287496)).mul (monic_X_sub_C 8000)).mul (monic_X_sub_C 1728)).mul (monic_X_add_C 3375)).ne_zero) P15_monic.ne_zero,P15_degree]
  rw [natDegree_mul (by exact ((((monic_X_sub_C 16581375).mul (monic_X_sub_C 287496)).mul (monic_X_sub_C 8000)).mul (monic_X_sub_C 1728)).ne_zero) (monic_X_add_C 3375).ne_zero]
  rw [natDegree_mul (by exact (((monic_X_sub_C 16581375).mul (monic_X_sub_C 287496)).mul (monic_X_sub_C 8000)).ne_zero) (monic_X_sub_C 1728).ne_zero]
  rw [natDegree_mul (by exact ((monic_X_sub_C 16581375).mul (monic_X_sub_C 287496)).ne_zero) (monic_X_sub_C 8000).ne_zero]
  rw [natDegree_mul (monic_X_sub_C 16581375).ne_zero (monic_X_sub_C 287496).ne_zero]
  change (X-C (16581375:ℤ)).natDegree+(X-C (287496:ℤ)).natDegree+(X-C (8000:ℤ)).natDegree+(X-C (1728:ℤ)).natDegree+(X+C (3375:ℤ)).natDegree+2+3+3=13
  rw [natDegree_X_sub_C,natDegree_X_sub_C,natDegree_X_sub_C,natDegree_X_sub_C,natDegree_X_add_C]
#print axioms Pcm_degree
end BSDCM
