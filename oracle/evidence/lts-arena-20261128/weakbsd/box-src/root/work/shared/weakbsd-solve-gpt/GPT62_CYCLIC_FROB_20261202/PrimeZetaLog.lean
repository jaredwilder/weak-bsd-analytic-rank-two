import IdealEulerBox
/-! Unconditional prime-ideal logarithmic estimates for every number
field, using actual Dedekind zeta rather than a postulated Euler product. -/
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem scalar_log_bound (x:ℝ) (hx:0 ≤ x) (hhalf:x ≤ 1/2) :
    x ≤ Real.log (1-x)⁻¹ ∧ Real.log (1-x)⁻¹ ≤ x+2*x^2 := by
  have hp:0 < 1-x := by linarith
  constructor
  · rw [Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hp]
  · have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    apply hh.trans
    have he : (1-x)⁻¹-1=x+x^2/(1-x) := by
      field_simp [hp.ne']
      <;> ring
    rw [he]
    have hq : x^2/(1-x) ≤ 2*x^2 := (div_le_iff₀ hp).mpr (by
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)])
    linarith
theorem pw_sq_bound {s:ℝ} (hs:1 ≤ s) (p:P K) : pw K s p ^ 2 ≤ pw K 2 p := by
  have hbase : 1 ≤ (absNorm p.asIdeal:ℝ) := by exact_mod_cast (prime_norm_ge_two K p).trans' (by decide : 1≤2)
  unfold pw
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hbase (by norm_num; linarith)

theorem iz_positive {s:ℝ} (hs:1 < s) : 0 < iz K s :=
  (iw_summable K hs).tsum_pos (iw_nonneg K s)
    (⟨1,one_ne_zero⟩:J K) (iw_pos K s _)
theorem finite_euler_positive {s:ℝ} (hs:1 ≤ s) (S:Finset (P K)) :
    0 < eulerFinite K s S := by
  unfold eulerFinite
  apply Finset.prod_pos
  intro p hp
  exact inv_pos.mpr (sub_pos.mpr (pw_lt_one K hs p.val))

theorem log_eulerFinite {s:ℝ} (hs:1 ≤ s) (S:Finset (P K)) :
    Real.log (eulerFinite K s S) =
      ∑ p∈S,Real.log (1-pw K s p)⁻¹ := by
  unfold eulerFinite
  rw [Real.log_prod (fun p _ => (inv_pos.mpr (sub_pos.mpr (pw_lt_one K hs p.val))).ne')]
  exact (Finset.sum_attach S (fun p:P K => Real.log (1-pw K s p)⁻¹))

theorem finite_log_lower {s:ℝ} (hs:1 < s) (S:Finset (P K)) :
    ∑ p∈S,pw K s p ≤ Real.log (iz K s) := by
  have hh := Real.log_le_log (finite_euler_positive K hs.le S) (finite_euler_le_zeta K hs S)
  rw [log_eulerFinite K hs.le S] at hh
  exact (Finset.sum_le_sum (fun p _ => (scalar_log_bound _ (pw_nonneg K s p) (pw_le_half K hs.le p)).1)).trans hh

theorem prime_log_lower {s:ℝ} (hs:1 < s) : ps K s ≤ Real.log (iz K s) :=
  (pw_summable K hs).tsum_le_of_sum_le (finite_log_lower K hs)

theorem log_euler_upper {s:ℝ} (hs:1 < s) (S:Finset (P K)) :
    Real.log (eulerFinite K s S) ≤ ps K s+2*ps K 2 := by
  rw [log_eulerFinite K hs.le S]
  calc
    _ ≤ ∑ p∈S,(pw K s p+2*pw K 2 p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hh := (scalar_log_bound _ (pw_nonneg K s p) (pw_le_half K hs.le p)).2
      linarith [pw_sq_bound K hs.le p]
    _ = (∑ p∈S,pw K s p)+2*(∑ p∈S,pw K 2 p) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by
      have h1 := (pw_summable K hs).sum_le_tsum S (fun p _ => pw_nonneg K s p)
      have h2 := (pw_summable K (by norm_num : (1:ℝ)<2)).sum_le_tsum S (fun p _ => pw_nonneg K 2 p)
      change (∑ p∈S,pw K s p) ≤ ps K s at h1
      change (∑ p∈S,pw K 2 p) ≤ ps K 2 at h2
      linarith

theorem prime_log_upper {s:ℝ} (hs:1 < s) :
    Real.log (iz K s) ≤ ps K s+2*ps K 2 := by
  apply (Real.log_le_iff_le_exp (iz_positive K hs)).mpr
  apply zeta_le_of_euler_bound K hs
  intro S
  exact (Real.log_le_iff_le_exp (finite_euler_positive K hs.le S)).mp (log_euler_upper K hs S)

#print axioms prime_log_lower
#print axioms prime_log_upper
end
end GPT62Cyclic
