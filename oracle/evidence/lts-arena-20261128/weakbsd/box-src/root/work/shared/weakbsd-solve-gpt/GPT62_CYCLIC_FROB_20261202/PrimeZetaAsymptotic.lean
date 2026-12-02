import PrimeZetaLog
/-! All number fields have the same leading prime-ideal logarithmic
divergence, deduced from the formal Dedekind zeta residue. -/
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000
def logScale (s:ℝ) : ℝ := -Real.log (s-1)
theorem logScale_tendsto : Tendsto logScale (𝓝[>]1) atTop := by
  have h : Tendsto (fun s:ℝ => s-1) (𝓝[>]1) (𝓝[>]0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h' : Tendsto (fun s:ℝ => s) (𝓝[>]1) (𝓝 1) :=
        nhdsWithin_le_nhds
      simpa using h'.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show 1 < s from hs)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)
theorem logScale_pos_eventually : ∀ᶠ s in 𝓝[>] (1:ℝ),0 < logScale s :=
  (tendsto_atTop.mp logScale_tendsto 1).mono (fun s hs => zero_lt_one.trans_le hs)
variable (K:Type*) [Field K] [NumberField K]
theorem logZeta_minus_scale_tendsto :
    Tendsto (fun s:ℝ => Real.log (iz K s)-logScale s) (𝓝[>]1)
       (𝓝 (Real.log (dedekindZeta_residue K))) := by
  have hh := (show Tendsto Real.log (𝓝 (dedekindZeta_residue K)) (𝓝 (Real.log (dedekindZeta_residue K))) from Real.continuousAt_log (dedekindZeta_residue_ne_zero K)).comp (iw_limit K)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < s := hs
  change Real.log ((s-1)*iz K s) = Real.log (iz K s)-logScale s
  rw [Real.log_mul (sub_ne_zero.mpr hs'.ne') (iz_positive K hs').ne']
  unfold logScale
  ring
theorem logZeta_ratio_tendsto :
    Tendsto (fun s:ℝ => Real.log (iz K s)/logScale s) (𝓝[>]1) (𝓝 1) := by
  have hh := ((logZeta_minus_scale_tendsto K).div_atTop logScale_tendsto).add_const 1
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [logScale_pos_eventually] with s hs
  field_simp [hs.ne'] <;> ring
theorem prime_ratio_tendsto :
    Tendsto (fun s:ℝ => ps K s/logScale s) (𝓝[>]1) (𝓝 1) := by
  have hconst : Tendsto (fun s:ℝ => (2*ps K 2)/logScale s) (𝓝[>]1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop logScale_tendsto
  have hlo := (logZeta_ratio_tendsto K).sub hconst
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (logZeta_ratio_tendsto K)
  · filter_upwards [self_mem_nhdsWithin,logScale_pos_eventually] with s hs hp
    change Real.log (iz K s)/logScale s-(2*ps K 2)/logScale s ≤ ps K s/logScale s
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith [prime_log_upper K (show 1 < s from hs)]) hp.le
  · filter_upwards [self_mem_nhdsWithin,logScale_pos_eventually] with s hs hp
    exact div_le_div_of_nonneg_right (prime_log_lower K (show 1 < s from hs)) hp.le
end
#print axioms logScale_tendsto
#print axioms prime_ratio_tendsto
end GPT62Cyclic
