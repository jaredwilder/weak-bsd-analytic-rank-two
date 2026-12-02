import FearlessUniversalCloseV3
import UniversalComplexHeatPositive
/-! Quantitative nonvanishing via eventual positivity. -/
namespace FearlessTailMomentDominance
open MeasureTheory Set Filter Real
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def H (F : ℝ → ℝ) (j : ℕ) :=
  ∫ t in Ioi (1:ℝ), Real.log t ^ j * F t

theorem lower_bound (F : ℝ → ℝ) (T : ℝ) (hT : 1 < T)
    (hpos : ∀ t > T, 0 ≤ F t)
    (hI : ∀ j : ℕ, IntegrableOn (fun t => Real.log t ^ j * F t) (Ioi 1))
    (j : ℕ) :
    (Real.log T)^j * (2^j * (∫ t in Ioc (T^2) (T^2+1), F t) -
      (∫ t in Ioc (1:ℝ) T, |F t|)) ≤ H F j := by
  let A := Ioc (1:ℝ) T
  let D := Ioi T
  let K := Ioc (T^2) (T^2+1)
  let f := fun t => Real.log t ^ j * F t
  have hK : K ⊆ D := by
    intro t ht
    have ht' : T^2 < t := ht.1
    have hTT : T < T^2 := by nlinarith
    exact hTT.trans ht'
  have hD : D ⊆ Ioi (1:ℝ) := Ioi_subset_Ioi hT.le
  have hA : A ⊆ Ioi (1:ℝ) := Ioc_subset_Ioi_self
  have hfA : IntegrableOn F A := by simpa using (hI 0).mono_set hA
  have hfK : IntegrableOn F K := by simpa using (hI 0).mono_set (hK.trans hD)
  have hlo : -(Real.log T)^j * (∫ t in A, |F t|) ≤ ∫ t in A, f t := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hfA.abs.const_mul _) ((hI j).mono_set hA) measurableSet_Ioc
    intro t ht
    have ht1 : 1 < t := ht.1
    have htT : t ≤ T := ht.2
    have hlog : Real.log t ≤ Real.log T := Real.log_le_log (by linarith) htT
    have hpow := pow_le_pow_left₀ (Real.log_nonneg ht1.le) hlog j
    have hp : 0 ≤ Real.log t^j := pow_nonneg (Real.log_nonneg ht1.le) _
    calc
      _ = -(Real.log T^j * |F t|) := by ring
      _ ≤ -(Real.log t^j * |F t|) := neg_le_neg (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
      _ ≤ f t := by
        unfold f
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le _) hp
  have hhi : (2*Real.log T)^j * (∫ t in K, F t) ≤ ∫ t in K, f t := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hfK.const_mul _) ((hI j).mono_set (hK.trans hD)) measurableSet_Ioc
    intro t ht
    have htT : T < t := hK ht
    have ht2 : T^2 ≤ t := ht.1.le
    have hlog := Real.log_le_log (sq_pos_of_pos (show 0<T by linarith)) ht2
    rw [Real.log_pow] at hlog
    norm_num at hlog
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity [Real.log_pos hT]) hlog j) (hpos t htT)
  have hDK : (∫ t in K, f t) ≤ ∫ t in D, f t := by
    apply setIntegral_mono_set ((hI j).mono_set hD)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htT : T<t := ht
      exact mul_nonneg (pow_nonneg (Real.log_nonneg (hT.le.trans htT.le)) _) (hpos t htT)
    · exact Eventually.of_forall hK
  have hsplit : H F j = (∫ t in A, f t) + ∫ t in D, f t := by
    unfold H
    change (∫ t in Ioi (1:ℝ), f t) = _
    rw [← Ioc_union_Ioi_eq_Ioi hT.le]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi ((hI j).mono_set hA) ((hI j).mono_set hD)
  rw [hsplit]
  rw [mul_pow] at hhi
  change _ ≤ (∫ t in A, f t) + ∫ t in D, f t
  linarith

#print axioms lower_bound
end FearlessTailMomentDominance
