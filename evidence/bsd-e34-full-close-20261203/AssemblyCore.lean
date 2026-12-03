import PanelCore
open MeasureTheory Set
namespace E34Cert
open E34Moment FearlessSeriesBracket
noncomputable def J (l u : ℝ) : ℝ := ∫ t in Ioc l u, Real.log t^2*f t
theorem J_add (l m u : ℝ) (hl : 1 ≤ l) (hlm : l ≤ m) (hmu : m ≤ u) :
    J l m + J m u = J l u := by
  have hf := moment_integrable 2
  have h1 := hf.mono_set (show Ioc l m ⊆ Ioi 0 from fun t ht => by change 0 < t; linarith [ht.1])
  have h2 := hf.mono_set (show Ioc m u ⊆ Ioi 0 from fun t ht => by change 0 < t; linarith [ht.1])
  have hd : Disjoint (Ioc l m) (Ioc m u) := by
    rw [Set.disjoint_left]
    exact fun _ ha hb => not_lt_of_ge ha.2 hb.1
  unfold J
  rw [← Ioc_union_Ioc_eq_Ioc hlm hmu]
  exact (setIntegral_union hd measurableSet_Ioc h1 h2).symm
theorem lower_extend (l m u a b : ℝ) (hl : 1 ≤ l) (hlm : l ≤ m) (hmu : m ≤ u)
    (ha : a ≤ J l m) (hb : b ≤ J m u) : a+b ≤ J l u := by
  rw [← J_add l m u hl hlm hmu]
  exact add_le_add ha hb
theorem far_positive (hsmall : q C 150 ≤ (1/1000:ℝ)) (t : ℝ) (ht : 150 < t) : 0 < f t := by
  have hq := (GPT6CloseActualEuler.q_antitone C 150 t Cpos.le ht.le).trans hsmall
  rw [f_eq_series]
  exact GPT6SignedBridge.any_quadratic_bounded_real_heat_positive_for_small_q a a_bound a0 C t (Real.exp_pos _) hq
theorem tail_nonneg (hsmall : q C 150 ≤ (1/1000:ℝ)) :
    0 ≤ ∫ t in Ioi (150:ℝ), Real.log t^2*f t := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (sq_nonneg _) (far_positive hsmall t ht).le
theorem full_lower (b : ℝ) (hb : b ≤ J 1 150) (hsmall : q C 150 ≤ (1/1000:ℝ)) :
    b ≤ ∫ t in Ioi (1:ℝ), Real.log t^2*f t := by
  have hf := moment_integrable 2
  have h1 := hf.mono_set (show Ioc (1:ℝ) 150 ⊆ Ioi 0 from fun t ht => by change 0 < t; linarith [ht.1])
  have h2 := hf.mono_set (show Ioi (150:ℝ) ⊆ Ioi 0 from fun t ht => by change 0 < t; linarith [show 150<t from ht])
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 150),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
  change b ≤ J 1 150 + _
  linarith [tail_nonneg hsmall]
#print axioms J_add
#print axioms lower_extend
#print axioms far_positive
#print axioms full_lower
end E34Cert
