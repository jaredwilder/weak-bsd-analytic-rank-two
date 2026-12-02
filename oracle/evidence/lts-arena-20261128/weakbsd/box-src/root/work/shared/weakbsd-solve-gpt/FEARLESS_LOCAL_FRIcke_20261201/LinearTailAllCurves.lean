import LinearCoefficient
import LinearCMFourierTail
/-! All-curve linear tail from actual Hasse coefficients. -/
namespace FearlessLinearHasse
open Real MeasureTheory Set Filter Finset
open FearlessUniversalMomentBound FearlessExplicitUniversalBound FearlessSeriesBracket
set_option maxHeartbeats 10000000
noncomputable def tail2 (r : ℝ) (N : ℕ) : ℝ :=
  2*r^N*((N:ℝ)/(1-r)+r/(1-r)^2)

theorem series_tail_two
    (a : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ 2*((k:ℝ)+1))
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (K:ℕ) :
    |(∑' k:ℕ, a k*r^(k+1)) -
        (∑ k ∈ range K,a k*r^(k+1))| ≤ tail2 r (K+1) := by
  have hn : ‖r‖ < 1 := by
    simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h0 := summable_geometric_of_lt_one hr hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at h1
  have hs : Summable (fun k:ℕ => a k*r^(k+1)) := by
    apply Summable.of_norm
    have hmajor : Summable (fun k:ℕ => 2*((k:ℝ)+1)*r^(k+1)) := by
      have hsum : Summable (fun k:ℕ => ((k:ℝ)+1)*r^k) :=
        (h1.add h0).congr (by intro k; ring)
      exact (hsum.mul_left (2*r)).congr (by intro k; rw [pow_succ];ring)
    apply hmajor.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
    exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg hr _)
  rw [← hs.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hmaj : Summable (fun k:ℕ => 2*((K+1+k:ℕ):ℝ)*r^(K+1+k)) := by
    have hsum : Summable (fun k:ℕ => ((K+1+k:ℕ):ℝ)*r^(K+1+k)) := by
      have hbase : Summable (fun k:ℕ => (k:ℝ)*r^k) := h1
      exact ((summable_nat_add_iff (K+1)).mpr hbase).congr (by intro k; rw [Nat.add_comm k (K+1)])
    exact (hsum.mul_left 2).congr (by intro k; ring)
  calc
    _ ≤ ∑'k:ℕ, ‖a (k+K)*r^(k+K+1)‖ := by
      simpa [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f:=fun k:ℕ=> a (k+K)*r^(k+K+1))
           ((summable_nat_add_iff K).mpr hs).norm
    _ ≤ ∑' k:ℕ, 2*((K+1+k:ℕ):ℝ)*r^(K+1+k) := by
      apply Summable.tsum_le_tsum
      · intro k
        rw [Real.norm_eq_abs,abs_mul,
            abs_of_nonneg (pow_nonneg hr _),
            show k+K+1=K+1+k by omega]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
        have h := ha (k+K)
        push_cast at h ⊢
        simpa [add_comm,add_left_comm,add_assoc] using h
      · exact hmaj.of_nonneg_of_le (fun _=> norm_nonneg _) (by
          intro k
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _),
              show k+K+1=K+1+k by omega]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
          have h := ha (k+K)
          push_cast at h ⊢
          simpa [add_comm,add_left_comm,add_assoc] using h)
      · exact hmaj
    _ = tail2 r (K+1) := by
      unfold tail2
      have heq (k:ℕ) : 2*((K+1+k:ℕ):ℝ)*r^(K+1+k) =
          2*(((K+1+k:ℕ):ℝ)*r^(K+1+k)) := by ring
      simp_rw [heq]
      rw [tsum_mul_left, GPT6FastHarness.shifted_geom1 r hr hr1]
      ring


theorem true_linear_fourier_tail (E:WeierstrassCurve ℚ) (c t:ℝ)
    (hc:0<c) (ht:0<t) (K:ℕ) :
    |F E c t-(∑ k ∈ range K,a E k*q c t^(k+1))| ≤ tail2 (q c t) (K+1) := by
  rw [F_eq E c t hc ht,series]
  apply series_tail_two
  · intro k
    unfold a
    simpa only [Nat.cast_add,Nat.cast_one] using all_curves_linear_coefficient E (k+1)
  · exact (Real.exp_pos _).le
  · unfold q
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))

#print axioms series_tail_two
#print axioms true_linear_fourier_tail
end FearlessLinearHasse
