import LinearCMCoeffBound
import FearlessSeriesBracket
/-!
SOLVE campaign: exact linear-geometric tail for actual E2605 heat,
replacing old n² majorant with new kernel-certified |a_n| ≤ 6n.
This permits <~60000 rather than 100000 exact coefficient checks.
No numerical rounding assumptions and no GZK.
-/
namespace GPT6FastHarness
open Real MeasureTheory Set Filter Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem shifted_geom1 (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (N : ℕ) :
    (∑' k : ℕ, ((N+k:ℕ):ℝ)*r^(N+k)) =
       r^N*((N:ℝ)/(1-r)+r/(1-r)^2) := by
  have hn : ‖r‖ < 1 := by
    simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h0 := summable_geometric_of_lt_one hr hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at h1
  have hterm (k:ℕ) : ((N+k:ℕ):ℝ)*r^(N+k) =
      r^N*((N:ℝ)*r^k + (k:ℝ)*r^k) := by
    push_cast; rw [pow_add]; ring
  simp_rw [hterm]
  rw [tsum_mul_left,(h0.mul_left (N:ℝ)).tsum_add h1,
      tsum_mul_left, tsum_geometric_of_lt_one hr hr1,
      FearlessGeometricMoments.geom1 r hr hr1]
  ring

noncomputable def linearTail (r : ℝ) (N : ℕ) : ℝ :=
  6*r^N*((N:ℝ)/(1-r)+r/(1-r)^2)

theorem series_tail_of_linear_coefficients
    (a : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ 6*((k:ℝ)+1))
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (K:ℕ) :
    |(∑' k:ℕ, a k*r^(k+1)) -
        (∑ k ∈ range K,a k*r^(k+1))| ≤ linearTail r (K+1) := by
  have hn : ‖r‖ < 1 := by
    simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h0 := summable_geometric_of_lt_one hr hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at h1
  have hs : Summable (fun k:ℕ => a k*r^(k+1)) := by
    apply Summable.of_norm
    have hmajor : Summable (fun k:ℕ => 6*((k:ℝ)+1)*r^(k+1)) := by
      have hsum : Summable (fun k:ℕ => ((k:ℝ)+1)*r^k) :=
        (h1.add h0).congr (by intro k; ring)
      exact (hsum.mul_left (6*r)).congr (by intro k; rw [pow_succ];ring)
    apply hmajor.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
    exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg hr _)
  rw [← hs.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hmaj : Summable (fun k:ℕ => 6*((K+1+k:ℕ):ℝ)*r^(K+1+k)) := by
    have hsum : Summable (fun k:ℕ => ((K+1+k:ℕ):ℝ)*r^(K+1+k)) := by
      have hbase : Summable (fun k:ℕ => (k:ℝ)*r^k) := h1
      exact ((summable_nat_add_iff (K+1)).mpr hbase).congr (by intro k; rw [Nat.add_comm k (K+1)])
    exact (hsum.mul_left 6).congr (by intro k; ring)
  calc
    _ ≤ ∑'k:ℕ, ‖a (k+K)*r^(k+K+1)‖ := by
      simpa [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f:=fun k:ℕ=> a (k+K)*r^(k+K+1))
           ((summable_nat_add_iff K).mpr hs).norm
    _ ≤ ∑' k:ℕ, 6*((K+1+k:ℕ):ℝ)*r^(K+1+k) := by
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
    _ = linearTail r (K+1) := by
      unfold linearTail
      have heq (k:ℕ) : 6*((K+1+k:ℕ):ℝ)*r^(K+1+k) =
          6*(((K+1+k:ℕ):ℝ)*r^(K+1+k)) := by ring
      simp_rw [heq]
      rw [tsum_mul_left, shifted_geom1 r hr hr1]
      ring

theorem true_E2605_linear_fourier_tail
    (c t : ℝ) (hc : 0 < c) (ht : 0 < t) (K : ℕ) :
    |FearlessSeriesBracket.series
         (fun k:ℕ => ((FearlessSquarefreeAnalytic.W 2605).LFunction (k+1):ℝ))
         c t -
      (∑ k ∈ range K,
         ((FearlessSquarefreeAnalytic.W 2605).LFunction (k+1):ℝ) *
         (FearlessSeriesBracket.q c t)^(k+1))|
      ≤ linearTail (FearlessSeriesBracket.q c t) (K+1) := by
  have ha (k:ℕ) :
      |((FearlessSquarefreeAnalytic.W 2605).LFunction (k+1):ℝ)| ≤
        6*((k:ℝ)+1) := by
    have hh := actual_E2605_LFunction_linear_bound (k+1) (by omega)
    exact_mod_cast hh
  have hr0 : 0 ≤ FearlessSeriesBracket.q c t := (Real.exp_pos _).le
  have hr1 : FearlessSeriesBracket.q c t < 1 := by
    unfold FearlessSeriesBracket.q
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  unfold FearlessSeriesBracket.series
  exact series_tail_of_linear_coefficients _ ha _ hr0 hr1 K

#print axioms shifted_geom1
#print axioms series_tail_of_linear_coefficients
#print axioms true_E2605_linear_fourier_tail
end GPT6FastHarness
