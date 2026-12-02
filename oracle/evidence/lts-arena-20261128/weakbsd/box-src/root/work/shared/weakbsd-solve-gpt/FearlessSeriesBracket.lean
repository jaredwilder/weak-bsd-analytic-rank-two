import FearlessGeometricMoments
namespace FearlessSeriesBracket
open Real MeasureTheory Set Filter Finset
set_option maxHeartbeats 10000000

noncomputable def q (c t:ℝ) := Real.exp (-(c*t))
noncomputable def series (a:ℕ→ℝ) (c t:ℝ) := ∑' k:ℕ,a k*q c t^(k+1)
noncomputable def pos (a:ℕ→ℝ) (c:ℝ) (K:ℕ) (t:ℝ) :=
  ∑ k∈range K,max (a k) 0*q c t^(k+1)
noncomputable def neg (a:ℕ→ℝ) (c:ℝ) (K:ℕ) (t:ℝ) :=
  ∑ k∈range K,max (-a k) 0*q c t^(k+1)
noncomputable def tail (r:ℝ) (N:ℕ) :=
  r^N*((N:ℝ)^2/(1-r)+2*N*r/(1-r)^2+r*(1+r)/(1-r)^3)

theorem summable_series (a:ℕ→ℝ) (ha:∀ k,|a k|≤((k:ℝ)+1)^2) {r:ℝ} (hr:0≤r) (hr1:r<1) :
    Summable (fun k:ℕ => a k*r^(k+1)) := by
  apply Summable.of_norm
  have hs := (FearlessOddFamily.sum_sq_geom r hr hr1).mul_left r
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _),pow_succ]
  calc
    _ ≤ ((k:ℝ)+1)^2*(r^k*r) := mul_le_mul_of_nonneg_right (ha k) (by positivity)
    _ = _ := by ring

theorem series_tail (a:ℕ→ℝ) (ha:∀ k,|a k|≤((k:ℝ)+1)^2) {r:ℝ} (hr:0≤r) (hr1:r<1) (K:ℕ) :
    |(∑' k:ℕ,a k*r^(k+1))-(∑ k∈range K,a k*r^(k+1))| ≤ tail r (K+1) := by
  have hs := summable_series a ha hr hr1
  rw [← hs.sum_add_tsum_nat_add K,add_sub_cancel_left]
  have hmaj : Summable (fun k:ℕ => ((K+1+k:ℕ):ℝ)^2*r^(K+1+k)) := by
    have h := (summable_nat_add_iff (K+1)).mpr ((FearlessOddFamily.sum_sq_geom r hr hr1).mul_left r)
    -- alternatively shift the summable sequence n² r^n directly
    have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
    exact ((summable_nat_add_iff (K+1)).mpr h2).congr (fun k => by rw [Nat.add_comm k (K+1)])
  calc
    _ ≤ ∑' k:ℕ, ‖a (k+K)*r^(k+K+1)‖ := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=fun k:ℕ => a (k+K)*r^(k+K+1)) ((summable_nat_add_iff K).mpr hs).norm
    _ ≤ ∑' k:ℕ, ((K+1+k:ℕ):ℝ)^2*r^(K+1+k) := by
      apply Summable.tsum_le_tsum
      · intro k
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _),show k+K+1=K+1+k by omega]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h := ha (k+K)
        push_cast at h ⊢
        simpa [add_comm,add_left_comm,add_assoc] using h
      · exact hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _),show k+K+1=K+1+k by omega]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h := ha (k+K)
          push_cast at h ⊢
          simpa [add_comm,add_left_comm,add_assoc] using h)
      · exact hmaj
    _ = tail r (K+1) := FearlessGeometricMoments.shifted_geom2 r hr hr1 (K+1)

theorem pos_antitone (a:ℕ→ℝ) (c:ℝ) (hc:0≤c) (K:ℕ) : Antitone (pos a c K) := by
  intro t u htu
  unfold pos
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_left htu hc)

theorem neg_antitone (a:ℕ→ℝ) (c:ℝ) (hc:0≤c) (K:ℕ) : Antitone (neg a c K) :=
  pos_antitone (fun k => -a k) c hc K

theorem prefix_split (a:ℕ→ℝ) (c t:ℝ) (K:ℕ) :
    (∑ k∈range K,a k*q c t^(k+1))=pos a c K t-neg a c K t := by
  unfold pos neg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  by_cases h:0≤a k
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_mul,sub_zero]
  · rw [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
    ring

theorem bracket (a:ℕ→ℝ) (ha:∀ k,|a k|≤((k:ℝ)+1)^2) (c:ℝ) (hc:0<c)
    (K:ℕ) (l t u:ℝ) (hl:0<l) (hlt:l≤t) (htu:t≤u)
    (B:ℝ) (hB:tail (q c t) (K+1)≤B) :
    pos a c K u-neg a c K l-B ≤ series a c t ∧
      series a c t ≤ pos a c K l-neg a c K u+B := by
  have ht:0<t := hl.trans_le hlt
  have hr:0≤q c t := (Real.exp_pos _).le
  have hr1:q c t<1 := by
    unfold q
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  have h := (series_tail a ha hr hr1 K).trans hB
  rw [prefix_split] at h
  change |series a c t-(pos a c K t-neg a c K t)|≤B at h
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  have hp := pos_antitone a c hc.le K
  have hn := neg_antitone a c hc.le K
  constructor <;> linarith [hp hlt,hp htu,hn hlt,hn htu]

#print axioms series_tail
#print axioms bracket
end FearlessSeriesBracket
