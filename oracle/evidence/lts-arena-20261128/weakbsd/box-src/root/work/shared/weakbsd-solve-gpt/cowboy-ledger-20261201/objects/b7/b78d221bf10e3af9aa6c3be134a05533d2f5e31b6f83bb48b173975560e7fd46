import Mathlib

/-- GAP′ halving, any kernel with a weight-2, ε = +1 functional equation K(1/(N t)) = N t^2 K(t):
    positivity on [1/√N, ∞) gives positivity on all of (0, ∞). Only the large-t side must be proven. -/
theorem pos_of_fe_half (K : ℝ → ℝ) (N : ℝ) (hN : 0 < N)
    (hFE : ∀ t : ℝ, 0 < t → K (1 / (N * t)) = N * t ^ 2 * K t)
    (hpos : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → 0 < K t) :
    ∀ t : ℝ, 0 < t → 0 < K t := by
  intro t ht
  by_cases h : 1 / Real.sqrt N ≤ t
  · exact hpos t h
  · push_neg at h
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    set u := 1 / (N * t) with hu
    have hu0 : 0 < u := by positivity
    have huN : 1 / Real.sqrt N ≤ u := by
      rw [hu, div_le_div_iff₀ hs (by positivity)]
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
      have : t * Real.sqrt N < 1 := by
        rw [lt_div_iff₀ hs] at h; linarith
      nlinarith
    have hKu := hpos u huN
    have hback : 1 / (N * u) = t := by
      rw [hu]; field_simp
    have := hFE u hu0
    rw [hback] at this
    rw [this]
    positivity


/-- GAP′ large-t engine, any real series: the first term beats the absolute sum of all later terms ⇒ the series
    is positive. With f n = a_{n+1} e^{-2π(n+1)y}: measured Σ_{n≥2}|a_n| e^{-2π(n-1)y0} = 0.531 < 1 at y0 = 1/√288. -/
theorem tsum_pos_of_first_dominates (f : ℕ → ℝ) (hf : Summable f)
    (hsa : Summable (fun n => |f (n + 1)|)) (hdom : ∑' n, |f (n + 1)| < f 0) :
    0 < ∑' n, f n := by
  rw [hf.tsum_eq_zero_add]
  have h1 : |∑' n, f (n + 1)| ≤ ∑' n, |f (n + 1)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun n => f (n + 1))
      (by simpa [Real.norm_eq_abs] using hsa)
  have h2 := neg_abs_le (∑' n, f (n + 1))
  linarith


/-- GAP′ in one theorem, any weight-2 ε = +1 kernel: if for every t ≥ 1/√N the kernel is a q-series whose first
    term dominates the absolute tail, the kernel is positive on all of (0, ∞). -/
theorem kernel_pos_of_dominant_qseries (K : ℝ → ℝ) (N : ℝ) (hN : 0 < N)
    (hFE : ∀ t : ℝ, 0 < t → K (1 / (N * t)) = N * t ^ 2 * K t)
    (f : ℝ → ℕ → ℝ)
    (hK : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → K t = ∑' n, f t n)
    (hf : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (f t))
    (hsa : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (fun n => |f t (n + 1)|))
    (hdom : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → ∑' n, |f t (n + 1)| < f t 0) :
    ∀ t : ℝ, 0 < t → 0 < K t :=
  pos_of_fe_half K N hN hFE (fun t ht => by
    rw [hK t ht]; exact tsum_pos_of_first_dominates (f t) (hf t ht) (hsa t ht) (hdom t ht))


open MeasureTheory Set

/-- GAP engine for L(1) ≠ 0 of ANY weighted block sum (Lam9 = Σ W9_i · mellin blkK_i): if the weighted
    kernel Σ w_i f_i is positive on (0,∞), the weighted integral at s = 1 is positive.
    (Measured: the E9 twisted kernel e^{2πy} f(iy) stays ≥ 1 on [1/√288, ∞); the FE covers (0, 1/√288].) -/
theorem weighted_integral_pos {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, IntegrableOn (f i) (Ioi 0))
    (hpos : ∀ x : ℝ, 0 < x → 0 < ∑ i ∈ S, w i * f i x) :
    0 < ∑ i ∈ S, w i * ∫ x in Ioi (0 : ℝ), f i x := by
  have hsum : ∑ i ∈ S, w i * ∫ x in Ioi (0 : ℝ), f i x = ∫ x in Ioi (0 : ℝ), ∑ i ∈ S, w i * f i x := by
    rw [integral_finset_sum S (fun i hiS => (hi i hiS).const_mul (w i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]
  have hint : IntegrableOn (fun x => ∑ i ∈ S, w i * f i x) (Ioi 0) :=
    integrable_finset_sum S (fun i hiS => (hi i hiS).const_mul (w i))
  rw [hsum]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (hpos x hx).le)) hint).mpr ?_
  have : Function.support (fun x => ∑ i ∈ S, w i * f i x) ∩ Ioi 0 = Ioi 0 := by
    ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨(hpos x h).ne', h⟩⟩
  rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top


/-- L(1) > 0 for ANY weighted block sum of a weight-2, ε = +1 kernel whose q-series first term dominates past 1/√N:
    the whole GAP′ chain (FE halving + first-term dominance + weighted integral) in one theorem. -/
theorem block_value_pos_of_dominant {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0)) (N : ℝ) (hN : 0 < N)
    (hFE : ∀ t : ℝ, 0 < t →
      (∑ i ∈ S, w i * g i (1 / (N * t))) = N * t ^ 2 * ∑ i ∈ S, w i * g i t)
    (f : ℝ → ℕ → ℝ)
    (hK : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → (∑ i ∈ S, w i * g i t) = ∑' n, f t n)
    (hf : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (f t))
    (hsa : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (fun n => |f t (n + 1)|))
    (hdom : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → ∑' n, |f t (n + 1)| < f t 0) :
    0 < ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x :=
  weighted_integral_pos S w g hi
    (kernel_pos_of_dominant_qseries (fun t => ∑ i ∈ S, w i * g i t) N hN hFE f hK hf hsa hdom)


section
open Real
theorem hdom_of_rational_cert (a : ℕ → ℝ) (c t0 rU g0 : ℝ) (hc : 0 < c) (hr : exp (-(c * t0)) ≤ rU)
    (hs : Summable (fun n : ℕ => |a n| * exp (-(c * t0)) ^ (n + 1))) (M : ℕ) (H T : ℝ)
    (hH : ∑ n ∈ Finset.range M, |a n| * rU ^ (n + 1) ≤ H)
    (hT : ∀ K, ∑ n ∈ Finset.range K, |a (n + M)| * exp (-(c * t0)) ^ (n + M + 1) ≤ T)
    (hlt : H + T < g0) :
    ∀ t, t0 ≤ t → ∑' n : ℕ, |a n| * exp (-(c * (n + 1) * t)) < g0 := by
  intro t ht
  set r := exp (-(c * t0)) with hrdef
  have h0 : 0 ≤ r := (exp_pos _).le
  have hpow : ∀ n : ℕ, exp (-(c * (n + 1) * t)) ≤ r ^ (n + 1) := by
    intro n
    rw [hrdef, ← Real.exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    have : 0 ≤ c * ((n : ℝ) + 1) := by positivity
    nlinarith
  have hle : ∀ n : ℕ, |a n| * exp (-(c * (n + 1) * t)) ≤ |a n| * r ^ (n + 1) :=
    fun n => mul_le_mul_of_nonneg_left (hpow n) (abs_nonneg _)
  have hs2 : Summable (fun n : ℕ => |a n| * exp (-(c * (n + 1) * t))) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (exp_pos _).le) hle hs
  have hhead : ∑ n ∈ Finset.range M, |a n| * r ^ (n + 1) ≤ H := by
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) hH
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr _) (abs_nonneg _)
  have hfull : ∑' n : ℕ, |a n| * r ^ (n + 1) < g0 := by
    rw [← hs.sum_add_tsum_nat_add M]
    have hs' : Summable (fun n => |a (n + M)| * r ^ (n + M + 1)) := (summable_nat_add_iff M).2 hs
    have htail : ∑' n, |a (n + M)| * r ^ (n + M + 1) ≤ T := hs'.tsum_le_of_sum_range_le hT
    linarith
  exact lt_of_le_of_lt (hs2.tsum_le_tsum hle hs) hfull


/-- THE GAP′ PIPELINE, any weighted block family: FE + q-series past 1/√N whose terms obey
    |f t (n+1)| ≤ |a n| e^{-c(n+1)t} · f t 0, plus ONE rational certificate (head at rU ≥ e^{-c/√N} + tail < 1)
    ⇒ the weighted block value is positive. Every analytic input except the certificate is structural. -/
theorem block_value_pos_of_cert {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0)) (N : ℝ) (hN : 0 < N)
    (hFE : ∀ t : ℝ, 0 < t →
      (∑ i ∈ S, w i * g i (1 / (N * t))) = N * t ^ 2 * ∑ i ∈ S, w i * g i t)
    (f : ℝ → ℕ → ℝ)
    (hK : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → (∑ i ∈ S, w i * g i t) = ∑' n, f t n)
    (hf : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (f t))
    (a : ℕ → ℝ) (c rU : ℝ) (hc : 0 < c)
    (hlead : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → 0 < f t 0)
    (hterm : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → ∀ n : ℕ,
      |f t (n + 1)| ≤ |a n| * exp (-(c * (n + 1) * t)) * f t 0)
    (hr : exp (-(c * (1 / Real.sqrt N))) ≤ rU)
    (hs : Summable (fun n : ℕ => |a n| * exp (-(c * (1 / Real.sqrt N))) ^ (n + 1))) (M : ℕ) (H T : ℝ)
    (hH : ∑ n ∈ Finset.range M, |a n| * rU ^ (n + 1) ≤ H)
    (hT : ∀ K, ∑ n ∈ Finset.range K, |a (n + M)| * exp (-(c * (1 / Real.sqrt N))) ^ (n + M + 1) ≤ T)
    (hlt : H + T < 1) :
    0 < ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x := by
  have hcert := hdom_of_rational_cert a c (1 / Real.sqrt N) rU 1 hc hr hs M H T hH hT hlt
  have hexp_s : ∀ t : ℝ, 1 / Real.sqrt N ≤ t →
      Summable (fun n : ℕ => |a n| * exp (-(c * (n + 1) * t))) := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (exp_pos _).le) (fun n => ?_) hs
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Real.exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    have : 0 ≤ c * ((n : ℝ) + 1) := by positivity
    nlinarith
  have hsa : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (fun n => |f t (n + 1)|) := by
    intro t ht
    exact Summable.of_nonneg_of_le (fun n => abs_nonneg _) (hterm t ht)
      ((hexp_s t ht).mul_right (f t 0))
  refine block_value_pos_of_dominant S w g hi N hN hFE f hK hf hsa ?_
  intro t ht
  have h1 : ∑' n, |f t (n + 1)| ≤ ∑' n : ℕ, |a n| * exp (-(c * (n + 1) * t)) * f t 0 :=
    (hsa t ht).tsum_le_tsum (hterm t ht) ((hexp_s t ht).mul_right (f t 0))
  rw [tsum_mul_right] at h1
  have h2 := hcert t ht
  have h0 := hlead t ht
  calc ∑' n, |f t (n + 1)| ≤ (∑' n : ℕ, |a n| * exp (-(c * (n + 1) * t))) * f t 0 := h1
    _ < 1 * f t 0 := mul_lt_mul_of_pos_right h2 h0
    _ = f t 0 := one_mul _

theorem tail_cert_of_linear_bound (a : ℕ → ℝ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1)
    (ha : ∀ j, |a j| ≤ j + 1) (M : ℕ) :
    ∀ K, ∑ n ∈ Finset.range K, |a (n + M)| * r ^ (n + M + 1) ≤
      r / (1 - r) ^ 2 - ∑ k ∈ Finset.range (M + 1), (k : ℝ) * r ^ k := by
  intro K
  set f : ℕ → ℝ := fun k => (k : ℝ) * r ^ k with hf
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hs : Summable f := by
    simpa [hf] using (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm)
  have htsum : ∑' k, f k = r / (1 - r) ^ 2 := by
    simpa [hf] using tsum_coe_mul_geometric_of_norm_lt_one hnorm
  have hfn : ∀ k, 0 ≤ f k := fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)
  have hsplit := hs.sum_add_tsum_nat_add (M + 1)
  have hs' : Summable (fun n => f (n + (M + 1))) := (summable_nat_add_iff (M + 1)).2 hs
  have hpart : ∑ n ∈ Finset.range K, f (n + (M + 1)) ≤ ∑' n, f (n + (M + 1)) :=
    hs'.sum_le_tsum _ (fun n _ => hfn _)
  have hterm : ∀ n, |a (n + M)| * r ^ (n + M + 1) ≤ f (n + (M + 1)) := by
    intro n
    simp only [hf]
    have e : n + (M + 1) = n + M + 1 := by omega
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
    have := ha (n + M)
    push_cast at this ⊢
    linarith
  have hle : ∑ n ∈ Finset.range K, |a (n + M)| * r ^ (n + M + 1) ≤ ∑ n ∈ Finset.range K, f (n + (M + 1)) :=
    Finset.sum_le_sum fun n _ => hterm n
  linarith


/-- COEFFICIENTS TO L(1) > 0, any weighted block family: FE + q-series past 1/√N with term ratio |a n| e^{-c(n+1)t},
    a Hasse-type bound |a j| ≤ j+1, a rate e^{-c/√N} ≤ rU < 1 and ONE head number H with
    H + rU/(1-rU)^2 - Σ_{k≤M} k rU^k < 1 ⇒ the weighted block value is positive. The tail is closed form. -/
theorem block_value_pos_of_hasse {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0)) (N : ℝ) (hN : 0 < N)
    (hFE : ∀ t : ℝ, 0 < t →
      (∑ i ∈ S, w i * g i (1 / (N * t))) = N * t ^ 2 * ∑ i ∈ S, w i * g i t)
    (f : ℝ → ℕ → ℝ)
    (hK : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → (∑ i ∈ S, w i * g i t) = ∑' n, f t n)
    (hf : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → Summable (f t))
    (a : ℕ → ℝ) (c rU : ℝ) (hc : 0 < c)
    (hlead : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → 0 < f t 0)
    (hterm : ∀ t : ℝ, 1 / Real.sqrt N ≤ t → ∀ n : ℕ,
      |f t (n + 1)| ≤ |a n| * exp (-(c * (n + 1) * t)) * f t 0)
    (ha : ∀ j, |a j| ≤ j + 1)
    (hr : exp (-(c * (1 / Real.sqrt N))) ≤ rU) (hr1 : rU < 1) (M : ℕ) (H : ℝ)
    (hH : ∑ n ∈ Finset.range M, |a n| * rU ^ (n + 1) ≤ H)
    (hlt : H + (rU / (1 - rU) ^ 2 - ∑ k ∈ Finset.range (M + 1), (k : ℝ) * rU ^ k) < 1) :
    0 < ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x := by
  set r := exp (-(c * (1 / Real.sqrt N))) with hrdef
  have h0 : 0 ≤ r := (exp_pos _).le
  have hr1' : r < 1 := lt_of_le_of_lt hr hr1
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hr1'
  have hgeo : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm)
  have hs : Summable (fun n : ℕ => |a n| * r ^ (n + 1)) := by
    have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) :=
      (summable_nat_add_iff 1).2 hgeo
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg h0 _)) (fun n => ?_) h2
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
    have := ha n; push_cast; linarith
  -- tail at r bounded by closed form at r, which is ≤ closed form at rU via monotonicity of the tail sum
  have hT : ∀ K, ∑ n ∈ Finset.range K, |a (n + M)| * r ^ (n + M + 1) ≤
      rU / (1 - rU) ^ 2 - ∑ k ∈ Finset.range (M + 1), (k : ℝ) * rU ^ k := by
    intro K
    have hU0 : 0 ≤ rU := le_trans h0 hr
    have base := tail_cert_of_linear_bound a rU hU0 hr1 ha M K
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) base
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr _) (abs_nonneg _)
  exact block_value_pos_of_cert S w g hi N hN hFE f hK hf a c rU hc hlead hterm hr hs M H _ hH hT hlt

#print axioms block_value_pos_of_hasse
end
