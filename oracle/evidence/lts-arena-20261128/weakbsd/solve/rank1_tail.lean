

/-- envelope: |a k| w_k ≤ (4/c²) e^{-c}^(k+1) when |a k| ≤ (k+1)^2, w_k = ∫_(1,∞) log t e^{-c(k+1)t}. -/
theorem w1_env (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2) (k : ℕ) :
    |a k| * (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
      ≤ (4 / c ^ 2) * Real.exp (-c) ^ (k + 1) := by
  have hb : 0 < c * ((k : ℝ) + 1) := by positivity
  have hw := logexp_weight_le (c * (k + 1)) hb
  have hw0 : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hpow : Real.exp (-c) ^ (k + 1) = Real.exp (-(c * (k + 1))) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hpow]
  have hk1 : (1 : ℝ) ≤ k + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  calc |a k| * (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
      ≤ ((k : ℝ) + 1) ^ 2 * (4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 2) :=
        mul_le_mul (ha k) hw hw0 (by positivity)
    _ = (4 / c ^ 2) * Real.exp (-(c * (k + 1))) := by field_simp

/-- THE RANK-ONE ANALYTIC CLOSE FROM THE T_n CERTIFICATE, any self-dual ε = -1 weight-2 pair whose real kernel is a
    q-series Σ a_k e^{-c(k+1)t} on (1,∞) with |a_k| ≤ k+1: a head lower bound lo on Σ_{k<K} a_k w_k and a tail bound
    T < lo (w_k = ∫_(1,∞) log t e^{-c(k+1)t}) give analytic order EXACTLY 1 at s = 1. This is certify_T.py, in the kernel. -/
theorem rank_one_of_T_cert (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0))
    (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)))
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K,
      a k * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ M, ∑ n ∈ Finset.range M,
      |a (n + K)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hgeo : Summable (fun k : ℕ => (4 / c ^ 2) * Real.exp (-c) ^ (k + 1)) := by
    have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have := (summable_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left (4 / c ^ 2 * Real.exp (-c))
    refine this.congr fun k => ?_
    ring
  have habs : Summable (fun k => |a k| * w k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (hw0 k)) (fun k => w1_env a c hc ha k) hgeo
  have hs : Summable (fun k => a k * w k) := by
    refine Summable.of_norm ?_
    refine habs.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 k)]
  -- the per-term functions and the swap
  set f : ℕ → ℝ → ℝ := fun k t => a k * (Real.log t * Real.exp (-(c * (k + 1) * t))) with hfdef
  have hi : ∀ k, IntegrableOn (f k) (Ioi 1) := fun k =>
    (logexp_integrable (c * (k + 1)) (by positivity)).const_mul (a k)
  have hnorm : ∀ k, ∫ t in Ioi (1 : ℝ), ‖f k t‖ = |a k| * w k := by
    intro k
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hfdef, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (Real.log_nonneg (le_of_lt ht)), abs_of_pos (Real.exp_pos _)]
  have hsn : Summable fun k => ∫ t in Ioi (1 : ℝ), ‖f k t‖ := by
    simp_rw [hnorm]; exact habs
  have hswap := logmoment_swap f hi hsn
  have hint1 : ∫ t in Ioi (1 : ℝ), Real.log t * F t = ∑' k, a k * w k := by
    have e1 : ∫ t in Ioi (1 : ℝ), Real.log t * F t = ∫ t in Ioi (1 : ℝ), ∑' k, f k t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [hfdef]
      rw [hser t ht, ← tsum_mul_left]
      congr 1; funext k; ring
    rw [e1, hswap]
    congr 1; funext k
    simp only [hfdef]
    rw [integral_const_mul]
  have hpos : 0 < ∫ t in Ioi (1 : ℝ), Real.log t * F t := by
    rw [hint1]
    exact tsum_pos_of_head_and_tail a w hw0 hs K lo T hhead (fun M => by
      refine le_trans (le_of_eq ?_) (htail M)
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hwdef]) hlt
  refine selfdual_order_one_of_logint P hfg h0 hg hk he F hF ?_
  rw [logmoment_half F hFE hint]
  positivity

#print axioms rank_one_of_T_cert
