import Mathlib

/-! LCPar1 (615217b5, cowboy ride volley 3): THE ROOT NUMBER IS (-1)^(order of vanishing).
If Λ(s) = N^(s/2) (2π)^(-s) Γ(s) L(s) on Re s > 0 and Λ(2 - s) = w Λ(s), and L vanishes to order exactly `a` at
s = 1, then w = (-1)^a. With the library's theorem "order of vanishing = rank" this is the parity statement
w = (-1)^rank for every elliptic curve over ℚ. -/

namespace FullBSDQ.LCPar

open Filter Topology

theorem root_number_eq_neg_one_pow (L Λ : ℂ → ℂ) (hL : AnalyticAt ℂ L 1) (N : ℕ) (hN : 0 < N)
    (hΛL : ∀ s : ℂ, 0 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s)
    (w : ℂ) (hfe : ∀ s : ℂ, Λ (2 - s) = w * Λ s) (a : ℕ) (ha : analyticOrderAt L 1 = a) :
    w = (-1) ^ a := by
  obtain ⟨g, hg, hg0, hfg⟩ := hL.analyticOrderAt_eq_natCast.mp ha
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  -- the nonvanishing continuous factor
  set H : ℂ → ℂ := fun z => (N : ℂ) ^ (z / 2) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * g z with hHdef
  have c1 : Continuous (fun z : ℂ => (N : ℂ) ^ (z / 2)) :=
    Continuous.const_cpow (continuous_id.div_const 2) (Or.inl hN0)
  have c2 : Continuous (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) :=
    Continuous.const_cpow continuous_neg (Or.inl h2pi)
  have cΓ : ContinuousAt Complex.Gamma 1 := Complex.differentiableAt_Gamma_one.continuousAt
  have hH : ContinuousAt H 1 := ((c1.continuousAt.mul c2.continuousAt).mul cΓ).mul hg.continuousAt
  have hH1 : H 1 ≠ 0 := by
    simp only [hHdef]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hg0
    · rw [Complex.cpow_def_of_ne_zero hN0]; exact Complex.exp_ne_zero _
    · rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
    · rw [Complex.Gamma_one]; exact one_ne_zero
  -- Λ z = (z - 1)^a * H z near 1
  have hre : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))
  have hev1 : ∀ᶠ z : ℂ in 𝓝 1, Λ z = (z - 1) ^ a * H z := by
    filter_upwards [hfg, hre] with z hz hzre
    rw [hΛL z hzre, hz, smul_eq_mul]
    simp only [hHdef]
    ring
  have ht : Tendsto (fun z : ℂ => 2 - z) (𝓝 1) (𝓝 1) := by
    have hc : Continuous fun z : ℂ => (2 : ℂ) - z := continuous_const.sub continuous_id
    have h : Tendsto (fun z : ℂ => (2 : ℂ) - z) (𝓝 1) (𝓝 ((2 : ℂ) - 1)) := hc.tendsto 1
    have e : (2 : ℂ) - 1 = 1 := by norm_num
    rwa [e] at h
  have hev2 : ∀ᶠ z : ℂ in 𝓝 1, Λ (2 - z) = (2 - z - 1) ^ a * H (2 - z) := ht.eventually hev1
  have hrel : ∀ᶠ z : ℂ in 𝓝 1, z ≠ 1 → (-1) ^ a * H (2 - z) - w * H z = 0 := by
    filter_upwards [hev1, hev2] with z h1 h2 hz
    have h := hfe z
    rw [h2, h1] at h
    have hz' : (z - 1) ^ a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    have e : (2 - z - 1) ^ a = (-1) ^ a * (z - 1) ^ a := by
      rw [← mul_pow]
      congr 1
      ring
    rw [e] at h
    apply mul_left_cancel₀ hz'
    linear_combination h
  -- pass to the limit z → 1
  have hcont : ContinuousAt (fun z : ℂ => (-1) ^ a * H (2 - z) - w * H z) 1 := by
    have hsub : ContinuousAt (fun z : ℂ => (2 : ℂ) - z) 1 :=
      (continuous_const.sub continuous_id : Continuous fun z : ℂ => (2 : ℂ) - z).continuousAt
    have hc : ContinuousAt (fun z : ℂ => H (2 - z)) 1 :=
      ContinuousAt.comp_of_eq (g := H) (f := fun z : ℂ => (2 : ℂ) - z) hH hsub (by norm_num)
    exact (continuousAt_const.mul hc).sub (continuousAt_const.mul hH)
  have hlim1 : Tendsto (fun z : ℂ => (-1) ^ a * H (2 - z) - w * H z) (𝓝[≠] 1)
      (𝓝 ((-1) ^ a * H (2 - 1) - w * H 1)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun z : ℂ => (-1) ^ a * H (2 - z) - w * H z) (𝓝[≠] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ z : ℂ in 𝓝[≠] 1, (-1) ^ a * H (2 - z) - w * H z = 0 :=
      eventually_nhdsWithin_iff.mpr hrel
    filter_upwards [this] with z hz
    exact hz.symm
  have h1 := tendsto_nhds_unique hlim1 hlim0
  have e : (2 : ℂ) - 1 = 1 := by norm_num
  rw [e] at h1
  have h2 : ((-1) ^ a - w) * H 1 = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact absurd h hH1

/-- The same with the sign made explicit: w = 1 exactly when the order is even. -/
theorem root_number_one_iff_even (L Λ : ℂ → ℂ) (hL : AnalyticAt ℂ L 1) (N : ℕ) (hN : 0 < N)
    (hΛL : ∀ s : ℂ, 0 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s)
    (w : ℂ) (hfe : ∀ s : ℂ, Λ (2 - s) = w * Λ s) (a : ℕ) (ha : analyticOrderAt L 1 = a) :
    w = 1 ↔ Even a := by
  have hw := root_number_eq_neg_one_pow L Λ hL N hN hΛL w hfe a ha
  constructor
  · intro h1
    by_contra hodd
    have ho : Odd a := Nat.not_even_iff_odd.mp hodd
    rw [h1, ho.neg_one_pow] at hw
    norm_num at hw
  · intro he
    rw [hw, he.neg_one_pow]

end FullBSDQ.LCPar

#print axioms FullBSDQ.LCPar.root_number_eq_neg_one_pow
#print axioms FullBSDQ.LCPar.root_number_one_iff_even
