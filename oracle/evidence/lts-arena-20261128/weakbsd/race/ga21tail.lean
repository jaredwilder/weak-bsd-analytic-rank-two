

/-! GAP A piece 21: Gk_qseries — Gk x = −40·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}. -/

theorem Ceven_summable {x : ℝ} (hx : 0 < x) : Summable (Ceven x) := by
  refine Summable.of_norm_bounded ((gauss_abs_summable hx).mul_left 10) (fun v => ?_)
  unfold Ceven
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc := chi5i_abs ((v.1 ^ 2 + v.2 ^ 2) / 2)
    have hk : |((10 * v.2 * chi5i ((v.1 ^ 2 + v.2 ^ 2) / 2) * (-1) ^ ((v.2 % 20).toNat / 2) : ℤ) : ℝ)| ≤
        10 * ((|v.1| + |v.2| : ℤ) : ℝ) := by
      push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have h1 := abs_nonneg (v.1 : ℝ)
      have h2 := abs_nonneg (v.2 : ℝ)
      have h3 : |(10 : ℝ)| = 10 := by norm_num
      rw [h3]
      nlinarith [abs_nonneg ((chi5i ((v.1 ^ 2 + v.2 ^ 2) / 2) : ℤ) : ℝ)]
    have he := Real.exp_pos (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x)
    calc _ ≤ 10 * ((|v.1| + |v.2| : ℤ) : ℝ) * rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x) :=
          mul_le_mul_of_nonneg_right hk he.le
      _ = _ := by ring
  · simp only [norm_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.exp_pos _).le)

theorem chi4_same : chi4z = chi4i := by funext n; rfl

theorem hcS_fiber (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), (if Normd b.1.1 b.1.2 then ((b.1.1 : ℤ) : ℂ) else 0) = (hc n : ℂ) := by
  rw [tsum_subtype (latN ⁻¹' {n}) (fun b : ℤ × ℤ => if Normd b.1 b.2 then ((b.1 : ℤ) : ℂ) else 0)]
  rw [tsum_eq_sum (s := hcS n)]
  · rw [hc_def, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mem_hcS] at hb
    have hin : b ∈ latN ⁻¹' {n} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
    rw [Set.indicator_of_mem hin, if_pos hb.2]
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin, if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem normd_group (w : ℕ → ℂ)
    (hs : Summable (fun v : ℤ × ℤ => if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0)) :
    ∑' v : ℤ × ℤ, (if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0) = ∑' n : ℕ, (hc n : ℂ) * w n := by
  have h := hs.hasSum.tsum_fiberwise latN
  have hfib : ∀ n : ℕ, ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)),
      (if Normd b.1.1 b.1.2 then (b.1.1 : ℂ) * w (latN b.1) else 0) = (hc n : ℂ) * w n := by
    intro n
    have : ∀ b : (latN ⁻¹' {n} : Set (ℤ × ℤ)),
        (if Normd b.1.1 b.1.2 then (b.1.1 : ℂ) * w (latN b.1) else 0) =
          (if Normd b.1.1 b.1.2 then ((b.1.1 : ℤ) : ℂ) else 0) * w n := by
      rintro ⟨b, hb⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
      simp only [hb]; split_ifs <;> simp
    rw [tsum_congr this, tsum_mul_right, hcS_fiber]
  simp only [hfib] at h
  exact h.tsum_eq.symm

theorem latN_cast (v : ℤ × ℤ) : ((latN v : ℕ) : ℤ) = v.1 ^ 2 + v.2 ^ 2 := by
  unfold latN; rw [Int.toNat_of_nonneg (by positivity)]

theorem Gk_qseries {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 20 → r2 < 20 → SD r1 r2 = R r1 r2) :
    Gk x = -40 * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) := by
  set w : ℕ → ℂ := fun n => ((chi5i n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) with hw'
  set g : ℤ × ℤ → ℂ := fun v => w (latN v) with hg'
  have hgv : ∀ v : ℤ × ℤ, g v = ((chi5i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℂ) * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) := by
    intro v; simp only [hg', hw']
    rw [latN_cast]
    congr 2
    have : ((latN v : ℕ) : ℝ) = (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 := by exact_mod_cast latN_cast v
    rw [this]; ring
  have hrot : ∀ v : ℤ × ℤ, g (-v.2, v.1) = g v := by
    intro v; rw [hgv, hgv]; simp only [Int.cast_neg, neg_sq]; ring_nf
  have hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖) := by
    refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (gauss_abs_summable (t := 2 * x) (by linarith))
    rw [hgv, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc := chi5i_abs (v.1 ^ 2 + v.2 ^ 2)
    have he := Real.exp_pos (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x)
    have hle : |((chi5i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℝ)| * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) ≤
        rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x)) := by
      rw [show -π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x) = -π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x by ring]
      nlinarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [Gk_eq_odd_tsum hx hSD (Ceven_summable hx), Codd_reindex]
  have hpt : ∀ ab : ℤ × ℤ, Codd x (ab.1 - ab.2, ab.1 + ab.2) = (-10 : ℂ) * ((hw ab : ℂ) * g ab) := by
    intro ab
    rw [Codd_at, hgv]
    unfold hw; rw [chi4_same]
    push_cast; ring
  rw [tsum_congr hpt, tsum_mul_left, orbit_tsum g hrot hS]
  have hs2 : Summable (fun v : ℤ × ℤ => if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0) := by
    refine Summable.of_norm_bounded (hS.mul_left 1) (fun v => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_intCast]
      have : |(v.1 : ℝ)| ≤ ((|v.1| + |v.2| : ℤ) : ℝ) := by push_cast; linarith [abs_nonneg (v.2 : ℝ)]
      simp only [hg'] at *
      nlinarith [norm_nonneg (w (latN v))]
    · simp only [norm_zero]; positivity
  rw [normd_group w hs2]
  simp only [hw']
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext n; push_cast; ring

#print axioms Gk_qseries
