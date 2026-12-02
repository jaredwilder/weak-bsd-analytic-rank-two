
/-! /solve#2 step 13 (/kbk rapid r1): sinKernel (1/4) t > 0 for every t ≥ 1/16 (blocks of four = pair_domination). -/
open HurwitzZeta Filter

noncomputable def gq (t : ℝ) (m : ℕ) : ℝ := (m : ℝ) * Real.sin (Real.pi * m / 2) * Real.exp (-Real.pi * (m : ℝ) ^ 2 * t)

lemma sin_quarter (k : ℕ) (r : ℕ) : Real.sin (Real.pi * ((4 * k + r : ℕ) : ℝ) / 2) = Real.sin (Real.pi * r / 2) := by
  have : Real.pi * ((4 * k + r : ℕ) : ℝ) / 2 = Real.pi * r / 2 + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [this, Real.sin_add_int_mul_two_pi]

lemma gq0 (t : ℝ) (k : ℕ) : gq t (4 * k) = 0 := by
  unfold gq
  have : Real.sin (Real.pi * ((4 * k : ℕ) : ℝ) / 2) = 0 := by
    rw [show Real.pi * ((4 * k : ℕ) : ℝ) / 2 = ((2 * k : ℕ) : ℤ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  rw [this]; ring
lemma gq2 (t : ℝ) (k : ℕ) : gq t (4 * k + 2) = 0 := by
  unfold gq; rw [sin_quarter k 2]
  rw [show Real.pi * ((2 : ℕ) : ℝ) / 2 = Real.pi by push_cast; ring, Real.sin_pi]; ring
lemma gq1 (t : ℝ) (k : ℕ) : gq t (4 * k + 1) = ((4 * k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * k + 1 : ℕ) : ℝ) ^ 2 * t) := by
  unfold gq; rw [sin_quarter k 1]
  rw [show Real.pi * ((1 : ℕ) : ℝ) / 2 = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]; ring
lemma gq3 (t : ℝ) (k : ℕ) : gq t (4 * k + 3) = -(((4 * k + 3 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * k + 3 : ℕ) : ℝ) ^ 2 * t)) := by
  unfold gq; rw [sin_quarter k 3]
  rw [show Real.pi * ((3 : ℕ) : ℝ) / 2 = Real.pi / 2 + Real.pi by push_cast; ring, Real.sin_add_pi,
    Real.sin_pi_div_two]; ring

lemma blk {t : ℝ} (ht : 1 / 16 ≤ t) (i : ℕ) :
    0 < (gq t (4 * i + 3) + gq t (4 * i + 3 + 1)) + (gq t (4 * i + 2) + gq t (4 * i + 2 + 1))
      + (gq t (4 * i + 1) + gq t (4 * i + 1 + 1)) + (gq t (4 * i) + gq t (4 * i + 1)) := by
  rw [show 4 * i + 3 + 1 = 4 * (i + 1) by ring, show 4 * i + 2 + 1 = 4 * i + 3 by ring,
    show 4 * i + 1 + 1 = 4 * i + 2 by ring, gq0, gq0, gq2, gq1, gq3]
  have hd := pair_domination i ht
  push_cast at hd ⊢
  linarith

theorem sinKernel_quarter_pos {t : ℝ} (ht : 1 / 16 ≤ t) : 0 < sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t := by
  have ht0 : 0 < t := by linarith
  have h := (sinKernel_quarter_hasSum ht0).nat_add_neg_add_one
  have hp : ∀ j : ℕ, ((j : ℤ) : ℝ) * Real.sin (Real.pi * ((j : ℤ) : ℝ) / 2) * Real.exp (-Real.pi * ((j : ℤ) : ℝ) ^ 2 * t)
      + ((-((j : ℤ) + 1) : ℤ) : ℝ) * Real.sin (Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) / 2)
          * Real.exp (-Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) ^ 2 * t) = gq t j + gq t (j + 1) := by
    intro j; unfold gq; push_cast
    rw [show Real.pi * -((j : ℝ) + 1) / 2 = -(Real.pi * ((j : ℝ) + 1) / 2) by ring, Real.sin_neg]; ring
  simp_rw [hp] at h
  have hpart : ∀ K : ℕ, (∑ n ∈ Finset.range 4, (gq t n + gq t (n + 1)))
      ≤ ∑ n ∈ Finset.range (4 * (K + 1)), (gq t n + gq t (n + 1)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      set f : ℕ → ℝ := fun n => gq t n + gq t (n + 1) with hf
      set m := 4 * (K + 1) with hm
      have e : ∑ n ∈ Finset.range (4 * (K + 1 + 1)), f n
          = ∑ n ∈ Finset.range m, f n + (f m + f (m + 1) + f (m + 2) + f (m + 3)) := by
        rw [show 4 * (K + 1 + 1) = m + 3 + 1 by omega, Finset.sum_range_succ _ (m + 3),
          Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m]
        ring
      rw [e]
      have hb := blk ht (K + 1)
      have : 0 < f m + f (m + 1) + f (m + 2) + f (m + 3) := by
        simp only [hf, hm]
        rw [show 4 * (K + 1) + 2 + 1 = 4 * (K + 1) + 3 by ring, show 4 * (K + 1) + 1 + 1 = 4 * (K + 1) + 2 by ring] at hb ⊢
        linarith
      linarith
  have h0 : 0 < ∑ n ∈ Finset.range 4, (gq t n + gq t (n + 1)) := by
    have := blk ht 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at *
    norm_num at this ⊢
    linarith
  have hmono : Tendsto (fun K : ℕ => 4 * (K + 1)) atTop atTop :=
    tendsto_atTop_mono (fun K => show id K ≤ 4 * (K + 1) by simp only [id]; omega) tendsto_id
  have htend := h.tendsto_sum_nat.comp hmono
  have hge : (∑ n ∈ Finset.range 4, (gq t n + gq t (n + 1))) ≤ sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t :=
    ge_of_tendsto htend (Eventually.of_forall (fun K => hpart K))
  linarith
