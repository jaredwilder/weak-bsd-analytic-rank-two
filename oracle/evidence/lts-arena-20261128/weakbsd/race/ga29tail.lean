

/-! GAP A piece 29: the REAL kernel FkR (Fk = ↑FkR) and its q-series in pair_of_scaled_kernel form
(M = 800, κ = 1/20, c = 2π/√800, a k = χ₅(k+1)·hc(k+1)). -/

noncomputable def FkR (x : ℝ) : ℝ :=
  (T.map (fun t => (t.1 : ℝ) * (evenKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
    oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x))).sum

theorem list_sum_ofReal {α : Type*} (L : List α) (f : α → ℝ) :
    (((L.map f).sum : ℝ) : ℂ) = (L.map (fun t => (f t : ℂ))).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.map_cons, List.sum_cons, ih]

theorem Fk_eq_FkR (x : ℝ) : Fk x = (FkR x : ℂ) := by
  unfold Fk FkR
  rw [list_sum_ofReal]
  congr 1
  apply List.map_congr_left
  intro t _
  push_cast; ring

theorem FkR_qseries {y : ℝ} (hy : 0 < y) :
    FkR y = (1 / 20) * ∑' k : ℕ, ((chi5i ((k + 1 : ℕ) : ℤ) * hc (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 800 / Real.sqrt 800 * (k + 1) * y)) := by
  have h := Fk_qseries (x := y / 800) (by positivity)
  rw [show 800 * (y / 800) = y by ring, Fk_eq_FkR] at h
  have h2 : ∀ n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * (Real.exp (-(2 * Real.pi * n * (y / 800))) : ℂ) =
      (((chi5i n * hc n : ℤ) : ℝ) * Real.exp (-(2 * Real.pi * n * (y / 800))) : ℝ) := by
    intro n; push_cast; ring
  simp only [h2] at h
  rw [← Complex.ofReal_tsum] at h
  have hR : FkR y = (1 / 20) * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℝ) * Real.exp (-(2 * Real.pi * n * (y / 800))) := by
    have h' : (FkR y : ℂ) = (((1 / 20) * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℝ) *
        Real.exp (-(2 * Real.pi * n * (y / 800))) : ℝ) : ℂ) := by
      rw [h]; push_cast; ring
    exact Complex.ofReal_injective h'
  rw [hR]
  congr 1
  set f : ℕ → ℝ := fun n => ((chi5i n * hc n : ℤ) : ℝ) * Real.exp (-(2 * Real.pi * n * (y / 800))) with hf
  have hsupp : Function.support f ⊆ Set.range Nat.succ := by
    intro n hn
    rcases n with _ | k
    · exfalso; apply hn; simp only [hf, hc_even (by decide : Even 0), mul_zero, Int.cast_zero, zero_mul]
    · exact ⟨k, rfl⟩
  rw [← Nat.succ_injective.tsum_eq hsupp]
  refine tsum_congr (fun k => ?_)
  simp only [hf, Nat.succ_eq_add_one]
  have hs : Real.sqrt 800 * Real.sqrt 800 = 800 := Real.mul_self_sqrt (by norm_num)
  congr 2
  rw [div_div, hs]; push_cast; ring

#print axioms FkR_qseries
