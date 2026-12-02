

/-! GAP A piece 7: the twisted hB. Λ_E5 (50 cmFEPair Λ's) times 20·e^{cs}/Γ(s), c = log(π/400), is the
χ₅-twisted Hecke L-series Σ χ₅(n)·hc(n)·n^{-s} on Re s > 3/2. -/

noncomputable def LambdaE5 (s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      χ5c ((4 * (l : ℤ) + 1) ^ 2 + (4 * (j : ℤ) + 0) ^ 2) *
        (cmFEPair ((((4 * (j : ℤ) + 0 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle)
          ((((4 * (l : ℤ) + 1 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle)).Λ s) +
  (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      χ5c ((4 * (l : ℤ) + -1) ^ 2 + (4 * (j : ℤ) + 2) ^ 2) *
        (cmFEPair ((((4 * (j : ℤ) + 2 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle)
          ((((4 * (l : ℤ) + -1 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle)).Λ s)

theorem LambdaE5_differentiable : Differentiable ℂ LambdaE5 := by
  have h : ∀ a b : UnitAddCircle, Differentiable ℂ (cmFEPair a b).Λ := fun a b s => cmFEPair_differentiable a b s
  unfold LambdaE5
  fun_prop

theorem cmΛ (a b : UnitAddCircle) (s : ℂ) : (cmFEPair a b).Λ s = mellin (cmFEPair a b).f s :=
  WeakFEPair.Λ_eq_mellin_of_zero (cmFEPair a b) rfl rfl s

theorem LambdaE5_eq {s : ℂ} (hs : 3 / 2 < s.re) : LambdaE5 s = K20 s * lat5Val s := by
  have hK := K20_ne hs
  unfold LambdaE5 lat5Val
  simp only [cmΛ]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun j _ => ?_) <;> rw [Finset.mul_sum] <;>
    refine Finset.sum_congr rfl (fun l _ => ?_) <;> unfold M20 <;> field_simp <;> rfl

theorem fiber_tsum5 (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latF5 s b = LSeries.term (fun m => χ5c m * (hc m : ℂ)) s n := by
  have hfib : ∀ b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latF5 s b = χ5c (n : ℤ) * latF s b := by
    rintro ⟨b, hb⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
    unfold latF5; rw [latN_eq.mp hb]
  rw [tsum_congr hfib, tsum_mul_left, fiber_tsum]
  rw [LSeries.term_def, LSeries.term_def]
  split_ifs <;> simp [mul_div_assoc]

theorem lseries_twist_eq {s : ℂ} (hs : Summable (latF5 s)) :
    LSeries (fun m => χ5c m * (hc m : ℂ)) s = ∑' ab, latF5 s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [fiber_tsum5] at h
  exact h.tsum_eq

/-- THE TWISTED ANALYTIC WALL, PROVED. -/
theorem E5_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    LambdaE5 s * (20 * Gnorm (Complex.log ((Real.pi / 400 : ℝ) : ℂ)) s) =
      LSeries (fun m => χ5c m * (hc m : ℂ)) s := by
  have H := latF5_hasSum hs
  rw [lseries_twist_eq H.summable, H.tsum_eq, LambdaE5_eq hs]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hq : ((Real.pi / 400 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hexp : Complex.exp (Complex.log ((Real.pi / 400 : ℝ) : ℂ) * s) = ((Real.pi / 400 : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hps : ((Real.pi / 400 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  unfold Gnorm K20
  rw [hexp, Complex.cpow_neg]
  field_simp

#print axioms E5_hB
