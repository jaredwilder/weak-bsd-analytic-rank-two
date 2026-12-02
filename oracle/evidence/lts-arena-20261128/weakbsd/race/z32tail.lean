
/- /solve#4 kbk r1 (step 13): WALL B TERM RESCALE, piece 1. With c = log π - log 16,
   4·e^{cs}/Γ(s) · [π^{-s} Γ(s) (m+1/4) / (n² + (m+1/4)²)^s] = latF s (4m+1, 4n). -/
noncomputable def cB : ℂ := ((Real.log Real.pi - Real.log 16 : ℝ) : ℂ)

lemma exp_cB_mul (s : ℂ) : Complex.exp (cB * s) = (Real.pi : ℂ) ^ s / (16 : ℂ) ^ s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h16 : (16 : ℂ) ≠ 0 := by norm_num
  rw [Complex.cpow_def_of_ne_zero hpi, Complex.cpow_def_of_ne_zero h16, ← Complex.exp_sub]
  congr 1
  rw [cB, ← Complex.ofReal_log Real.pi_pos.le, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 16)]
  push_cast; ring

theorem term1_rescale {s : ℂ} (hs : 0 < s.re) (n m : ℤ) :
    4 * Gnorm cB s * ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * (((m : ℝ) + 1 / 4 : ℝ) : ℂ) /
      ((((n : ℝ) + 0) ^ 2 + ((m : ℝ) + 1 / 4) ^ 2 : ℝ) : ℂ) ^ s) = latF s (g1 (n, m)) := by
  have hN : Normd (4 * m + 1) (4 * n) := by unfold Normd; omega
  set X : ℝ := ((n : ℝ) + 0) ^ 2 + ((m : ℝ) + 1 / 4) ^ 2 with hX
  have hXpos : 0 < X := by rw [hX]; positivity
  have hcast : (((4 * m + 1) ^ 2 + (4 * n) ^ 2 : ℤ) : ℂ) = (((16 : ℝ) * X : ℝ) : ℂ) := by
    rw [hX]; push_cast; ring
  have hsplit : (((16 : ℝ) * X : ℝ) : ℂ) ^ s = (16 : ℂ) ^ s * (X : ℂ) ^ s := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) hXpos.le]; norm_num
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpis : (Real.pi : ℂ) ^ s ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
    (fun h => by rw [h] at hs; simp at hs)).mpr hpi
  have h16s : (16 : ℂ) ^ s ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
    (fun h => by rw [h] at hs; simp at hs)).mpr (by norm_num)
  have hXs : (X : ℂ) ^ s ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
    (fun h => by rw [h] at hs; simp at hs)).mpr (by exact_mod_cast hXpos.ne')
  simp only [latF, g1, if_pos hN]
  rw [hcast, hsplit, Gnorm, exp_cB_mul, Complex.cpow_neg]
  push_cast
  field_simp
  ring

#print axioms term1_rescale
