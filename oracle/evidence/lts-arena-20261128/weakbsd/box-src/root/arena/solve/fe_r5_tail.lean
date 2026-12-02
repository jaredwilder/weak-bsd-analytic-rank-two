
/- /kbk process r5: F-SIDE of En_twisted_qseries, UNIFORM in N: each block evenKernel(p/N)·oddKernel(q/N) at
2N²x is the lattice sum over the residue class, and the weighted block kernel blockF at 2N²x is the
weighted lattice theta. -/
theorem theta_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * t) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * t)))
      (evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t) := by
  have h1 := hasSum_int_evenKernel a ht
  have h2 := hasSum_int_oddKernel b ht
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

/-- lattice term of the CM theta at modulus N: X = N·m₂ + q (odd slot), Y = N·m₁ + p (even slot). -/
noncomputable def latTerm (N : ℕ) (p q : ℤ) (x : ℝ) (mn : ℤ × ℤ) : ℝ :=
  ((N * mn.2 + q : ℤ) : ℝ) / N *
    Real.exp (-(2 * Real.pi * (((N * mn.2 + q : ℤ) : ℝ) ^ 2 + ((N * mn.1 + p : ℤ) : ℝ) ^ 2) * x))

/-- One block, ANY modulus N: the lattice expansion at scale 2N²x. -/
theorem blkN_hasSum (N : ℕ) (hN : 0 < N) (p q : ℤ) {x : ℝ} (hx : 0 < x) :
    HasSum (latTerm N p q x)
      (evenKernel (((p : ℝ) / N : ℝ) : UnitAddCircle) (2 * N ^ 2 * x) *
        oddKernel (((q : ℝ) / N : ℝ) : UnitAddCircle) (2 * N ^ 2 * x)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
  have h := theta_product_hasSum ((p : ℝ) / N) ((q : ℝ) / N) (t := 2 * N ^ 2 * x) (by positivity)
  refine h.congr_fun ?_
  intro mn
  unfold latTerm
  have e1 : ((mn.2 : ℝ) + (q : ℝ) / N) = ((N * mn.2 + q : ℤ) : ℝ) / N := by
    push_cast; field_simp
  have e2 : ((mn.1 : ℝ) + (p : ℝ) / N) = ((N * mn.1 + p : ℤ) : ℝ) / N := by
    push_cast; field_simp
  rw [e1, e2]
  rw [show Real.exp (-(2 * Real.pi * (((N * mn.2 + q : ℤ) : ℝ) ^ 2 + ((N * mn.1 + p : ℤ) : ℝ) ^ 2) * x)) =
      Real.exp (-Real.pi * (((N * mn.1 + p : ℤ) : ℝ) / N) ^ 2 * (2 * N ^ 2 * x)) *
        Real.exp (-Real.pi * (((N * mn.2 + q : ℤ) : ℝ) / N) ^ 2 * (2 * N ^ 2 * x)) by
    rw [← Real.exp_add]; congr 1; field_simp; ring]
  ring

/-- The whole weighted block kernel, ANY modulus: blockF at 2N²x is the weighted sum of lattice sums. -/
theorem blockF_lattice (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => ∑ i ∈ S, (w i : ℂ) * ((latTerm N i.2 i.1 x mn : ℝ) : ℂ))
      (blockF S w N (2 * N ^ 2 * x)) := by
  unfold blockF
  refine hasSum_sum (fun i _ => ?_)
  have h := (Complex.ofRealCLM.hasSum (blkN_hasSum N hN i.2 i.1 hx)).mul_left (w i : ℂ)
  simpa using h

#print axioms blkN_hasSum
#print axioms blockF_lattice
