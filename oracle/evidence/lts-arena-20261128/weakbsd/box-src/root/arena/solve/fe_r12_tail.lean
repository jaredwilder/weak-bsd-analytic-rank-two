
/- /kbk process r12: PART 1 of fam_coeff_dual, UNIFORM: any HasSum over a lattice of terms c(p)·e^{-π q(p) x}
regroups into the q-series Σ_m (Σ_{q(p)=m} c(p)) e^{-π m x}. Via Mathlib's HasSum.tsum_fiberwise. -/
theorem lattice_regroup {ι : Type*} (c : ι → ℂ) (q : ι → ℕ) {x : ℝ} {a : ℂ}
    (h : HasSum (fun p => c p * Real.exp (-(Real.pi * q p * x))) a) :
    HasSum (fun m : ℕ => (∑' p : q ⁻¹' {m}, c p) * Real.exp (-(Real.pi * m * x))) a := by
  have hf := h.tsum_fiberwise q
  refine hf.congr_fun ?_
  intro m
  rw [← tsum_mul_right]
  congr 1
  funext p
  have hp : q p = m := p.2
  simp only [hp]

/-- consequence in tsum form, as fam_FE_of_coeff consumes it. -/
theorem lattice_regroup_tsum {ι : Type*} (c : ι → ℂ) (q : ι → ℕ) {x : ℝ} {a : ℂ}
    (h : HasSum (fun p => c p * Real.exp (-(Real.pi * q p * x))) a) :
    a = ∑' m : ℕ, (∑' p : q ⁻¹' {m}, c p) * Real.exp (-(Real.pi * m * x)) :=
  (lattice_regroup c q h).tsum_eq.symm

#print axioms lattice_regroup
#print axioms lattice_regroup_tsum
