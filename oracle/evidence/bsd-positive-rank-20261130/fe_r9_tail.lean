
/- /kbk process r9: G-SIDE of the family kernel, UNIFORM in N: blockG is the phase-weighted lattice sum
Σ_{(j,k)} Σ_i w_i e^{2πi(j·p_i + k·q_i)/N}·(-I k)·e^{-π(j²+k²)x}, i.e. the finite 2D Fourier transform of the weights. -/
open Complex Real in
theorem blockG_lattice (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun jk : ℤ × ℤ => ∑ i ∈ S, (w i : ℂ) *
        ((cexp (2 * π * I * ((i.2 : ℝ) / N) * jk.1) * rexp (-π * jk.1 ^ 2 * x)) *
          (-I * jk.2 * cexp (2 * π * I * ((i.1 : ℝ) / N) * jk.2) * rexp (-π * jk.2 ^ 2 * x))))
      (blockG S w N x) := by
  unfold blockG
  refine hasSum_sum (fun i _ => ?_)
  have h := (cos_sin_product_hasSum ((i.2 : ℝ) / N) ((i.1 : ℝ) / N) hx).mul_left (w i : ℂ)
  convert h using 1
  push_cast
  ring

#print axioms blockG_lattice
