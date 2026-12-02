
/- /kbk process r4: THE TWISTED CM FUNCTIONAL EQUATION, UNIFORM in the modulus N, the weights and the scale M.
Block kernel over ANY finite set of residue pairs mod N with ANY integer weights: F(1/x) = x²·G(x) (CLEAN,
blockwise cmFEPair). Then F(1/x) = -(M x²) F(M x) follows from the two q-series identities alone. For E_n the
remaining per-n input is exactly those two identities (the Gauss-sum step), nothing else. -/
noncomputable def blockF (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * ((evenKernel ((((i.2 : ℝ) / N : ℝ)) : UnitAddCircle) x *
    oddKernel ((((i.1 : ℝ) / N : ℝ)) : UnitAddCircle) x : ℝ) : ℂ)

noncomputable def blockG (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * ((cosKernel ((((i.2 : ℝ) / N : ℝ)) : UnitAddCircle) x *
    sinKernel ((((i.1 : ℝ) / N : ℝ)) : UnitAddCircle) x : ℝ) : ℂ)

theorem blockF_inv (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    blockF S w N (1 / x) = ((x ^ (2 : ℝ) : ℝ) : ℂ) * blockG S w N x := by
  unfold blockF blockG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := (cmFEPair ((((i.2 : ℝ) / N : ℝ)) : UnitAddCircle) ((((i.1 : ℝ) / N : ℝ)) : UnitAddCircle)).h_feq x hx
  simp only [cmFEPair, one_mul, smul_eq_mul] at h
  rw [h]; ring

/-- **UNIFORM TWISTED FE**: for any modulus, weights, scale M > 0 and coefficient sequence a, if the f-side at M x
    and the g-side at x are both multiples (A, B = -M·A) of the same q-series, the kernel is ε = -1 self-dual. -/
theorem blockF_FE (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (M : ℝ) (A : ℂ) (a : ℕ → ℤ)
    (hF : ∀ x : ℝ, 0 < x → blockF S w N (M * x) = A * ∑' n : ℕ, (a n : ℂ) * Real.exp (-(2 * Real.pi * n * x)))
    (hG : ∀ x : ℝ, 0 < x → blockG S w N x = -(M : ℂ) * A * ∑' n : ℕ, (a n : ℂ) * Real.exp (-(2 * Real.pi * n * x)))
    {x : ℝ} (hx : 0 < x) :
    blockF S w N (1 / x) = -((M : ℂ) * (x : ℂ) ^ 2) * blockF S w N (M * x) := by
  rw [blockF_inv S w N hx, hG x hx, hF x hx]
  have : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by rw [Real.rpow_two]; push_cast; ring
  rw [this]; ring

/-- GAP (per n, the Gauss-sum step): the two q-series identities for the χ_n-twisted CM kernel, n prime ≡ 5 mod 8,
    modulus 4n, scale 32n². -/
theorem En_twisted_qseries (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) :
    ∃ (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (A : ℂ) (a : ℕ → ℤ),
      (∀ x : ℝ, 0 < x → blockF S w (4 * n) (32 * n ^ 2) * 0 + blockF S w (4 * n) ((32 * n ^ 2 : ℕ) * x) =
        A * ∑' k : ℕ, (a k : ℂ) * Real.exp (-(2 * Real.pi * k * x))) ∧
      (∀ x : ℝ, 0 < x → blockG S w (4 * n) x =
        -((32 * n ^ 2 : ℕ) : ℂ) * A * ∑' k : ℕ, (a k : ℂ) * Real.exp (-(2 * Real.pi * k * x))) := by
  sorry

/-- The family FE, routed: every n prime ≡ 5 mod 8 gets an ε = -1 self-dual CM kernel. OPEN only at the q-series. -/
theorem En_kernel_FE (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) :
    ∃ (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ), ∀ x : ℝ, 0 < x →
      blockF S w (4 * n) (1 / x) = -(((32 * n ^ 2 : ℕ) : ℝ) : ℂ) * (x : ℂ) ^ 2 *
        blockF S w (4 * n) (((32 * n ^ 2 : ℕ) : ℝ) * x) := by
  obtain ⟨S, w, A, a, hF, hG⟩ := En_twisted_qseries n hn
  refine ⟨S, w, fun x hx => ?_⟩
  have h := blockF_FE S w (4 * n) ((32 * n ^ 2 : ℕ) : ℝ) A a
    (fun y hy => by have := hF y hy; simpa using this) (fun y hy => by have := hG y hy; push_cast at this ⊢; exact this) hx
  rw [h]; ring

#print axioms blockF_inv
#print axioms blockF_FE
#print axioms En_kernel_FE
