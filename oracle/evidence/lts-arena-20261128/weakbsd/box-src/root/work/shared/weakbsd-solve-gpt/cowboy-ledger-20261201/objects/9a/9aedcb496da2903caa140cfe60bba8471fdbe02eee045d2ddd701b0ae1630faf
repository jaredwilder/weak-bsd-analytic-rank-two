import FormalConjectures.WeakBSDPriv.E32Close
/-! GAP A piece 3: the completed L-function of E5 = 32a ⊗ χ₅ as a FINITE χ₅-weighted combination of E32's
cmFEPair kernels at shifts mod 20 (the two E32 lattice cosets split by residues mod 5). Entire by construction;
the meromorphic continuation of E5's L-series reduces to ONE matching identity on Re s > 3/2. -/

open HurwitzZeta

noncomputable def χ5c (n : ℤ) : ℂ :=
  if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

/-- lattice coset 1 of E32 (α = 4M + (4N+1)i split M = 5m + j, N = 5n + l) and coset 2 (α = (4M+2) + (4N−1)i). -/
noncomputable def LambdaE5 (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
    (χ5c ((4 * j : ℤ) ^ 2 + (4 * l + 1 : ℤ) ^ 2) *
        (cmFEPair (((j : ℝ) / 5 : ℝ) : UnitAddCircle) ((((4 * l + 1 : ℕ) : ℝ) / 20 : ℝ) : UnitAddCircle)).Λ s
      + χ5c ((4 * j + 2 : ℤ) ^ 2 + (4 * l - 1 : ℤ) ^ 2) *
        (cmFEPair ((((2 * j + 1 : ℕ) : ℝ) / 10 : ℝ) : UnitAddCircle) (((4 * (l : ℝ) - 1) / 20 : ℝ) : UnitAddCircle)).Λ s)

theorem LambdaE5_differentiable : Differentiable ℂ LambdaE5 := by
  have h : ∀ a b : UnitAddCircle, Differentiable ℂ (cmFEPair a b).Λ := fun a b s => cmFEPair_differentiable a b s
  unfold LambdaE5
  fun_prop

noncomputable def E5W : WeierstrassCurve ℚ := ⟨0, 0, 0, -25, 0⟩

/-- E5 continuation from ONE matching identity: any entire normalization G with Λ_E5·G = L-series on
Re s > 3/2 gives the meromorphic continuation demanded by GAP A. -/
theorem E5_continuation_of_matching {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaE5 s * G s = E5W.LSeries s) :
    HasseWeil.HasMeromorphicContinuation E5W (fun s => LambdaE5 s * G s) := by
  refine ⟨fun z => ?_, hmatch⟩
  exact ((LambdaE5_differentiable.mul hG).analyticAt z).meromorphicAt

#print axioms E5_continuation_of_matching
