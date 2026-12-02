import ArithmeticResidue
/-! Dirichlet convolution logarithmic derivative, a coefficient-level
bridge to the central residue. -/
namespace Campaign2
open Complex Filter
open scoped Topology

noncomputable def logCoefficients (A : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨LSeries.logMul A, by simp [LSeries.logMul]⟩

theorem log_derivative_from_inverse
    (A I : ArithmeticFunction ℂ) (hI : A*I = 1) (z : ℂ)
    (hA : LSeries.abscissaOfAbsConv A < z.re)
    (hsI : LSeriesSummable I z) :
    LSeries (fun n ↦ (logCoefficients A * I : ArithmeticFunction ℂ) n) z = -logDeriv (LSeries A) z := by
  have hsA := LSeriesSummable_of_abscissaOfAbsConv_lt_re hA
  have hc := congrArg (fun f : ArithmeticFunction ℂ ↦ LSeries f z) hI
  rw [ArithmeticFunction.LSeries_mul' hsA hsI] at hc
  have h1 : LSeries (1 : ArithmeticFunction ℂ) z = 1 := by
    change LSeries (fun n ↦ (1:ArithmeticFunction ℂ) n) z = 1
    rw [ArithmeticFunction.one_eq_delta,LSeries_delta]
    rfl
  rw [h1] at hc
  have hn : LSeries A z ≠ 0 := by
    intro hz
    change LSeries A z * LSeries I z = 1 at hc
    rw [hz,zero_mul] at hc
    exact zero_ne_one hc
  have hInv : LSeries I z = (LSeries A z)⁻¹ := by
    change LSeries A z * LSeries I z = 1 at hc
    apply mul_left_cancel₀ hn
    rw [hc, mul_inv_cancel₀ hn]
  have hlog : LSeriesSummable (logCoefficients A) z := LSeriesSummable_logMul_of_lt_re hA
  change LSeries (fun n ↦ (logCoefficients A * I) n) z = -logDeriv (LSeries A) z
  rw [ArithmeticFunction.LSeries_mul' hlog hsI]
  change LSeries (LSeries.logMul A) z * LSeries I z = -logDeriv (LSeries A) z
  rw [hInv]
  simp only [logDeriv, Pi.div_apply, LSeries_deriv hA, div_eq_mul_inv, neg_mul, neg_neg]

theorem inverse_exists_of_normalized (A : ArithmeticFunction ℂ) (hA : A 1 = 1) :
    ∃ I : ArithmeticFunction ℂ, A*I = 1 := by
  let i : Invertible (A 1) := invertibleOfNonzero (by rw [hA]; exact one_ne_zero)
  exact ⟨ArithmeticFunction.dirichletInverse A i,
    ArithmeticFunction.self_mul_dirichletInverse A i⟩

theorem elliptic_inverse_exists (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ I : ArithmeticFunction ℂ, (E.LFunction : ArithmeticFunction ℂ)*I = 1 := by
  apply inverse_exists_of_normalized
  simp [GPTConsolidatedNormalization.LFunction_one]

theorem elliptic_log_coefficient_agreement
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (hM : HasseWeil.HasMeromorphicContinuation E M)
    (I : ArithmeticFunction ℂ) (hI : (E.LFunction : ArithmeticFunction ℂ)*I = 1)
    (z : ℂ) (hz : 3/2 < z.re) (hsI : LSeriesSummable I z) :
    LSeries (fun n ↦ (logCoefficients (E.LFunction : ArithmeticFunction ℂ) * I : ArithmeticFunction ℂ) n) z = -logDeriv M z := by
  let A : ArithmeticFunction ℂ := E.LFunction
  have hab : LSeries.abscissaOfAbsConv A ≤ ((3/2:ℝ):EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact GPTAbsoluteConvergence E y (by simpa using hy)
  have he : M =ᶠ[𝓝 z] LSeries A := by
    filter_upwards [Filter.eventually_of_mem ((Complex.isOpen_re_gt (3/2)).mem_nhds hz)
      (fun x hx ↦ hx)] with x hx
    exact hM.2 x hx
  have hd : deriv M z = deriv (LSeries A) z := he.deriv_eq
  have hv : M z = LSeries A z := he.eq_of_nhds
  rw [log_derivative_from_inverse A I hI z (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hz)) hsI]
  simp [logDeriv,hd,hv]

#print axioms log_derivative_from_inverse
#print axioms inverse_exists_of_normalized
#print axioms elliptic_inverse_exists
#print axioms elliptic_log_coefficient_agreement
end Campaign2
