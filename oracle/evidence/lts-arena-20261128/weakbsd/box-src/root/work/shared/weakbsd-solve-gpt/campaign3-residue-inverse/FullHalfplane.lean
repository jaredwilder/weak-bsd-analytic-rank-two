import InverseConvergence
/-! Unconditional inverse convergence, nonvanishing and logarithmic derivative on
the full half-plane of absolute convergence. -/
namespace Campaign3Inverse
open Complex ArithmeticFunction Filter
open scoped Topology

noncomputable def A (E : WeierstrassCurve ℚ) : ArithmeticFunction ℂ := E.LFunction
noncomputable def I (E : WeierstrassCurve ℚ) : ArithmeticFunction ℂ := inverse E
noncomputable def Mangoldt (E : WeierstrassCurve ℚ) : ArithmeticFunction ℂ :=
  Campaign2.logCoefficients (A E) * I E

theorem AI (E : WeierstrassCurve ℚ) : A E * I E = 1 := by
  unfold A I
  rw [← ArithmeticFunction.intCoe_mul, global_inverse]
  exact ArithmeticFunction.intCoe_one

theorem inverse_product (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : 3/2 < s.re) :
    E.LSeries s * LSeries (I E) s = 1 := by
  have ha : LSeriesSummable (A E) s := GPTAbsoluteConvergence E s hs
  have hi : LSeriesSummable (I E) s := inverse_summable E s hs
  have he := congrArg (fun f : ArithmeticFunction ℂ => LSeries (fun n => f n) s) (AI E)
  rw [ArithmeticFunction.LSeries_mul' ha hi] at he
  have h1 : LSeries (fun n => (1 : ArithmeticFunction ℂ) n) s = 1 := by
    rw [ArithmeticFunction.one_eq_delta,LSeries_delta]
    rfl
  rw [h1] at he
  exact he

theorem zero_free (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : 3/2 < s.re) : E.LSeries s ≠ 0 := by
  intro h
  have he := inverse_product E s hs
  rw [h,zero_mul] at he
  exact zero_ne_one he

theorem mangoldt_summable (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : 3/2 < s.re) :
    LSeriesSummable (Mangoldt E) s := by
  have hab : LSeries.abscissaOfAbsConv (A E) ≤ ((3/2 : ℝ):EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro z hz
    exact GPTAbsoluteConvergence E z (by simpa using hz)
  have hh : LSeriesSummable (Campaign2.logCoefficients (A E)) s :=
    LSeriesSummable_logMul_of_lt_re (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  exact ArithmeticFunction.LSeriesSummable_mul hh (inverse_summable E s hs)

theorem mangoldt_identity (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : 3/2 < s.re) :
    LSeries (Mangoldt E) s = -logDeriv E.LSeries s := by
  have hab : LSeries.abscissaOfAbsConv (A E) ≤ ((3/2 : ℝ):EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro z hz
    exact GPTAbsoluteConvergence E z (by simpa using hz)
  exact Campaign2.log_derivative_from_inverse (A E) (I E) (AI E) s
    (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs)) (inverse_summable E s hs)

theorem continuation_mangoldt_identity (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (s : ℂ) (hs : 3/2 < s.re) :
    LSeries (Mangoldt E) s = -logDeriv L s :=
  Campaign2.elliptic_log_coefficient_agreement E L hL (I E) (AI E) s hs (inverse_summable E s hs)

#print axioms AI
#print axioms inverse_product
#print axioms zero_free
#print axioms mangoldt_summable
#print axioms mangoldt_identity
#print axioms continuation_mangoldt_identity
end Campaign3Inverse
