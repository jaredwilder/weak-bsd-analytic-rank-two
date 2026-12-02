import Convolution
/-! Remove the nonvanishing-on-the-half-plane hypothesis by filling isolated
zeros of a Dirichlet polynomial with the genuine absolutely convergent Lpatched-series. -/
namespace Campaign2
open Complex Filter
open scoped Topology LSeries.notation

theorem close_from_clearing_with_removable_points
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (B P Q : ArithmeticFunction ℂ)
    (SP SQ : Finset ℕ)
    (hP : ∀ n ∉ SP, P n = 0) (hQ : ∀ n ∉ SQ, Q n = 0)
    (hP0 : LSeries P 1 ≠ 0) (hQ0 : LSeries Q 1 ≠ 0)
    (hM : Meromorphic M)
    (hB : ∀ z : ℂ, 3/2 < z.re → LSeriesSummable B z ∧ M z = LSeries B z)
    (hclear : (E.LFunction : ArithmeticFunction ℂ)*Q = B*P)
    (hr : meromorphicOrderAt M 1 = Module.finrank ℤ E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hdP := finite_dirichlet_entire P SP hP
  have hdQ := finite_dirichlet_entire Q SQ hQ
  let U := (LSeries P) / (LSeries Q)
  have hmp : Meromorphic (LSeries P) := fun z ↦ (hdP.analyticAt z).meromorphicAt
  have hmq : Meromorphic (LSeries Q) := fun z ↦ (hdQ.analyticAt z).meromorphicAt
  have hu : Meromorphic U := hmp.div hmq
  have hu1 : AnalyticAt ℂ U 1 := (hdP.analyticAt 1).div (hdQ.analyticAt 1) hQ0
  have hu0 : U 1 ≠ 0 := div_ne_zero hP0 hQ0
  let Lpatched : ℂ → ℂ := fun z ↦ if 3/2 < z.re then E.LSeries z else U z*M z
  have hlocal (x : ℂ) : U*M =ᶠ[𝓝[≠] x] Lpatched := by
    have han : AnalyticOnNhd ℂ (LSeries Q) Set.univ := fun z _ ↦ hdQ.analyticAt z
    have hfin : meromorphicOrderAt (LSeries Q) x ≠ ⊤ := by
      intro hx
      have ha : analyticOrderAt (LSeries Q) x = ⊤ := by
        have := (hdQ.analyticAt x).meromorphicOrderAt_eq
        rw [hx] at this
        simpa using this.symm
      have hzero := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero x
        (fun z ↦ hdQ.analyticAt z)).mp ha
      exact hQ0 (congrFun hzero 1)
    have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hmq x)).mp hfin
    filter_upwards [hne] with z hz
    change U z*M z = Lpatched z
    by_cases h : 3/2 < z.re
    · simp only [Lpatched, if_pos h, U, Pi.div_apply]
      have ha : LSeriesSummable (E.LFunction : ArithmeticFunction ℂ) z :=
        GPTAbsoluteConvergence E z h
      have hc := congrArg (fun f : ArithmeticFunction ℂ ↦ LSeries f z) hclear
      rw [ArithmeticFunction.LSeries_mul' ha (finite_dirichlet_polynomial Q SQ hQ z).1,
        ArithmeticFunction.LSeries_mul' (hB z h).1 (finite_dirichlet_polynomial P SP hP z).1] at hc
      rw [(hB z h).2, div_mul_eq_mul_div, div_eq_iff hz]
      change LSeries (fun n ↦ P n) z * LSeries (fun n ↦ B n) z =
        LSeries (fun n ↦ (E.LFunction n : ℂ)) z * LSeries (fun n ↦ Q n) z
      rw [mul_comm (LSeries (fun n ↦ P n) z), ← hc]
      rfl
    · simp [Lpatched,h]
  refine ⟨Lpatched, ⟨fun x ↦ ((hu.mul hM) x).congr (hlocal x), fun z hz ↦ if_pos hz⟩, ?_⟩
  rw [← meromorphicOrderAt_congr (hlocal 1),
    meromorphicOrderAt_mul_of_ne_zero hu1 hu0,hr]

#print axioms close_from_clearing_with_removable_points
end Campaign2
