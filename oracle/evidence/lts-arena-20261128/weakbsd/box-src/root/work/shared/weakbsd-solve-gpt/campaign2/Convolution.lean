import MeromorphicFinite
import GPT62PrimePowerBridge
/-! An exact coefficient-level certificate for finite Euler corrections.
The Dirichlet polynomial identity is checked before meromorphic continuation. -/
namespace Campaign2
open Complex Filter
open scoped Topology LSeries.notation

theorem finite_dirichlet_polynomial (f : ArithmeticFunction ℂ) (S : Finset ℕ)
    (h : ∀ n ∉ S, f n = 0) :
    ∀ z : ℂ, LSeriesSummable f z ∧
      LSeries f z = ∑ n ∈ S, LSeries.term f z n := by
  intro z
  have hz : ∀ n ∉ S, LSeries.term f z n = 0 := by
    intro n hn
    simp [LSeries.term_def₀ f.map_zero,h n hn]
  exact ⟨summable_of_ne_finset_zero hz, tsum_eq_sum hz⟩

theorem finite_dirichlet_entire (f : ArithmeticFunction ℂ) (S : Finset ℕ)
    (h : ∀ n ∉ S, f n = 0) : Differentiable ℂ (LSeries f) := by
  have he : LSeries f = fun z ↦ ∑ n ∈ S, LSeries.term f z n :=
    funext fun z ↦ (finite_dirichlet_polynomial f S h z).2
  rw [he]
  rw [← Finset.sum_fn]
  apply Differentiable.sum
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact differentiable_const _
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hterm : (fun z ↦ LSeries.term f z n) =
        fun z ↦ f n * exp (-(log (n:ℂ) * z)) := by
      funext z
      rw [LSeries.term_of_ne_zero hn0, cpow_def_of_ne_zero hnC, exp_neg, div_eq_mul_inv]
    rw [hterm]
    fun_prop

theorem prime_clearing_identity
    (A B P Q : ArithmeticFunction ℂ)
    (hA : A.IsMultiplicative) (hB : B.IsMultiplicative)
    (hP : P.IsMultiplicative) (hQ : Q.IsMultiplicative)
    (hp : ∀ p k : ℕ, p.Prime → (A*Q) (p^k) = (B*P) (p^k)) :
    A*Q = B*P :=
  GPT62PrimePowerBridge.eq_of_prime_power_eq _ _ (hA.mul hQ) (hB.mul hP) hp

theorem close_from_polynomial_clearing
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (B P Q : ArithmeticFunction ℂ)
    (SP SQ : Finset ℕ)
    (hP : ∀ n ∉ SP, P n = 0) (hQ : ∀ n ∉ SQ, Q n = 0)
    (hP0 : LSeries P 1 ≠ 0) (hQ0 : LSeries Q 1 ≠ 0)
    (hQhalf : ∀ z : ℂ, 3/2 < z.re → LSeries Q z ≠ 0)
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
  refine ⟨U*M,⟨hu.mul hM,?_⟩,?_⟩
  · intro z hz
    have ha : LSeriesSummable (E.LFunction : ArithmeticFunction ℂ) z := by
      exact GPTAbsoluteConvergence E z hz
    have h := congrArg (fun f : ArithmeticFunction ℂ ↦ LSeries f z) hclear
    rw [ArithmeticFunction.LSeries_mul' ha (finite_dirichlet_polynomial Q SQ hQ z).1,
      ArithmeticFunction.LSeries_mul' (hB z hz).1 (finite_dirichlet_polynomial P SP hP z).1] at h
    change (LSeries P z / LSeries Q z) * M z = LSeries (E.LFunction : ArithmeticFunction ℂ) z
    rw [(hB z hz).2, div_mul_eq_mul_div, div_eq_iff (hQhalf z hz)]
    change LSeries (fun n ↦ P n) z * LSeries (fun n ↦ B n) z =
      LSeries (fun n ↦ (E.LFunction n : ℂ)) z * LSeries (fun n ↦ Q n) z
    rw [mul_comm (LSeries (fun n ↦ P n) z), ← h]
    rfl
  · rw [meromorphicOrderAt_mul_of_ne_zero hu1 hu0, hr]

#print axioms finite_dirichlet_polynomial
#print axioms finite_dirichlet_entire
#print axioms prime_clearing_identity
#print axioms close_from_polynomial_clearing
end Campaign2
