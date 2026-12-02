import ResidueBand
import GPT62RationalEulerMult
/-! Full certificate: corrected Dirichlet model on Re(s)>2 and sparse
logarithmic residue enclosure, with no central derivatives or Sha premises. -/
namespace Campaign2
open Complex Filter
open scoped Topology

theorem corrected_model_right
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (B P Q : ArithmeticFunction ℂ)
    (SP SQ : Finset ℕ)
    (hP : ∀ n ∉ SP, P n = 0) (hQ : ∀ n ∉ SQ, Q n = 0)
    (hP0 : LSeries P 1 ≠ 0) (hQ0 : LSeries Q 1 ≠ 0)
    (hM : Meromorphic M)
    (hB : ∀ z : ℂ, 2 < z.re → LSeriesSummable B z ∧ M z = LSeries B z)
    (hclear : (E.LFunction : ArithmeticFunction ℂ)*Q = B*P) :
    ∃ Lpatched : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E Lpatched ∧
      meromorphicOrderAt Lpatched 1 = meromorphicOrderAt M 1 := by
  have hdP := finite_dirichlet_entire P SP hP
  have hdQ := finite_dirichlet_entire Q SQ hQ
  let U := (LSeries P) / (LSeries Q)
  have hmp : Meromorphic (LSeries P) := fun z ↦ (hdP.analyticAt z).meromorphicAt
  have hmq : Meromorphic (LSeries Q) := fun z ↦ (hdQ.analyticAt z).meromorphicAt
  have hu : Meromorphic U := hmp.div hmq
  have hu1 : AnalyticAt ℂ U 1 := (hdP.analyticAt 1).div (hdQ.analyticAt 1) hQ0
  have hu0 : U 1 ≠ 0 := div_ne_zero hP0 hQ0
  let V : ℂ → ℂ := fun z ↦ if 2 < z.re then E.LSeries z else U z*M z
  have hlocal (x : ℂ) : U*M =ᶠ[𝓝[≠] x] V := by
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
    change U z*M z = V z
    by_cases h : 2 < z.re
    · simp only [V, if_pos h, U, Pi.div_apply]
      have ha : LSeriesSummable (E.LFunction : ArithmeticFunction ℂ) z :=
        GPTAbsoluteConvergence E z (by linarith)
      have hc := congrArg (fun f : ArithmeticFunction ℂ ↦ LSeries f z) hclear
      rw [ArithmeticFunction.LSeries_mul' ha (finite_dirichlet_polynomial Q SQ hQ z).1,
        ArithmeticFunction.LSeries_mul' (hB z h).1 (finite_dirichlet_polynomial P SP hP z).1] at hc
      rw [(hB z h).2, div_mul_eq_mul_div, div_eq_iff hz]
      change LSeries (fun n ↦ P n) z * LSeries (fun n ↦ B n) z =
        LSeries (fun n ↦ (E.LFunction n : ℂ)) z * LSeries (fun n ↦ Q n) z
      rw [mul_comm (LSeries (fun n ↦ P n) z), ← hc]
      rfl
    · simp [V,h]
  have hv : Meromorphic V := fun x ↦ ((hu.mul hM) x).congr (hlocal x)
  obtain ⟨Lpatched,hL,ho⟩ := patch_from_right E V hv (fun z hz ↦ if_pos hz)
  refine ⟨Lpatched,hL,?_⟩
  rw [ho, ← meromorphicOrderAt_congr (hlocal 1),
    meromorphicOrderAt_mul_of_ne_zero hu1 hu0]

theorem close_from_corrected_prime_residue
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (B P Q : ArithmeticFunction ℂ)
    (SP SQ : Finset ℕ)
    (hP : ∀ n ∉ SP, P n = 0) (hQ : ∀ n ∉ SQ, Q n = 0)
    (hP0 : LSeries P 1 ≠ 0) (hQ0 : LSeries Q 1 ≠ 0)
    (hM : Meromorphic M)
    (hB : ∀ z : ℂ, 2 < z.re → LSeriesSummable B z ∧ M z = LSeries B z)
    (hmB : B.IsMultiplicative) (hmP : P.IsMultiplicative) (hmQ : Q.IsMultiplicative)
    (hpow : ∀ p k : ℕ, p.Prime →
      ((E.LFunction : ArithmeticFunction ℂ)*Q) (p^k) = (B*P) (p^k))
    (l : Filter ℂ) [l.NeBot] (hl : l ≤ 𝓝[≠] (1:ℂ))
    (hb : ∀ᶠ z in l,
      |((z-1)*logDeriv M z).re - (Module.finrank ℤ E.Point:ℝ)| ≤ 1/2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hmE : (E.LFunction : ArithmeticFunction ℂ).IsMultiplicative :=
    (GPT62RationalEulerMult.elliptic_euler_mult E).intCast
  have hclear := prime_clearing_identity _ B P Q hmE hmB hmP hmQ hpow
  obtain ⟨Lpatched,hL,ho⟩ := corrected_model_right E M B P Q SP SQ hP hQ hP0 hQ0 hM hB hclear
  obtain ⟨n,hn⟩ := finite_meromorphic_order_all E Lpatched hL
  have hnM : meromorphicOrderAt M 1 = n := ho.symm.trans hn
  have he := residue_band_order M n (Module.finrank ℤ E.Point : ℤ)
    l hl (hM 1) hnM (by exact_mod_cast hb)
  refine ⟨Lpatched,hL,?_⟩
  rw [hn,he]
  rfl

#print axioms corrected_model_right
#print axioms close_from_corrected_prime_residue
end Campaign2
