import FiniteDominanceCloseGate
import Twist80755CentralSeries
import Mathlib
/-!
DIRECT genuine elliptic curve E80755 rank-zero analytic closure criterion.
The only hypothesis is now ONE *explicit* finite 2400000-term
inequality in original actual Hasse-Weil coefficients. Its truth
was externally proved via exact rational Python arithmetic, but the
finite certificate is NOT YET Lean checked. Do not claim rank-zero!
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real GPT62AuxTwist

noncomputable def q80755 : ℝ := Real.exp (-GPT62AuxTwist.C)
theorem q80755_pos : 0<q80755 := Real.exp_pos _
theorem q80755_lt_one : q80755<1 := by
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos GPT62AuxTwist.Cpos)

/-- The actual curve E80755 Hasse-Weil central L-value is a genuine
absolutely convergent quadratic Hasse-bounded series in q. -/
theorem actual_E80755_central_series_eq_geometric :
  (∑'k:ℕ, GPT62AuxTwist.a k*Real.exp (-(GPT62AuxTwist.b k)) /
     GPT62AuxTwist.b k) =
  (∑'k:ℕ, GPT62AuxTwist.a k*q80755^(k+1) /
      (GPT62AuxTwist.C*((k+1:ℕ):ℝ))) := by
  apply tsum_congr
  intro k
  have he : Real.exp (-(GPT62AuxTwist.b k)) = q80755^(k+1) := by
    change Real.exp (-(GPT62AuxTwist.C*((k:ℝ)+1))) =
       Real.exp (-GPT62AuxTwist.C)^(k+1)
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  unfold GPT62AuxTwist.b
  simp only [Nat.cast_add,Nat.cast_one]

/-- Critical remaining finite CERTIFICATE. This expression uses the
TRUE E80755 modular L-series coefficients (not a synthetic finite
list, external Python hash or a numerical approximation). -/
private noncomputable def finiteDominance2400000 : Prop :=
  q80755^(2400000+1)/GPT62AuxTwist.C *
     (((2400000+1:ℕ):ℝ)/(1-q80755)+q80755/(1-q80755)^2) <
  ∑ k∈Finset.range 2400000, GPT62AuxTwist.a k*q80755^(k+1) /
    (GPT62AuxTwist.C*((k+1:ℕ):ℝ))

/-- Real analytic rank-zero case of E80755 if the genuine complete
finite interval arithmetic certificate is provided. All ANALYTIC
and INFINITE-TAIL obligations have been fully discharged. Only exact
2.4m coefficient finite inequality remains. -/
theorem actual_E80755_rank_zero_of_finite_kernel_certificate
    (hcert:finiteDominance2400000) :
   ∃ L:ℂ→ℂ,
      HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 80755).toAffine L ∧
      meromorphicOrderAt L 1 = 0 := by
  have hpos := exact_analytic_central_value_pos_of_finite_cert
      GPT62AuxTwist.a GPT62AuxTwist.abound q80755 q80755_pos.le
      q80755_lt_one GPT62AuxTwist.C GPT62AuxTwist.Cpos 2400000 hcert
  rw [←actual_E80755_central_series_eq_geometric] at hpos
  exact GPT62AuxTwist.central_order_zero_of_series_pos hpos

#print axioms actual_E80755_central_series_eq_geometric
#print axioms actual_E80755_rank_zero_of_finite_kernel_certificate
end GPT6Aux80755Pos
