import ActualRankZeroIntegerGate
import KernelOddIntegerCriterion
import OddLinearTail
import AuxTwistOddSupport
import Mathlib
/-!
SHARP ACTUAL AUXILIARY BSD HEIGHT INPUT: EXACT 802000-step INTEGER
certificate implies the true analytic rank-zero theorem of E80755.
The certificate is NOT silently assumed to be checked; it is ONE
concrete integer comparison with peer-proved original coefficient
values. The full rank-three E2605 BSD and universal BSD remain open.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open Real

/-- The actual E80755 central L-series is supported only at indices
k even, because its original Fourier coefficient at n=k+1 vanishes
when n is even. This is a true original Hasse-Weil statement. -/
theorem actual_E80755_a_odd_index_zero (k:ℕ) (hk:Odd k) :
  GPT62AuxTwist.a k=0 := by
  have hk2 : k%2=1 := Nat.odd_iff.mp hk
  have hdiv : 2∣(k+1) := by omega
  have hh := GPT6AuxTwistTail.E80755_even_coefficient_zero
    (k+1) (by omega) hdiv
  unfold GPT62AuxTwist.a
  rw [hh]
  simp

/-- THE one-check FULL conditional analytic auxiliary rankzero close,
using the proved parity-sharp tail rather than the weaker 875k tail.
Every analytic/exponential/rounding bound is kernel-proved. -/
theorem true_aux_E80755_rankzero_of_ONE_802k_integer_check
    (a:ℕ→ℤ)
    (ha:∀k<802000, GPT62AuxTwist.a k = ((a (k+1):ℤ):ℝ))
    (hcheck:
      (2:ℤ)*(upper S U (802000+1):ℤ)*(S:ℤ)^2 <
      (ledger a S L U 802000).total*((S:ℤ)^2-(U:ℤ)^2)) :
    ∃ Lfun:ℂ→ℂ,
      HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 80755).toAffine Lfun ∧
      meromorphicOrderAt Lfun 1=0 := by
  let C := GPT62AuxTwist.C
  let q := GPT6Aux80755Pos.q80755
  let f:ℕ→ℝ := fun k => GPT62AuxTwist.a k*q^(k+1)/(C*((k+1:ℕ):ℝ))
  have hC : 0<C := GPT62AuxTwist.Cpos
  have hq0 : 0≤q := GPT6Aux80755Pos.q80755_pos.le
  have hq1 : q<1 := GPT6Aux80755Pos.q80755_lt_one
  have hS0 : 0<S := by norm_num [S]
  have hU0 : U<S := by norm_num [S,U]
  have hUratio : ((U:ℝ)/(S:ℝ))=GPT6Aux80755Pos.QU := by
    norm_num [U,S,GPT6Aux80755Pos.QU]
  have hqUpper : q≤(U:ℝ)/(S:ℝ) := by
    rw [hUratio]
    exact (GPT6Aux80755Pos.true_aux80755_q_30_digit_rational_interval).2.le
  have hUone : (U:ℝ)/(S:ℝ)<1 := by
    rw [hUratio]
    norm_num [GPT6Aux80755Pos.QU]
  have hnum := integer_odd_tail_domination S U 802000
     hS0 hU0 (ledger a S L U 802000).total hcheck
  have hmono := odd_tail_mono q ((U:ℝ)/(S:ℝ)) hq0 hqUpper hUone 802000
  have hprefix := true_aux_finite_lower_of_onepass a 802000 ha
  have hsumlower :
      (∑ k∈Finset.range 802000,
        GPT6Aux80755Pos.lowerFiniteTerm GPT62AuxTwist.a k) ≤
      ∑ k∈Finset.range 802000,
        GPT62AuxTwist.a k*q^(k+1)/((k+1:ℕ):ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    exact GPT6Aux80755Pos.lowerFiniteTerm_le_true GPT62AuxTwist.a k
  have hfinite :
      2*q^(802000+1)/(1-q^2) <
        ∑ k∈Finset.range 802000,
          GPT62AuxTwist.a k*q^(k+1)/((k+1:ℕ):ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt hmono hnum) (le_trans hprefix hsumlower)
  have hsumC :
      (∑ k∈Finset.range 802000, f k) =
      (∑ k∈Finset.range 802000,
        GPT62AuxTwist.a k*q^(k+1)/((k+1:ℕ):ℝ)) / C := by
    dsimp [f]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hden : 0<1-q^2 := by
    exact sub_pos.mpr (pow_lt_one₀ hq0 hq1 (by norm_num : 2≠0))
  have hfiniteC :
      2*q^(802000+1)/(C*(1-q^2)) <
        ∑ k∈Finset.range 802000, f k := by
    rw [hsumC]
    have he : 2*q^(802000+1)/(C*(1-q^2)) =
      (2*q^(802000+1)/(1-q^2))/C := by
      field_simp
    rw [he]
    exact div_lt_div_of_pos_right hfinite hC
  have hs : Summable f :=
    GPT6Aux80755Pos.hseries_summable GPT62AuxTwist.a
      GPT62AuxTwist.abound q hq0 hq1 C hC
  have htail := exact_odd_linear_weighted_central_tail_bound
    GPT62AuxTwist.a GPT62AuxTwist.abound
    GPT6Aux80755Pos.true_aux80755_linear_Hasse_bound
    actual_E80755_a_odd_index_zero q hq0 hq1 C hC
    802000 (by decide : Even 802000)
  have hsplit : (∑'k:ℕ, f k) =
      (∑ k∈Finset.range 802000, f k) +
      (∑'j:ℕ, f (j+802000)) :=
      (hs.sum_add_tsum_nat_add 802000).symm
  have htailBound :
      |∑'j:ℕ, f (j+802000)| ≤ 2*q^(802000+1)/(C*(1-q^2)) := by
    convert htail using 1
  have hpos : 0 < ∑'k:ℕ, f k := by
    rw [hsplit]
    have ht := neg_abs_le (∑'j:ℕ, f (j+802000))
    linarith
  have hpos_actual :
      0 < ∑'k:ℕ, GPT62AuxTwist.a k*Real.exp (-(GPT62AuxTwist.b k)) /
          GPT62AuxTwist.b k := by
    rw [GPT6Aux80755Pos.actual_E80755_central_series_eq_geometric]
    exact hpos
  exact GPT62AuxTwist.central_order_zero_of_series_pos hpos_actual

#print axioms actual_E80755_a_odd_index_zero
#print axioms true_aux_E80755_rankzero_of_ONE_802k_integer_check
end BSDKernelFixedPoint
