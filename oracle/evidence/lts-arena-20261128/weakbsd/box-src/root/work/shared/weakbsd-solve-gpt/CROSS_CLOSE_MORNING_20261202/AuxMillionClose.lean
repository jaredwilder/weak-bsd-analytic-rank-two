import BinnedRows
namespace CrossCloseLattice
open GPT6Aux80755Pos BSDKernelFixedPoint
set_option maxHeartbeats 0

theorem million_tail_bound :
    2*q80755^(1000000+1)/(1-q80755^2) < (1/10:ℝ) := by
  have hp := (table_bounds 1000 (by decide)).2
  rw [show (1000*1000:ℕ)=1000000 by decide] at hp
  have ht : tabHi 1000=1063259 := by decide +kernel
  rw [ht] at hp
  have hn := q_antitone 1000000 1000001 (by decide)
  have hb : q80755 < 99998625/100000000 := by
    exact lt_trans true_aux80755_q_30_digit_rational_interval.2 (by norm_num [QU])
  have hd : (27/1000000:ℝ) < 1-q80755^2 := by
    have hh := mul_self_le_mul_self q80755_pos.le hb.le
    nlinarith
  apply (div_lt_iff₀ (by linarith : 0<1-q80755^2)).mpr
  norm_num [smallS] at hp
  linarith

theorem actual_aux80755_rankzero_of_binned
    (hcheck : (1/10:ℝ) < (blockSum 0 2001:ℝ)/(smallS:ℝ)) :
    ∃ Lfun:ℂ→ℂ,
      HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 80755).toAffine Lfun ∧
      meromorphicOrderAt Lfun 1=0 := by
  let C := GPT62AuxTwist.C
  let q := GPT6Aux80755Pos.q80755
  let f:ℕ→ℝ := fun k => GPT62AuxTwist.a k*q^(k+1)/(C*((k+1:ℕ):ℝ))
  have hC : 0<C := GPT62AuxTwist.Cpos
  have hq0 : 0≤q := GPT6Aux80755Pos.q80755_pos.le
  have hq1 : q<1 := GPT6Aux80755Pos.q80755_lt_one
  have hfinite :
      2*q^(1000000+1)/(1-q^2) <
        ∑ k∈Finset.range 1000000,
          GPT62AuxTwist.a k*q^(k+1)/((k+1:ℕ):ℝ) := by
    exact lt_of_lt_of_le (lt_trans million_tail_bound hcheck) prefix_lower
  have hsumC :
      (∑ k∈Finset.range 1000000, f k) =
      (∑ k∈Finset.range 1000000,
        GPT62AuxTwist.a k*q^(k+1)/((k+1:ℕ):ℝ)) / C := by
    dsimp [f]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hden : 0<1-q^2 := by
    exact sub_pos.mpr (pow_lt_one₀ hq0 hq1 (by norm_num : 2≠0))
  have hfiniteC :
      2*q^(1000000+1)/(C*(1-q^2)) <
        ∑ k∈Finset.range 1000000, f k := by
    rw [hsumC]
    have he : 2*q^(1000000+1)/(C*(1-q^2)) =
      (2*q^(1000000+1)/(1-q^2))/C := by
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
    1000000 (by decide : Even 1000000)
  have hsplit : (∑'k:ℕ, f k) =
      (∑ k∈Finset.range 1000000, f k) +
      (∑'j:ℕ, f (j+1000000)) :=
      (hs.sum_add_tsum_nat_add 1000000).symm
  have htailBound :
      |∑'j:ℕ, f (j+1000000)| ≤ 2*q^(1000000+1)/(C*(1-q^2)) := by
    convert htail using 1
  have hpos : 0 < ∑'k:ℕ, f k := by
    rw [hsplit]
    have ht := neg_abs_le (∑'j:ℕ, f (j+1000000))
    linarith
  have hpos_actual :
      0 < ∑'k:ℕ, GPT62AuxTwist.a k*Real.exp (-(GPT62AuxTwist.b k)) /
          GPT62AuxTwist.b k := by
    rw [GPT6Aux80755Pos.actual_E80755_central_series_eq_geometric]
    exact hpos
  exact GPT62AuxTwist.central_order_zero_of_series_pos hpos_actual

#print axioms million_tail_bound
#print axioms actual_aux80755_rankzero_of_binned
end CrossCloseLattice
