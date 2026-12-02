import FearlessTail
import FearlessGlobal
import Fearless990
/-! An actual elliptic Fourier-series tail certificate. The finite prefix
of 990b1 must still be matched to the Lean Euler-product definition. -/
namespace FearlessCertified
open scoped BigOperators

noncomputable def qSeries (E : WeierstrassCurve ℚ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, (E.LFunction n:ℝ)*q^n

noncomputable def qPrefix (E : WeierstrassCurve ℚ) (q : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 65, (E.LFunction n:ℝ)*q^n

theorem elliptic_tail (E : WeierstrassCurve ℚ) (q : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 4/5) :
    |qSeries E q - qPrefix E q| ≤ 6*65^2*q^65 := by
  let a : ℕ → ℝ := fun n => (E.LFunction n:ℝ)
  let f : ℕ → ℝ := fun n => a n * q^n
  have ha : ∀ n ≥ 65, |a n| ≤ (n:ℝ)^2 :=
    fun n _ => FearlessGlobal.elliptic_coefficient_bound E n
  have htail := FearlessTail.bounded_fourier_tail a q hq hq' ha
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6)
    (by norm_num : (5/6:ℝ)<1)).mul_left (65^2*q^65)
  have hdom (k : ℕ) : ‖f (k+65)‖ ≤ 65^2*q^65*(5/6:ℝ)^k := by
    rw [show k+65=65+k by omega]
    change ‖a (65+k)*q^(65+k)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hq _)]
    exact (mul_le_mul_of_nonneg_right (ha _ (by omega)) (pow_nonneg hq _)).trans
      (FearlessTail.term_majorant q hq hq' k)
  have hs : Summable (fun k : ℕ => f (k+65)) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hg).of_norm
  have hs' : Summable f := (summable_nat_add_iff 65).mp hs
  have he := hs'.sum_add_tsum_nat_add 65
  change qPrefix E q + (∑' k : ℕ, f (k+65)) = qSeries E q at he
  rw [← he, add_sub_cancel_left]
  simpa only [f,Nat.add_comm] using htail

theorem left_margin : (6:ℚ)*65^2*(3/4)^65 < Fearless990.qPartial (3/4) := by
  norm_num [Fearless990.qPartial,Fearless990.coeffs,List.foldr]

theorem right_margin : Fearless990.qPartial (4/5) < -(6:ℚ)*65^2*(4/5)^65 := by
  norm_num [Fearless990.qPartial,Fearless990.coeffs,List.foldr]

theorem sign_change_of_prefix_match (E : WeierstrassCurve ℚ)
    (hleft : qPrefix E (3/4) = (Fearless990.qPartial (3/4):ℝ))
    (hright : qPrefix E (4/5) = (Fearless990.qPartial (4/5):ℝ)) :
    0 < qSeries E (3/4) ∧ qSeries E (4/5) < 0 := by
  have hl := (abs_le.mp (elliptic_tail E (3/4) (by norm_num) (by norm_num))).1
  have hr := (abs_le.mp (elliptic_tail E (4/5) (by norm_num) (by norm_num))).2
  rw [hleft] at hl
  rw [hright] at hr
  have hml : (6:ℝ)*65^2*(3/4)^65 < (Fearless990.qPartial (3/4):ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr left_margin
    push_cast at h
    exact h
  have hmr : (Fearless990.qPartial (4/5):ℝ) < -(6:ℝ)*65^2*(4/5)^65 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr right_margin
    push_cast at h
    exact h
  exact ⟨by linarith, by linarith⟩

theorem continuous_qSeries (E : WeierstrassCurve ℚ) :
    ContinuousOn (qSeries E) (Set.Icc (3/4:ℝ) (4/5)) := by
  let u : ℕ → ℝ := fun n => (n:ℝ)^2*(4/5:ℝ)^n
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6)
    (by norm_num : (5/6:ℝ)<1)).mul_left (65^2*(4/5:ℝ)^65)
  have hu : Summable u := (summable_nat_add_iff 65).mp <|
    Summable.of_nonneg_of_le (fun n => by dsimp [u]; positivity)
      (fun n => by
        dsimp [u]
        rw [show n+65=65+n by omega]
        exact FearlessTail.term_majorant (4/5) (by norm_num) le_rfl n) hg
  apply continuousOn_tsum (u := u) (fun n => by fun_prop) hu
  intro n x hx
  have hx0 : 0 ≤ x := by linarith [hx.1]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx0 _)]
  exact mul_le_mul (FearlessGlobal.elliptic_coefficient_bound E n)
    (pow_le_pow_left₀ hx0 hx.2 _) (by positivity) (by positivity)

theorem zero_of_prefix_match (E : WeierstrassCurve ℚ)
    (hleft : qPrefix E (3/4) = (Fearless990.qPartial (3/4):ℝ))
    (hright : qPrefix E (4/5) = (Fearless990.qPartial (4/5):ℝ))
    :
    ∃ q ∈ Set.Ioo (3/4:ℝ) (4/5), qSeries E q = 0 := by
  obtain ⟨hl,hr⟩ := sign_change_of_prefix_match E hleft hright
  obtain ⟨q,hq,hzero⟩ := intermediate_value_Icc' (by norm_num : (3/4:ℝ) ≤ 4/5) (continuous_qSeries E)
    (show (0:ℝ) ∈ Set.Icc (qSeries E (4/5)) (qSeries E (3/4)) from ⟨hr.le,hl.le⟩)
  refine ⟨q,⟨lt_of_le_of_ne hq.1 ?_,lt_of_le_of_ne hq.2 ?_⟩,hzero⟩
  · intro h; rw [h] at hl; linarith
  · intro h; rw [← h] at hr; linarith

#print axioms elliptic_tail
#print axioms left_margin
#print axioms right_margin
#print axioms sign_change_of_prefix_match
#print axioms continuous_qSeries
#print axioms zero_of_prefix_match
end FearlessCertified
