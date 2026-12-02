import Mathlib
/-!
SOLVE run III: an EXPLICIT uniform half-plane zero-free bound.
Any Dirichlet series with a(1)=1 and |a(n)| ≤ n² is inside a
quantitative disk around 1 at Re(s) ≥ 6.
This is not BSD's critical central point; it gives an actual
global, coefficient-only analytic control usable by contour arguments.
-/
namespace GPT6Campaign3
open Complex
open scoped BigOperators

private theorem zeta_four_shift_tail_tenth :
    (∑' k : ℕ, (1 : ℝ) / ((k+2:ℕ):ℝ)^4) = Real.pi^4 / 90 - 1 := by
  have h := hasSum_zeta_four.summable.sum_add_tsum_nat_add 2
  have hz : (∑' n : ℕ, (1 : ℝ)/(n:ℝ)^4) = Real.pi^4 / 90 :=
    hasSum_zeta_four.tsum_eq
  rw [hz] at h
  norm_num at h
  have he : (∑' k : ℕ, (1 : ℝ) / ((k+2:ℕ):ℝ)^4) =
      (∑' k : ℕ, (((k:ℝ)+2)^4)⁻¹) := by
    simp [one_div, Nat.cast_add]
  rw [he]
  linarith only [h]

private theorem zeta_four_tail_lt_tenth :
    Real.pi^4 / 90 - 1 < (1/10:ℝ) := by
  have hπ : Real.pi^4 < (3.15:ℝ)^4 := by
    gcongr
    exact Real.pi_lt_d2
  nlinarith

theorem normalized_quadratic_dirichlet_disk_tenth
    (a : ℕ → ℂ) (ha1 : a 1 = 1)
    (hcoeff : ∀ n : ℕ, ‖a n‖ ≤ (n:ℝ)^2)
    (s : ℂ) (hs : (6:ℝ) ≤ s.re) :
    ‖LSeries a s - 1‖ < (1/10:ℝ) := by
  let f : ℕ → ℂ := fun n => LSeries.term a s n
  let b : ℕ → ℝ := fun n => (1:ℝ)/(n:ℝ)^4
  have hb : Summable b := by
    change Summable (fun n : ℕ => 1/(n:ℝ)^4)
    exact hasSum_zeta_four.summable
  have hbt : Summable (fun k : ℕ => b (k+2)) :=
    (summable_nat_add_iff 2).mpr hb
  have hbound (k : ℕ) : ‖f (k+2)‖ ≤ b (k+2) := by
    let n : ℕ := k+2
    have hn0 : 0 < n := by dsimp [n]; omega
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by dsimp [n]; omega)
    have hpow : (n:ℝ)^6 ≤ (n:ℝ)^s.re := by
      have hh := Real.rpow_le_rpow_of_exponent_le hn1 hs
      calc
        (n:ℝ)^6 = (n:ℝ)^((6:ℕ):ℝ) := (Real.rpow_natCast (n:ℝ) 6).symm
        _ ≤ _ := hh
    have hpos : 0 < (n:ℝ)^6 := by positivity
    have hpos' : 0 < (n:ℝ)^s.re := by positivity
    change ‖LSeries.term a s n‖ ≤ (1:ℝ)/(n:ℝ)^4
    rw [LSeries.term_of_ne_zero (Nat.ne_of_gt hn0), norm_div,
      Complex.norm_natCast_cpow_of_pos hn0]
    calc
      ‖a n‖ / (n:ℝ)^s.re ≤ (n:ℝ)^2/(n:ℝ)^s.re :=
        div_le_div_of_nonneg_right (hcoeff n) hpos'.le
      _ ≤ (n:ℝ)^2/(n:ℝ)^6 :=
        div_le_div_of_nonneg_left (sq_nonneg _) hpos hpow
      _ = (1:ℝ)/(n:ℝ)^4 := by
        field_simp
  have hft : Summable (fun k => f (k+2)) :=
    Summable.of_norm_bounded hbt hbound
  have hf : Summable f := (summable_nat_add_iff 2).mp hft
  have hsplit : LSeries a s = 1 + ∑' k : ℕ, f (k+2) := by
    have hsum := hf.sum_add_tsum_nat_add 2
    change (∑ n ∈ Finset.range 2, f n) +
      (∑' n, f (n+2)) = LSeries a s at hsum
    have hhead : (∑ n ∈ Finset.range 2, f n) = 1 := by
      norm_num [Finset.sum_range_succ, f, LSeries.term, ha1]
    rw [hhead] at hsum
    exact hsum.symm
  have hnorm : Summable (fun k => ‖f (k+2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hbt
  have htail :
      ‖∑' k : ℕ, f (k+2)‖ ≤ Real.pi^4/90 - 1 := by
    calc
      ‖∑' k, f (k+2)‖ ≤ ∑' k, ‖f (k+2)‖ :=
        norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' k, b (k+2) :=
        Summable.tsum_le_tsum hbound hnorm hbt
      _ = Real.pi^4/90 - 1 := by
        simpa [b] using zeta_four_shift_tail_tenth
  rw [hsplit]
  simpa only [add_sub_cancel_left] using
    lt_of_le_of_lt htail zeta_four_tail_lt_tenth

#print axioms normalized_quadratic_dirichlet_disk_tenth
end GPT6Campaign3
