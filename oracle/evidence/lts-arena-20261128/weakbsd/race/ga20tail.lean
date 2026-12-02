

/-! GAP A piece 20: summability, orbit collapse, norm grouping ⇒
Gk x = −40·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}. -/

theorem gauss1_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun a : ℤ => (1 + |(a : ℝ)|) * rexp (-π * (a : ℝ) ^ 2 * t)) := by
  have h1 : Summable (fun a : ℤ => rexp (-π * (a : ℝ) ^ 2 * t)) := by
    have := (hasSum_int_evenKernel 0 ht).summable; simpa using this
  have h2 : Summable (fun a : ℤ => |(a : ℝ)| * rexp (-π * (a : ℝ) ^ 2 * t)) := by
    have := summable_abs_iff.2 (hasSum_int_oddKernel 0 ht).summable
    refine this.congr (fun a => ?_)
    simp [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (h1.add h2).congr (fun a => ?_)
  ring

theorem gauss_abs_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * t)) := by
  have hu := gauss1_summable ht
  have hp : Summable (fun v : ℤ × ℤ => ((1 + |(v.1 : ℝ)|) * rexp (-π * (v.1 : ℝ) ^ 2 * t)) *
      ((1 + |(v.2 : ℝ)|) * rexp (-π * (v.2 : ℝ) ^ 2 * t))) :=
    Summable.mul_of_nonneg hu hu (fun a => by positivity) (fun a => by positivity)
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) hp
  have e : rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * t) =
      rexp (-π * (v.1 : ℝ) ^ 2 * t) * rexp (-π * (v.2 : ℝ) ^ 2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have ha : (0 : ℝ) ≤ |(v.1 : ℝ)| := abs_nonneg _
  have hb : (0 : ℝ) ≤ |(v.2 : ℝ)| := abs_nonneg _
  have hc : (((|v.1| + |v.2| : ℤ)) : ℝ) ≤ (1 + |(v.1 : ℝ)|) * (1 + |(v.2 : ℝ)|) := by
    push_cast; nlinarith
  have hx := Real.exp_pos (-π * (v.1 : ℝ) ^ 2 * t)
  have hy := Real.exp_pos (-π * (v.2 : ℝ) ^ 2 * t)
  calc (((|v.1| + |v.2| : ℤ)) : ℝ) * (rexp (-π * (v.1 : ℝ) ^ 2 * t) * rexp (-π * (v.2 : ℝ) ^ 2 * t))
      ≤ ((1 + |(v.1 : ℝ)|) * (1 + |(v.2 : ℝ)|)) * (rexp (-π * (v.1 : ℝ) ^ 2 * t) * rexp (-π * (v.2 : ℝ) ^ 2 * t)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem chi5i_abs (n : ℤ) : |(chi5i n : ℝ)| ≤ 1 := by
  unfold chi5i; split_ifs <;> norm_num

#print axioms gauss_abs_summable
