import Mathlib

open HurwitzZeta Filter Asymptotics

/-- one scaled block evenKernel(a, λx)·oddKernel(b, λx) decays exponentially. -/
theorem block_decay (a b : UnitAddCircle) (l : ℝ) (hl : 0 < l) :
    ∃ c > 0, (fun x : ℝ => evenKernel a (l * x) * oddKernel b (l * x)) =O[atTop] fun x => Real.exp (-c * x) := by
  obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub a
  obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel b
  -- evenKernel is bounded at infinity
  have hEb : (fun x => evenKernel a x) =O[atTop] (fun _ => (1 : ℝ)) := by
    have h1 : (fun x : ℝ => Real.exp (-p * x)) =O[atTop] (fun _ => (1 : ℝ)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))).isBigO_one ℝ
    have := (hE.trans h1).add (isBigO_const_const (if a = 0 then (1 : ℝ) else 0) one_ne_zero atTop)
    simpa using this
  have hprod : (fun x => evenKernel a x * oddKernel b x) =O[atTop] fun x => Real.exp (-q * x) := by
    simpa using hEb.mul hO
  have htend : Tendsto (fun x : ℝ => l * x) atTop atTop := tendsto_id.const_mul_atTop hl
  refine ⟨q * l, by positivity, ?_⟩
  have := hprod.comp_tendsto htend
  refine this.congr_right (fun x => ?_)
  simp only [Function.comp]; ring_nf

/-- THE DECAY INPUT of the E_5 self-dual pair, any finite weighted family of scaled theta blocks:
    Σ_i w_i evenKernel(a_i, λx) oddKernel(b_i, λx) = O(e^{-cx}) for some c > 0. -/
theorem block_sum_decay {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a b : ι → UnitAddCircle) (l : ℝ) (hl : 0 < l) :
    ∃ c > 0, (fun x : ℝ => ∑ i ∈ S, w i * (evenKernel (a i) (l * x) * oddKernel (b i) (l * x)))
      =O[atTop] fun x => Real.exp (-c * x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simpa using isBigO_zero _ _⟩
  | insert j T hj ih =>
    obtain ⟨c1, hc1, h1⟩ := ih
    obtain ⟨c2, hc2, h2⟩ := block_decay (a j) (b j) l hl
    refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
    have hm : ∀ c, min c1 c2 ≤ c →
        (fun x : ℝ => Real.exp (-c * x)) =O[atTop] fun x => Real.exp (-(min c1 c2) * x) := by
      intro c hc
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
        one_mul]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsum : (fun x : ℝ => ∑ i ∈ insert j T, w i * (evenKernel (a i) (l * x) * oddKernel (b i) (l * x)))
        = fun x => w j * (evenKernel (a j) (l * x) * oddKernel (b j) (l * x)) +
          ∑ i ∈ T, w i * (evenKernel (a i) (l * x) * oddKernel (b i) (l * x)) := by
      funext x; rw [Finset.sum_insert hj]
    rw [hsum]
    exact ((h2.trans (hm c2 (min_le_right _ _))).const_mul_left (w j)).add
      (h1.trans (hm c1 (min_le_left _ _)))

#print axioms block_sum_decay
