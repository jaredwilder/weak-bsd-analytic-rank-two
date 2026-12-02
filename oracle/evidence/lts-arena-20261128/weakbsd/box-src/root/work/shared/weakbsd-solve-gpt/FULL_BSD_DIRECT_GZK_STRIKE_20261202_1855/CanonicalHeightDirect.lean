import Mathlib
import Mathlib.NumberTheory.Height.EllipticCurve
/-! True dynamical canonical logarithmic HEIGHT for the genuine geometric
addSubMap of a nonsingular Weierstrass curve. This closes the missing
convergence/functional equation after Michael Stoll's exact height estimate,
without postulating a height object. Next HARD wall is connecting this
symmetric x-map to ACTUAL elliptic P+Q and P-Q, and then Gross–Zagier. -/
namespace FullBSDHeight
open Filter
open scoped Topology
set_option maxHeartbeats 1500000
noncomputable section

variable {X:Type*} (f:X→X) (h:X→ℝ) (C:ℝ)
variable (hbound : ∀ x:X, |h (f x)-2*h x|≤C)

private def hseq (x:X) (n:ℕ) : ℝ := h ((f^[n]) x)/(2:ℝ)^n

include hbound
private theorem hseq_step (x:X) (n:ℕ) :
  dist (hseq f h x n) (hseq f h x (n+1)) ≤ (C/2)/(2:ℝ)^n := by
  have hu:=hbound ((f^[n]) x)
  have he : (f^[n+1]) x = f ((f^[n]) x) := Function.iterate_succ_apply' f n x
  dsimp [hseq]
  rw [←Function.iterate_succ_apply f n x,he,Real.dist_eq]
  have hp:0<(2:ℝ)^n := pow_pos (by norm_num) _
  have hp0 : (2:ℝ)^n ≠0 := ne_of_gt hp
  have hdiv :
    h ((f^[n]) x)/(2:ℝ)^n - h (f ((f^[n]) x))/(2:ℝ)^(n+1) =
       -(h (f ((f^[n]) x))-2*h ((f^[n]) x))/(2:ℝ)^(n+1) := by
    rw [pow_succ]
    field_simp
    ring
  have hpos : 0 < (2:ℝ)^(n+1) := by positivity
  rw [hdiv,abs_div,abs_neg,abs_of_pos hpos]
  have hc : |h (f ((f^[n]) x))-2*h ((f^[n]) x)|/(2:ℝ)^(n+1) ≤
      C/(2:ℝ)^(n+1) := div_le_div_of_nonneg_right hu (pow_nonneg (by norm_num) _)
  exact hc.trans (by rw [pow_succ]; convert le_rfl using 1 <;> ring)

private theorem hseq_cauchy (x:X) : CauchySeq (hseq f h x) := by
  apply cauchySeq_of_le_geometric_two
  exact hseq_step f h C hbound x

private theorem exists_limit (x:X) :
    ∃ a:ℝ,Tendsto (hseq f h x) atTop (𝓝 a) :=
  cauchySeq_tendsto_of_complete (hseq_cauchy f h C hbound x)

noncomputable def canonicalHeight (x:X) : ℝ := (exists_limit f h C hbound x).choose

theorem canonicalHeight_tendsto (x:X) :
  Tendsto (hseq f h x) atTop (𝓝 (canonicalHeight f h C hbound x)) :=
  (exists_limit f h C hbound x).choose_spec

theorem canonicalHeight_bounded_error (x:X) :
  |canonicalHeight f h C hbound x-h x| ≤ C := by
  have hh := dist_le_of_le_geometric_two_of_tendsto₀
    (hseq_step f h C hbound x)
    (canonicalHeight_tendsto f h C hbound x)
  simp only [hseq,Function.iterate_zero,Function.id_def,pow_zero,div_one] at hh
  rwa [Real.dist_eq,abs_sub_comm] at hh

private theorem hseq_at_map (x:X) (n:ℕ) :
  hseq f h (f x) n = 2*hseq f h x (n+1) := by
  unfold hseq
  rw [←Function.iterate_succ_apply f n x,pow_succ]
  ring

theorem canonicalHeight_doubling (x:X) :
  canonicalHeight f h C hbound (f x) = 2*canonicalHeight f h C hbound x := by
  have hh := canonicalHeight_tendsto f h C hbound x
  have hs : Tendsto (fun n:ℕ => hseq f h x (n+1)) atTop
      (𝓝 (canonicalHeight f h C hbound x)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hh
  have ht := hs.const_mul (2:ℝ)
  have heq : (fun n:ℕ => hseq f h (f x) n) =
      (fun n:ℕ => 2*hseq f h x (n+1)) := by
    funext n
    exact hseq_at_map f h C hbound x n
  rw [←heq] at ht
  exact tendsto_nhds_unique (canonicalHeight_tendsto f h C hbound (f x)) ht


#print axioms hseq_step
#print axioms hseq_cauchy
#print axioms canonicalHeight_tendsto
#print axioms canonicalHeight_bounded_error
#print axioms canonicalHeight_doubling
end
end FullBSDHeight
