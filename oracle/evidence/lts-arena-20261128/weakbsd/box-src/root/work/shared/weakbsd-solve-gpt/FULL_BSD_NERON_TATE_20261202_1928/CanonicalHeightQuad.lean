import CanonicalHeightDirect
import AllEllipticHeightParallelogram
/-! True exponent-4 canonical height completion. For a true quadratic
height distortion |h(2P)-4h(P)|<=C, define the 4^-n normalized limit,
prove exact quadratic scaling and global distance from naive height.
Actual elliptic point specialization is in the next production module. -/
namespace FullBSDNT
open Filter
open scoped Topology
set_option maxHeartbeats 1500000
noncomputable section
variable {X:Type*} (f:X→X) (h:X→ℝ) (C:ℝ)
variable (hbound : ∀ x:X, |h (f x)-4*h x|≤C)
include hbound

private def qseq (x:X) (n:ℕ) : ℝ := h ((f^[n]) x)/(4:ℝ)^n

private theorem qseq_step (x:X) (n:ℕ) :
  dist (qseq f h x n) (qseq f h x (n+1)) ≤
     (C/4)*(1/4:ℝ)^n := by
  have hu:=hbound ((f^[n]) x)
  have he : (f^[n+1]) x = f ((f^[n]) x) := Function.iterate_succ_apply' f n x
  dsimp [qseq]
  rw [←Function.iterate_succ_apply f n x,he,Real.dist_eq]
  have hp:0<(4:ℝ)^n := pow_pos (by norm_num) _
  have hd :
    h ((f^[n]) x)/(4:ℝ)^n - h (f ((f^[n]) x))/(4:ℝ)^(n+1) =
       -(h (f ((f^[n]) x))-4*h ((f^[n]) x))/(4:ℝ)^(n+1) := by
    rw [pow_succ]
    field_simp
    ring
  have hpos : 0 < (4:ℝ)^(n+1) := by positivity
  rw [hd,abs_div,abs_neg,abs_of_pos hpos]
  have hc : |h (f ((f^[n]) x))-4*h ((f^[n]) x)|/(4:ℝ)^(n+1) ≤
      C/(4:ℝ)^(n+1) :=
    div_le_div_of_nonneg_right hu (pow_nonneg (by norm_num) _)
  exact hc.trans (by
    rw [pow_succ, one_div_pow]
    convert le_rfl using 1 <;> ring)

private theorem qseq_cauchy (x:X) : CauchySeq (qseq f h x) := by
  apply cauchySeq_of_le_geometric (1/4:ℝ) (C/4) (by norm_num)
  exact qseq_step f h C hbound x

private theorem qseq_exists_limit (x:X) :
    ∃ a:ℝ,Tendsto (qseq f h x) atTop (𝓝 a) :=
  cauchySeq_tendsto_of_complete (qseq_cauchy f h C hbound x)

noncomputable def canonicalHeight4 (x:X) : ℝ :=
  (qseq_exists_limit f h C hbound x).choose

theorem canonicalHeight4_tendsto (x:X) :
  Tendsto (qseq f h x) atTop (𝓝 (canonicalHeight4 f h C hbound x)) :=
  (qseq_exists_limit f h C hbound x).choose_spec

theorem canonicalHeight4_bounded_error (x:X) :
  |canonicalHeight4 f h C hbound x -h x| ≤ C/3 := by
  have hh := dist_le_of_le_geometric_of_tendsto₀ (1/4:ℝ) (C/4)
      (by norm_num)
      (qseq_step f h C hbound x)
      (canonicalHeight4_tendsto f h C hbound x)
  simp only [qseq, Function.iterate_zero,Function.id_def,pow_zero,div_one] at hh
  rw [Real.dist_eq,abs_sub_comm] at hh
  convert hh using 1 <;> ring

private theorem qseq_at_map (x:X) (n:ℕ) :
  qseq f h (f x) n = 4*qseq f h x (n+1) := by
  unfold qseq
  rw [←Function.iterate_succ_apply f n x,pow_succ]
  ring

theorem canonicalHeight4_doubling (x:X) :
  canonicalHeight4 f h C hbound (f x) = 4*canonicalHeight4 f h C hbound x := by
  have hh := canonicalHeight4_tendsto f h C hbound x
  have hs : Tendsto (fun n:ℕ => qseq f h x (n+1)) atTop
      (𝓝 (canonicalHeight4 f h C hbound x)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hh
  have ht := hs.const_mul (4:ℝ)
  have heq : (fun n:ℕ => qseq f h (f x) n) =
      (fun n:ℕ => 4*qseq f h x (n+1)) := by
    funext n
    exact qseq_at_map f h C hbound x n
  rw [←heq] at ht
  exact tendsto_nhds_unique (canonicalHeight4_tendsto f h C hbound (f x)) ht

#print axioms canonicalHeight4_tendsto
#print axioms canonicalHeight4_bounded_error
#print axioms canonicalHeight4_doubling
end
end FullBSDNT
