import ZeroFreeFour
import ZeroFreeFive
import EllipticZeroFree
/-!
SOLVE campaign III: explicit zero-free half-planes for every genuine
elliptic Hasse-Weil L-series over Q from a CERTIFIED universal
quadratic coefficient bound. Bounds:
  Re(s)>=4 : |L_E(s)-1|<1
  Re(s)>=5 : |L_E(s)-1|<1/2
  Re(s)>=6 : |L_E(s)-1|<1/2 (stronger numerical possible)
This is a nontrivial OPEN-region theorem, not BSD central rank equality.
-/
namespace GPT6Campaign3
open Complex

private theorem coeff_bound_all
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∀ n : ℕ, ‖(((↑) ∘ E.LFunction) n : ℂ)‖ ≤ (n:ℝ)^2 := by
  intro n
  change ‖(E.LFunction n : ℂ)‖ ≤ (n:ℝ)^2
  simpa only [Complex.norm_intCast] using
    FearlessGlobal.elliptic_coefficient_bound E n

private theorem coeff_one
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    (((↑) ∘ E.LFunction) 1 : ℂ) = 1 := by
  change (E.LFunction 1:ℂ) = 1
  rw [GPT6WeakBSD.elliptic_LFunction_coeff_one]
  norm_num

theorem elliptic_uniform_disk_four
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (4:ℝ) ≤ s.re) :
    ‖E.LSeries s - 1‖ < (1:ℝ) := by
  simpa [WeierstrassCurve.LSeries] using
    normalized_quadratic_dirichlet_zero_free_four
      (((↑) ∘ E.LFunction) : ℕ → ℂ) (coeff_one E)
      (coeff_bound_all E) s hs

theorem elliptic_uniform_disk_five
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (5:ℝ) ≤ s.re) :
    ‖E.LSeries s - 1‖ < (1/2:ℝ) := by
  simpa [WeierstrassCurve.LSeries] using
    normalized_quadratic_dirichlet_zero_free_five
      (((↑) ∘ E.LFunction) : ℕ → ℂ) (coeff_one E)
      (coeff_bound_all E) s hs

theorem elliptic_LSeries_positive_real_part_right_halfplane
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (4:ℝ) ≤ s.re) :
    0 < (E.LSeries s).re := by
  have hd := elliptic_uniform_disk_four E s hs
  have hr := Complex.re_le_norm (1 - E.LSeries s)
  have he : ‖1 - E.LSeries s‖ < 1 := by
    rwa [norm_sub_rev]
  simp only [sub_re, one_re] at hr
  linarith

theorem elliptic_LSeries_nonzero_four
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (s : ℂ) (hs : (4:ℝ) ≤ s.re) :
    E.LSeries s ≠ 0 := by
  intro hz
  have hr := elliptic_LSeries_positive_real_part_right_halfplane E s hs
  rw [hz] at hr
  norm_num at hr

theorem elliptic_meromorphic_continuation_nonzero_four
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (s : ℂ) (hs : (4:ℝ) ≤ s.re) :
    L s ≠ 0 := by
  rw [hL.2 s (by linarith : (3/2:ℝ) < s.re)]
  exact elliptic_LSeries_nonzero_four E s hs

#print axioms elliptic_uniform_disk_four
#print axioms elliptic_uniform_disk_five
#print axioms elliptic_LSeries_positive_real_part_right_halfplane
#print axioms elliptic_LSeries_nonzero_four
#print axioms elliptic_meromorphic_continuation_nonzero_four
end GPT6Campaign3
