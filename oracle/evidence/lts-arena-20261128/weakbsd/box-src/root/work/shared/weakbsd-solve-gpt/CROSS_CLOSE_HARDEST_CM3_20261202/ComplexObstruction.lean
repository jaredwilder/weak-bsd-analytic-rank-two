import BranchPoint
import K71Conjugation
/-! Genuine Archimedean obstruction: two nonzero 3-torsion x-coordinate
branches on j=1728 E cannot BOTH be fixed by complex conjugation,
because 3 x_plus^2 x_minus^2 = - n^4. -/
namespace CrossCloseCM3
open GPT62Morning WeierstrassCurve WeierstrassCurve.Affine CrossCloseThree
noncomputable section
set_option maxHeartbeats 1500000

theorem complex_two_real_squares_impossible (a b c:ℂ)
    (ha:star a=a) (hb:star b=b) (hc:star c=c) (hc0:c≠0)
    (h:(3:ℂ)*(a^2*b^2)=-(c^4)) : False := by
  obtain ⟨ar,har⟩ := Complex.conj_eq_iff_real.mp (by
    simpa only [Complex.star_def] using ha)
  obtain ⟨br,hbr⟩ := Complex.conj_eq_iff_real.mp (by
    simpa only [Complex.star_def] using hb)
  obtain ⟨cr,hcr⟩ := Complex.conj_eq_iff_real.mp (by
    simpa only [Complex.star_def] using hc)
  have hc0' : cr≠0 := by
    intro hz
    apply hc0
    rw [hcr,hz]
    norm_num
  have he : (3:ℝ)*(ar^2*br^2)=-(cr^4) := by
    rw [har,hbr,hcr] at h
    exact_mod_cast h
  have hnon : 0≤ar^2*br^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcrsq : 0 < cr^2 := sq_pos_of_ne_zero hc0'
  have hp : 0 < cr^4 := by
    calc
      0 < (cr^2)^2 := pow_pos hcrsq 2
      _ = cr^4 := by ring
  nlinarith

#print axioms complex_two_real_squares_impossible
end
end CrossCloseCM3
