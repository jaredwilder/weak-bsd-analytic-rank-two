

/- COWBOY R6: δ_IMAGE - every δ(P) lies in an explicit 15-element set S (sign cut + the conic cut). -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

theorem sq25 : sq (25 : ℚ) = sq 1 := by
  rw [show (25 : ℚ) = 1 * 5 ^ 2 by norm_num, sq_scale 1 5 one_ne_zero (by norm_num)]
theorem sqm25 : sq (-25 : ℚ) = sq (-1) := by
  rw [show (-25 : ℚ) = -1 * 5 ^ 2 by norm_num, sq_scale (-1) 5 (by norm_num) (by norm_num)]
theorem sq50 : sq (50 : ℚ) = sq 2 := by
  rw [show (50 : ℚ) = 2 * 5 ^ 2 by norm_num, sq_scale 2 5 (by norm_num) (by norm_num)]
theorem sqm50 : sq (-50 : ℚ) = sq (-2) := by
  rw [show (-50 : ℚ) = -2 * 5 ^ 2 by norm_num, sq_scale (-2) 5 (by norm_num) (by norm_num)]

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 1, sq 5), (sq 1, sq 10), (sq 5, sq 1), (sq 5, sq 2), (sq 5, sq 5), (sq 5, sq 10),
   (sq (-1), sq (-1)), (sq (-1), sq (-2)), (sq (-1), sq (-5)), (sq (-1), sq (-10)),
   (sq (-5), sq (-1)), (sq (-5), sq (-2)), (sq (-5), sq (-5)), (sq (-5), sq (-10))].toFinset

theorem S_card : S.card ≤ 15 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

theorem div25 (g : ℤ) (hg : g ∣ 25) : g = 1 ∨ g = -1 ∨ g = 5 ∨ g = -5 ∨ g = 25 ∨ g = -25 := by
  have hb : g.natAbs ≤ 25 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -25 ≤ g := by omega
  have h2 : g ≤ 25 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

theorem div50 (g : ℤ) (hg : g ∣ 50) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 ∨ g = 5 ∨ g = -5 ∨ g = 10 ∨
    g = -10 ∨ g = 25 ∨ g = -25 ∨ g = 50 ∨ g = -50 := by
  have hb : g.natAbs ≤ 50 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -50 ≤ g := by omega
  have h2 : g ≤ 50 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 4000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 5)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx5 : x ≠ 5 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hprod : 0 ≤ x * (x - 5) * (x + 5) := by nlinarith [sq_nonneg y]
  have hA : 0 < x → 0 < x - 5 := by
    intro hx; by_contra hc; push_neg at hc
    have : x - 5 < 0 := lt_of_le_of_ne hc (sub_ne_zero.2 hx5)
    have h1 : x * (x - 5) < 0 := mul_neg_of_pos_of_neg hx this
    have h2 : x * (x - 5) * (x + 5) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  have hB : 0 < x - 5 → 0 < x := by intro h; linarith
  obtain ⟨g1, hg1, r1, hr1, hx1⟩ := E5Img.first_coord x y he hy
  obtain ⟨g2, hg2, r2, hr2, hx2⟩ := E5Img.second_coord x y he hy
  have p1 : 0 < r1 ^ 2 := by positivity
  have p2 : 0 < r2 ^ 2 := by positivity
  have g10 : (g1 : ℚ) ≠ 0 := by
    have : g1 ≠ 0 := by rintro rfl; norm_num at hg1
    exact_mod_cast this
  have g20 : (g2 : ℚ) ≠ 0 := by
    have : g2 ≠ 0 := by rintro rfl; norm_num at hg2
    exact_mod_cast this
  rw [hx2, hx1, sq_scale _ _ g10 hr1, sq_scale _ _ g20 hr2]
  rcases div25 g1 hg1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases div50 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  push_cast at hx1 hx2 ⊢ <;>
  first
  | (simp only [sq25, sqm25, sq50, sqm50, S]; simp; done)
  | (exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith)
  | (exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith)
  | (exfalso; exact no_rat_conic r1 r2 (by linarith))
  | (exfalso; exact no_rat_conic (5 * r1) r2 (by linarith))
  | (exfalso; exact no_rat_conic r1 (5 * r2) (by linarith))
  | (exfalso; exact no_rat_conic (5 * r1) (5 * r2) (by linarith))

end E5D

#print axioms E5D.image_generic
#print axioms E5D.S_card
