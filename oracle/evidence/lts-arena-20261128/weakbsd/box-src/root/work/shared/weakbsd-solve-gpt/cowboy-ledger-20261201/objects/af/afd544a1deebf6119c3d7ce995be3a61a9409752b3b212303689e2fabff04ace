namespace C27R
open WeierstrassCurve WeierstrassCurve.Affine

theorem int_root (q : ℚ) (a c : ℤ) (h : q ^ 3 + a * q ^ 2 + c = 0) : ∃ n : ℤ, (n : ℚ) = q := by
  have e : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have hz : ((q.num ^ 3 + a * q.num ^ 2 * q.den + c * q.den ^ 3 : ℤ) : ℚ) = 0 := by
    push_cast; rw [e]; linear_combination (q.den : ℚ) ^ 3 * h
  have hz' : q.num ^ 3 + a * q.num ^ 2 * q.den + c * q.den ^ 3 = 0 := by exact_mod_cast hz
  have hd : (q.den : ℤ) ∣ q.num ^ 3 :=
    ⟨-(a * q.num ^ 2 + c * (q.den : ℤ) ^ 2), by linear_combination hz'⟩
  have cop : IsCoprime (q.den : ℤ) q.num := (show IsCoprime q.num (q.den : ℤ) from Int.isCoprime_iff_gcd_eq_one.mpr q.reduced).symm
  have hu := cop.pow_right (n := 3) |>.isUnit_of_dvd' dvd_rfl hd
  have h1 : q.den = 1 := by
    rcases Int.isUnit_iff.1 hu with h | h
    · exact_mod_cast h
    · have : (0:ℤ) < q.den := by exact_mod_cast q.den_pos
      omega
  exact ⟨q.num, Rat.den_eq_one_iff q |>.1 h1⟩

theorem no108 (x : ℚ) (h : x ^ 3 - 108 = 0) : False := by
  obtain ⟨n, rfl⟩ := int_root x 0 (-108) (by push_cast; linear_combination h)
  have hn : n ^ 3 = 108 := by exact_mod_cast (show ((n ^ 3 : ℤ) : ℚ) = 108 by push_cast; linarith)
  have h0 : 0 < n := by by_contra hc; push_neg at hc; nlinarith [sq_nonneg n]
  have h5 : n < 5 := by by_contra hc; push_neg at hc; nlinarith [sq_nonneg n]
  interval_cases n <;> omega

theorem no18 (x : ℚ) (h : x ^ 3 - 18 * x ^ 2 - 108 = 0) : False := by
  obtain ⟨n, rfl⟩ := int_root x (-18) (-108) (by push_cast; linear_combination h)
  have hn : n ^ 3 - 18 * n ^ 2 - 108 = 0 := by
    exact_mod_cast (show ((n ^ 3 - 18 * n ^ 2 - 108 : ℤ) : ℚ) = 0 by push_cast; linarith)
  have h0 : 0 < n := by by_contra hc; push_neg at hc; nlinarith [sq_nonneg n]
  have h5 : n < 19 := by by_contra hc; push_neg at hc; nlinarith [sq_nonneg n]
  interval_cases n <;> omega

theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 - 27) : x = 3 ∧ y = 0 := by
  by_cases hy : y = 0
  · refine ⟨?_, hy⟩
    subst hy
    have : (x - 3) * ((x + 3/2) ^ 2 + 27/4) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · nlinarith [sq_nonneg (x + 3/2)]
  · exfalso
    have hx : x ≠ 0 := by
      rintro rfl; nlinarith [sq_nonneg y]
    have hY : (y * (x ^ 3 + 216) / (27 * x ^ 3)) ^ 2 = ((x ^ 3 - 108) / (9 * x ^ 2)) ^ 3 + 1 := by
      rw [div_pow, mul_pow, h]; field_simp; ring
    rcases C36D.rat_points _ _ hY with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [div_eq_iff (by positivity)] at h1
      have : (x - 3) * (x + 6) ^ 2 = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h2 | h2
      · apply hy; have : x = 3 := by linarith
        subst this; nlinarith [sq_nonneg y]
      · have : x = -6 := by nlinarith [pow_eq_zero_iff (n := 2) (a := x + 6) two_ne_zero |>.1 h2]
        subst this; nlinarith [sq_nonneg y]
    · rw [div_eq_iff (by positivity)] at h1
      exact no108 x (by linear_combination h1)
    · rw [div_eq_iff (by positivity)] at h1
      exact no18 x (by linear_combination h1)

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 0, -27⟩ : WeierstrassCurve ℚ).toAffine

def S : Finset (Option (ℚ × ℚ)) := {none, some (3, 0)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      obtain ⟨rfl, rfl⟩ := rat_points x y (by linear_combination he)
      simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end C27R

