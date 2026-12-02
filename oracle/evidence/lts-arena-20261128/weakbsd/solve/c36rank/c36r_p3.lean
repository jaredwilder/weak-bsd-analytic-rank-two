
namespace C36D

theorem s2 {M E N : ℤ} (hME : IsCoprime M E) (hE : E ≠ 0)
    (h : N ^ 2 = M ^ 4 + 6 * M ^ 2 * E ^ 2 - 3 * E ^ 4) :
    ∃ a b, IsCoprime a b ∧ M ^ 2 = a ^ 4 - 3 * a ^ 2 * b ^ 2 + 3 * b ^ 4 ∧ E ^ 2 = a ^ 2 * b ^ 2 := by
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 → c = a ^ 2 + 3 * b ^ 2 := by
    decide
  have h2 : ((N : ℤ) : ZMod 2) = ((M ^ 2 + 3 * E ^ 2 : ℤ) : ZMod 2) := by
    push_cast; exact key _ _ _ hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = (M ^ 2 + 3 * E ^ 2) - N := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + N)) = 4 * (3 * E ^ 4) := by
    linear_combination (2 * k + (M ^ 2 + 3 * E ^ 2) - N + 2 * N) * e1 - h
  exact core2 hME (three_q1p hME h) (u := k) (v := k + N) (by linarith) (by ring)
    (mul_left_cancel₀ (by norm_num) hp4) hE

theorem s1pre {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0)
    (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    ∃ a b m', IsCoprime a b ∧ m' ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 ∧
      ((m' ^ 2 = 4 * m ^ 2 ∧ e ^ 2 = a ^ 2 * b ^ 2) ∨ (m' ^ 2 = m ^ 2 ∧ e ^ 2 = 4 * (a ^ 2 * b ^ 2))) := by
  have h3 := three_q1 hme h
  rcases Int.emod_two_eq_zero_or_one e with hev | hod
  · obtain ⟨f, rfl⟩ : (2:ℤ) ∣ e := Int.dvd_of_emod_eq_zero hev
    have hf : f ≠ 0 := by rintro rfl; simp at he
    have hz := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at hz
    have key : ∀ a b c : ZMod 2, a ^ 2 = b ^ 4 - 3 * b ^ 2 * (2 * c) ^ 2 + 3 * (2 * c) ^ 4 →
        b ^ 2 - 6 * c ^ 2 = a := by decide
    have h2 : ((m ^ 2 - 6 * f ^ 2 : ℤ) : ZMod 2) = ((n : ℤ) : ZMod 2) := by
      push_cast; exact key _ _ _ hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
    have e1 : 2 * k = n - (m ^ 2 - 6 * f ^ 2) := by push_cast at hk; linarith
    have hp4 : 4 * (k * (k + (m ^ 2 - 6 * f ^ 2))) = 4 * (3 * f ^ 4) := by
      linear_combination (2 * k + n - (m ^ 2 - 6 * f ^ 2) + 2 * (m ^ 2 - 6 * f ^ 2)) * e1 + h
    obtain ⟨a, b, hab, hm, hfab⟩ := core1 (u := k) (v := k + (m ^ 2 - 6 * f ^ 2)) (n := n)
      hme.of_mul_right_right h3 (by ring) (by linarith) (mul_left_cancel₀ (by norm_num) hp4) hf
    exact ⟨a, b, m, hab, hm, Or.inr ⟨rfl, by rw [mul_pow, hfab]; ring⟩⟩
  · have h2e : IsCoprime (2:ℤ) e :=
      (Int.prime_two.irreducible.coprime_iff_not_dvd).2 (by omega)
    have h34 : ¬ (3:ℤ) ∣ 4 * n := by
      intro hd
      rcases Int.prime_three.dvd_or_dvd hd with hd | hd
      · norm_num at hd
      · exact h3 hd
    obtain ⟨a, b, hab, hm, hfab⟩ := core1 (u := 2 * n - (2 * m ^ 2 - 3 * e ^ 2))
      (v := 2 * n + (2 * m ^ 2 - 3 * e ^ 2)) (m := 2 * m) (n := 4 * n)
      (h2e.mul_left hme) h34 (by ring) (by ring) (by linear_combination 4 * h) he
    exact ⟨a, b, 2 * m, hab, hm, Or.inl ⟨by ring, hfab⟩⟩

theorem pm1 {b : ℤ} (hb : b ≠ 0) (h : 0 ≤ 1 + 6 * b ^ 2 - 3 * b ^ 4) : b ^ 2 = 1 := by
  have hb1 : |b| ≤ 1 := by
    by_contra hc
    push_neg at hc
    have : 4 ≤ b ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
    nlinarith
  have := abs_le.mp hb1
  have : b = 1 ∨ b = -1 := by omega
  rcases this with rfl | rfl <;> norm_num

theorem two_le_sq {a : ℤ} (ha : a ≠ 0) (h1 : a ^ 2 ≠ 1) : 2 ≤ a ^ 2 := by
  have : 0 < a ^ 2 := by positivity
  have : 1 ≤ a ^ 2 := this
  exact lt_of_le_of_ne this (Ne.symm h1)

theorem s1 {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0)
    (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    m ^ 2 = e ^ 2 ∨ ∃ s r N : ℤ, IsCoprime s r ∧ N ^ 2 = s ^ 4 + 6 * s ^ 2 * r ^ 2 - 3 * r ^ 4 ∧
      r ≠ 0 ∧ r ^ 2 < e ^ 2 ∧ s ^ 2 ≠ 1 := by
  obtain ⟨a, b, m', hab, hm', hc⟩ := s1pre hme he h
  have he2 : 0 < e ^ 2 := by positivity
  have hab0 : a ≠ 0 ∧ b ≠ 0 := by
    constructor <;> rintro rfl <;> rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2 <;> simp [h2] at he2
  by_cases ha1 : a ^ 2 = 1
  · left
    have hb := pm1 hab0.2 (by rw [show (1:ℤ) = a ^ 4 by nlinarith [ha1]] ; nlinarith [sq_nonneg m', ha1])
    have hm4 : m' ^ 2 = 4 := by
      rw [hm', show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, ha1, hb]; norm_num
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, ha1, hb]; linarith
    · rw [h2, ha1, hb]; linarith
  · right
    have h2a := two_le_sq hab0.1 ha1
    have hb2 : 0 < b ^ 2 := by have := hab0.2; positivity
    refine ⟨a, b, m', hab, ?_, hab0.2, ?_, ha1⟩
    · rw [← hm']
    · rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> nlinarith

theorem q1_desc : ∀ k : ℕ, ∀ m e n : ℤ, e.natAbs = k → e ≠ 0 → IsCoprime m e →
    n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 → m ^ 2 = e ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m e n hk he hme h
  rcases s1 hme he h with h1 | ⟨s, r, N, hsr, hN, hr0, hlt, hs1⟩
  · exact h1
  exfalso
  obtain ⟨a, b, hab, hs2, hr2⟩ := s2 hsr hr0 hN
  have hb0 : b ≠ 0 := by rintro rfl; simp at hr2; exact hr0 hr2
  have ha0 : a ≠ 0 := by rintro rfl; simp at hr2; exact hr0 hr2
  have ha1 : 1 ≤ a ^ 2 := by have : 0 < a ^ 2 := by positivity
                             exact this
  have hble : b ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith [sq_nonneg b]
  have hlt' : b.natAbs < k := by rw [← hk]; exact Int.natAbs_lt_iff_sq_lt.2 (by linarith)
  have hab2 := ih _ hlt' a b s rfl hb0 hab hs2
  have hu : IsUnit a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab2 with h' | h'
    · exact hab.isUnit_of_dvd' dvd_rfl (by rw [h'])
    · exact hab.isUnit_of_dvd' dvd_rfl (by rw [h']; exact neg_dvd.2 dvd_rfl)
  have ha2 : a ^ 2 = 1 := by
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> norm_num
  apply hs1
  rw [hs2, show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, ← hab2, ha2]; norm_num

end C36D
