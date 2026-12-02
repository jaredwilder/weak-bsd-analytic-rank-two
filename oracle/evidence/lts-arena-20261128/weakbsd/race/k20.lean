import Mathlib
/-! KBK process r19: the descent classes 2 and 10 of y² = x³ + 100x are EMPTY. x = 2s²/e² forces
w² = 2s⁴ + 50e⁴, and x = 10s²/e² forces w² = 10s⁴ + 10e⁴, with s, e not both even; both are impossible mod 32
(squares mod 32 ∈ {0,1,4,9,16,17,25}; the right sides land in {2,18,20} resp. {10,20}). So α(W) ⊆ {1, 5}. -/

theorem sq_mod32 : ∀ c : ZMod 32, c ^ 2 ∈ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide

theorem rhs2_mod32 : ∀ a b : ZMod 32, a.val % 2 = 1 ∨ b.val % 2 = 1 →
    (2 * a ^ 4 + 50 * b ^ 4) ∈ ({2, 18, 20} : Finset (ZMod 32)) := by decide

theorem rhs10_mod32 : ∀ a b : ZMod 32, a.val % 2 = 1 ∨ b.val % 2 = 1 →
    (10 * a ^ 4 + 10 * b ^ 4) ∈ ({10, 20} : Finset (ZMod 32)) := by decide

theorem disj2 : ∀ x : ZMod 32, x ∈ ({2, 18, 20} : Finset (ZMod 32)) →
    x ∉ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide

theorem disj10 : ∀ x : ZMod 32, x ∈ ({10, 20} : Finset (ZMod 32)) →
    x ∉ ({0, 1, 4, 9, 16, 17, 25} : Finset (ZMod 32)) := by decide

theorem odd_val32 (s : ℤ) (hs : s % 2 = 1) : (s : ZMod 32).val % 2 = 1 := by
  have h := ZMod.val_intCast (n := 32) s
  omega

theorem no_class2 (s e w : ℤ) (h : w ^ 2 = 2 * s ^ 4 + 50 * e ^ 4) (hpar : s % 2 = 1 ∨ e % 2 = 1) : False := by
  have hc : ((w : ZMod 32)) ^ 2 = 2 * (s : ZMod 32) ^ 4 + 50 * (e : ZMod 32) ^ 4 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 32) h
  have hp : (s : ZMod 32).val % 2 = 1 ∨ (e : ZMod 32).val % 2 = 1 := hpar.imp (odd_val32 s) (odd_val32 e)
  have h1 := sq_mod32 (w : ZMod 32)
  rw [hc] at h1
  exact disj2 _ (rhs2_mod32 _ _ hp) h1

theorem no_class10 (s e w : ℤ) (h : w ^ 2 = 10 * s ^ 4 + 10 * e ^ 4) (hpar : s % 2 = 1 ∨ e % 2 = 1) : False := by
  have hc : ((w : ZMod 32)) ^ 2 = 10 * (s : ZMod 32) ^ 4 + 10 * (e : ZMod 32) ^ 4 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 32) h
  have hp : (s : ZMod 32).val % 2 = 1 ∨ (e : ZMod 32).val % 2 = 1 := hpar.imp (odd_val32 s) (odd_val32 e)
  have h1 := sq_mod32 (w : ZMod 32)
  rw [hc] at h1
  exact disj10 _ (rhs10_mod32 _ _ hp) h1


/-- KBK process r20: wire the classes to the curve. If x = m/e² on y² = x³ + 100x has m = 2s² (resp. 10s²)
with m, e coprime, the curve equation produces the impossible quartic of no_class2 (resp. no_class10). -/
theorem odd_of_coprime_even {m e : ℤ} (hco : IsCoprime m e) (hm : (2 : ℤ) ∣ m) : e % 2 = 1 := by
  by_contra hne
  have h2e : (2 : ℤ) ∣ e := by omega
  have := hco.isUnit_of_dvd' hm h2e
  rcases Int.isUnit_iff.1 this with h | h <;> omega

theorem class2_empty (s e Y : ℤ) (hs : s ≠ 0) (hco : IsCoprime (2 * s ^ 2) e)
    (h : Y ^ 2 = 2 * s ^ 2 * ((2 * s ^ 2) ^ 2 + 100 * e ^ 4)) : False := by
  have he := odd_of_coprime_even hco ⟨s ^ 2, rfl⟩
  have hY : (2 * s) ^ 2 ∣ Y ^ 2 := ⟨2 * s ^ 4 + 50 * e ^ 4, by rw [h]; ring⟩
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hY
  have h2s : (2 * s) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hs)
  have hw2 : w ^ 2 = 2 * s ^ 4 + 50 * e ^ 4 := by
    have e2 : (2 * s) ^ 2 * w ^ 2 = (2 * s) ^ 2 * (2 * s ^ 4 + 50 * e ^ 4) := by
      rw [← mul_pow, ← hw, h]; ring
    exact mul_left_cancel₀ h2s e2
  exact no_class2 s e w hw2 (Or.inr he)

theorem class10_empty (s e Y : ℤ) (hs : s ≠ 0) (hco : IsCoprime (10 * s ^ 2) e)
    (h : Y ^ 2 = 10 * s ^ 2 * ((10 * s ^ 2) ^ 2 + 100 * e ^ 4)) : False := by
  have he := odd_of_coprime_even hco ⟨5 * s ^ 2, by ring⟩
  have hY : (10 * s) ^ 2 ∣ Y ^ 2 := ⟨10 * s ^ 4 + 10 * e ^ 4, by rw [h]; ring⟩
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hY
  have h2s : (10 * s) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hs)
  have hw2 : w ^ 2 = 10 * s ^ 4 + 10 * e ^ 4 := by
    have e2 : (10 * s) ^ 2 * w ^ 2 = (10 * s) ^ 2 * (10 * s ^ 4 + 10 * e ^ 4) := by
      rw [← mul_pow, ← hw, h]; ring
    exact mul_left_cancel₀ h2s e2
  exact no_class10 s e w hw2 (Or.inr he)

#print axioms class2_empty
#print axioms class10_empty
