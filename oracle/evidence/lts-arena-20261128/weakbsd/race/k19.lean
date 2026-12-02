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

#print axioms no_class2
#print axioms no_class10
