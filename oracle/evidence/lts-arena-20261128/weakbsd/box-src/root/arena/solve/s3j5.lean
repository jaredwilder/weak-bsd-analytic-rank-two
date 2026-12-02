import Mathlib

/-! /solve run 3 step 4 (/thinkbigger): stop proving ring identities, build the DESCENT FRAME itself.
A minus-Fermat solution exists ⇒ a minimal one (least |x|) exists. This is the induction spine every
branch of the descent plugs into. -/

def FermatMinus (x y z : ℤ) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 - y ^ 4 = z ^ 2

def FermatMinus.Minimal (x y z : ℤ) : Prop :=
  FermatMinus x y z ∧ ∀ x1 y1 z1 : ℤ, FermatMinus x1 y1 z1 → x.natAbs ≤ x1.natAbs

theorem FermatMinus.exists_minimal {x y z : ℤ} (h : FermatMinus x y z) :
    ∃ x0 y0 z0, FermatMinus.Minimal x0 y0 z0 := by
  classical
  let S : Set ℕ := {n | ∃ x1 y1 z1 : ℤ, FermatMinus x1 y1 z1 ∧ x1.natAbs = n}
  have hS : S.Nonempty := ⟨x.natAbs, x, y, z, h, rfl⟩
  obtain ⟨x0, y0, z0, h0, hx0⟩ := Nat.sInf_mem hS
  refine ⟨x0, y0, z0, h0, fun x1 y1 z1 h1 => ?_⟩
  rw [hx0]
  exact Nat.sInf_le ⟨x1, y1, z1, h1, rfl⟩

/-- The close of the descent, stated: no minimal solution exists ⇒ no solution at all. -/
theorem not_fermatMinus_of_no_minimal (hno : ∀ x y z, ¬ FermatMinus.Minimal x y z)
    {x y z : ℤ} : ¬ FermatMinus x y z := fun h => by
  obtain ⟨a, b, c, hm⟩ := FermatMinus.exists_minimal h
  exact hno a b c hm

/-! /solve run 3 step 5 (/jspace): descent rung 1 - a minimal solution is coprime. -/
theorem FermatMinus.coprime_of_minimal {x y z : ℤ} (hm : FermatMinus.Minimal x y z) :
    Int.gcd x y = 1 := by
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  by_contra hne
  have hp : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left y hx
  have hn1 : 1 < Int.gcd x y := by omega
  obtain ⟨a, hax⟩ := Int.gcd_dvd_left x y
  obtain ⟨b, hby⟩ := Int.gcd_dvd_right x y
  generalize hdef : ((Int.gcd x y : ℕ) : ℤ) = d at hax hby
  have hd1 : 1 < d := by rw [← hdef]; exact_mod_cast hn1
  have hd0 : 0 < d := by omega
  subst hax hby
  have h4 : (d ^ 2) ^ 2 ∣ z ^ 2 := ⟨a ^ 4 - b ^ 4, by rw [← h]; ring⟩
  obtain ⟨c, rfl⟩ : d ^ 2 ∣ z := (Int.pow_dvd_pow_iff two_ne_zero).1 h4
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hb : b ≠ 0 := by rintro rfl; simp at hy
  have hc : c ≠ 0 := by rintro rfl; simp at hz
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero _ hd0.ne'
  have hsol : a ^ 4 - b ^ 4 = c ^ 2 := by
    apply mul_left_cancel₀ hd4
    linear_combination h
  have hle := hmin a b c ⟨ha, hb, hc, hsol⟩
  rw [Int.natAbs_mul] at hle
  have hdn : 1 < d.natAbs := by omega
  have han : 0 < a.natAbs := Int.natAbs_pos.2 ha
  nlinarith
