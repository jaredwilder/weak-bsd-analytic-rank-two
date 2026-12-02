import Mathlib
/-! KBK r1: the S5/W5 seam lemmas against VERBATIM copies of the peer's E5L definitions (standalone pre-fire). -/

def Normd (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1
instance (x y : ℤ) : Decidable (Normd x y) := by unfold Normd; infer_instance

namespace E5L
def chi5Z (n : ℤ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0
def W5 (r q : ℤ) : ℤ := if Normd r q then chi5Z (r ^ 2 + q ^ 2) else 0
def S5 : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 20).filter (fun i => Normd i.1 i.2)
end E5L

def NormdR (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1
instance (x y : ℤ) : Decidable (NormdR x y) := by unfold NormdR; infer_instance
def chi5ZR (n : ℤ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1
def W5R (r q : ℤ) : ℤ := if NormdR r q then chi5ZR (r ^ 2 + q ^ 2) else 0
noncomputable def S5R : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 20).filter (fun i => NormdR i.1 i.2)

theorem S5R_eq : S5R = E5L.S5 := by
  ext i; simp [S5R, E5L.S5, NormdR, Normd]

theorem chi5ZR_eq (n : ℤ) : chi5ZR n = E5L.chi5Z n := by
  unfold chi5ZR E5L.chi5Z
  split_ifs <;> omega

theorem W5R_eq (r q : ℤ) : W5R r q = E5L.W5 r q := by
  unfold W5R E5L.W5
  have : NormdR r q ↔ Normd r q := Iff.rfl
  by_cases h : Normd r q
  · rw [if_pos (this.2 h), if_pos h, chi5ZR_eq]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

#print axioms W5R_eq
#print axioms S5R_eq
