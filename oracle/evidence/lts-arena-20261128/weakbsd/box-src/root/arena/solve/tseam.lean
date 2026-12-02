import Mathlib

/-- race ga16/ga11 table, verbatim -/
def T : List (ℤ × ℕ × ℕ) := [(1, 0, 1), (0, 2, 19), (0, 0, 5), (-1, 2, 3), (1, 0, 9), (-1, 2, 7), (1, 0, 13), (0, 2, 11), (1, 0, 17), (1, 2, 15), (-1, 4, 1), (-1, 6, 19), (1, 4, 5), (0, 6, 3), (-1, 4, 9), (0, 6, 7), (0, 4, 13), (-1, 6, 11), (0, 4, 17), (1, 6, 15), (0, 8, 1), (1, 10, 19), (1, 8, 5), (1, 10, 3), (0, 8, 9), (1, 10, 7), (-1, 8, 13), (1, 10, 11), (-1, 8, 17), (0, 10, 15), (0, 12, 1), (-1, 14, 19), (1, 12, 5), (0, 14, 3), (0, 12, 9), (0, 14, 7), (-1, 12, 13), (-1, 14, 11), (-1, 12, 17), (1, 14, 15), (-1, 16, 1), (0, 18, 19), (1, 16, 5), (-1, 18, 3), (-1, 16, 9), (-1, 18, 7), (0, 16, 13), (0, 18, 11), (0, 16, 17), (1, 18, 15)]

/-- E32Close Normd and the worker's E5L weights, verbatim -/
def NormdR (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1
instance (x y : ℤ) : Decidable (NormdR x y) := by unfold NormdR; infer_instance
def chi5Z (n : ℤ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0
def W5R (r q : ℤ) : ℤ := if NormdR r q then chi5Z (r ^ 2 + q ^ 2) else 0
noncomputable def S5R : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 20).filter (fun i => NormdR i.1 i.2)

theorem T_weights : ∀ t ∈ T, t.1 = W5R (t.2.2 : ℤ) (t.2.1 : ℤ) := by decide
theorem T_set : S5R = (T.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).toFinset := by decide
theorem T_nodup : (T.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).Nodup := by decide

/-- THE T-LIST / S5 SEAM: the race kernel's 50-entry table is the worker's W5-weighted S5 (odd shift first), for any
    summand g. Applies to both the even/odd side (F) and the cos/sin side (G). -/
theorem T_S5_seam (g : ℤ → ℤ → ℂ) :
    (T.map (fun t => (t.1 : ℂ) * g (t.2.2 : ℤ) (t.2.1 : ℤ))).sum = ∑ i ∈ S5R, (W5R i.1 i.2 : ℂ) * g i.1 i.2 := by
  rw [T_set, List.sum_toFinset _ T_nodup, List.map_map]
  congr 1

#print axioms T_S5_seam
