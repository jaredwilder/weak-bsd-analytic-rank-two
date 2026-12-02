

/-! GAP A piece 25: T enumerates the Normd residue classes mod 20 exactly once, with weight χ₅(r1²+r2²). -/

def chi5n (n : ℕ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

theorem T_residue : ∀ r1 < 20, ∀ r2 < 20,
    (T.map (fun t => if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0)).sum =
      (if r1 % 2 = 1 ∧ r2 % 2 = 0 ∧ (r1 + r2) % 4 = 1 then chi5n (r1 ^ 2 + r2 ^ 2) else 0) := by
  decide

#print axioms T_residue
