
/- /solve#3 step 11: the MERGE wall's finiteness spine: every norm fiber {X²+Y² = k} is finite (inside the box
[-k,k]²), so every fiber tsum in famF_closed_even' / hcQ is a finite sum (summability free). -/
theorem norm_fiber_finite (k : ℕ) : {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (k : ℤ)}.Finite := by
  refine (Set.finite_Icc ((-(k : ℤ)), (-(k : ℤ))) ((k : ℤ), (k : ℤ))).subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  have h1 : p.1 ^ 2 ≤ (k : ℤ) := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ (k : ℤ) := by nlinarith [sq_nonneg p.1]
  have a1 : |p.1| ≤ (k : ℤ) := by nlinarith [sq_abs p.1, abs_nonneg p.1, Int.le_self_sq |p.1|]
  have a2 : |p.2| ≤ (k : ℤ) := by nlinarith [sq_abs p.2, abs_nonneg p.2, Int.le_self_sq |p.2|]
  rw [abs_le] at a1 a2
  exact ⟨⟨a1.1, a2.1⟩, ⟨a1.2, a2.2⟩⟩

/-- hcQ's index type is finite: the normalized fiber sits inside the norm fiber. -/
theorem hcQ_fiber_finite (k : ℕ) : Finite {p : ℤ × ℤ // normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k} := by
  have hf := (norm_fiber_finite k).subset (show {p : ℤ × ℤ | normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k} ⊆
    {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (k : ℤ)} from fun p hp => hp.2)
  exact hf.to_subtype

/-- every block fiber is finite too (2·norm = m). -/
theorem blockFiber_finite (N : ℕ) (i : ℤ × ℤ) (m : ℕ) : Finite (blockFiber N i m) := by
  have hf := (norm_fiber_finite (m / 2)).subset (show {p : ℤ × ℤ | p.1 % (N : ℤ) = i.1 ∧ p.2 % (N : ℤ) = i.2 ∧
      2 * (p.1 ^ 2 + p.2 ^ 2) = (m : ℤ)} ⊆ {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = ((m / 2 : ℕ) : ℤ)} from by
    intro p hp
    obtain ⟨_, _, h3⟩ := hp
    show p.1 ^ 2 + p.2 ^ 2 = ((m / 2 : ℕ) : ℤ)
    omega)
  exact hf.to_subtype

#print axioms norm_fiber_finite
#print axioms hcQ_fiber_finite
#print axioms blockFiber_finite
