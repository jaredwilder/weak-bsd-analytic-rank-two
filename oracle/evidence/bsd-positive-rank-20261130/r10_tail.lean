
/- /solve step 5: THE FROZEN INFINITE-FAMILY TARGET. Infinitely many n for which E_n : y² = x³ - n²x has
rank 1 AND satisfies weak BSD (E_n, E_m non-isogenous for distinct squarefree n, m: distinct conductors). -/

/-- the three walls for one n, as one predicate. -/
def FamilyWalls (n : ℚ) : Prop :=
  ∃ (P : WeakFEPair ℂ) (F : ℝ → ℝ) (G : ℂ → ℂ), P.g = P.f ∧ P.f₀ = 0 ∧ P.g₀ = 0 ∧ P.k = 2 ∧ P.ε = -1 ∧
    (∀ x, P.f x = (F x : ℂ)) ∧ 0 < (∫ x in Ioi (1 : ℝ), Real.log x * F x) ∧ Differentiable ℂ G ∧ G 1 ≠ 0 ∧
    (∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = (CongruentFamily.E n).LSeries s) ∧
    Module.finrank ℤ (CongruentFamily.E n).Point = 1

/-- REDUCTION (proved): every n carrying the walls is a positive-rank weak BSD curve. -/
theorem family_close_of_walls : {n : ℕ | FamilyWalls n} ⊆
    {n : ℕ | Module.finrank ℤ (CongruentFamily.E n).Point = 1 ∧
      WeierstrassCurve.Affine.NumberField.WeakBSD (CongruentFamily.E n)} := by
  rintro n ⟨P, F, G, hfg, h0, hg, hk, he, hF, hI, hG, hG1, hmatch, hrank⟩
  exact ⟨hrank, congruent_family_weakBSD_of_tail n P hfg h0 hg hk he F hF hI hG hG1 hmatch hrank⟩

/-- THE FROZEN TARGET, reduced: infinitely many positive-rank weak BSD curves in the family follow from
infinitely many n carrying the walls. -/
theorem infinite_family_of_walls (h : Set.Infinite {n : ℕ | FamilyWalls n}) :
    Set.Infinite {n : ℕ | Module.finrank ℤ (CongruentFamily.E n).Point = 1 ∧
      WeierstrassCurve.Affine.NumberField.WeakBSD (CongruentFamily.E n)} :=
  h.mono family_close_of_walls

/-- THE GAP (OPEN): infinitely many n carry all three walls. -/
theorem family_walls_infinite : Set.Infinite {n : ℕ | FamilyWalls n} := by
  sorry
