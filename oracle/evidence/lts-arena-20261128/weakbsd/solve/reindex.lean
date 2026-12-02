import Mathlib

/-- the Normd predicate of E32Close, verbatim. -/
def NormdR (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1
instance (x y : ℤ) : Decidable (NormdR x y) := by unfold NormdR; infer_instance

noncomputable def S5R : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 20).filter (fun i => NormdR i.1 i.2)

noncomputable def T1 : Finset (ℤ × ℤ) := (Finset.range 5 ×ˢ Finset.range 5).image (fun p : ℕ × ℕ => (4 * (p.2 : ℤ) + 1, 4 * (p.1 : ℤ)))
noncomputable def T2 : Finset (ℤ × ℤ) := (Finset.range 5 ×ˢ Finset.range 5).image (fun p : ℕ × ℕ => ((4 * (p.2 : ℤ) + 19) % 20, 4 * (p.1 : ℤ) + 2))

theorem S5R_eq : S5R = T1 ∪ T2 := by decide

theorem T12_disj : Disjoint T1 T2 := by decide

/-- REINDEX: the 50 Normd residues mod 20 are the race session's two j,l < 5 families (odd coordinate 4l+1 with
    even 4j, and 4l+19 ≡ 4l-1 with even 4j+2), for any summand g. -/
theorem S5R_reindex (g : ℤ → ℤ → ℝ) :
    ∑ i ∈ S5R, g i.1 i.2 =
      (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5, g (4 * (l : ℤ) + 1) (4 * (j : ℤ))) +
      (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5, g ((4 * (l : ℤ) + 19) % 20) (4 * (j : ℤ) + 2)) := by
  rw [S5R_eq, Finset.sum_union T12_disj, T1, T2, Finset.sum_image, Finset.sum_image, Finset.sum_product,
    Finset.sum_product]
  · intro a ha b hb h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  · intro a ha b hb h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [Prod.mk.injEq] at h
    ext <;> omega

#print axioms S5R_reindex
