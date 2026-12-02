
/- /solve#4 step 12 (/thinkbigger): WALL B GLUE - the normalized lattice is the disjoint union of the two
   theta-kernel index sets (A,B) = (4m+1, 4n) and (4m-1, 4n+2); HasSums on the halves give HasSum (latF s). -/
def g1 (nm : ℤ × ℤ) : ℤ × ℤ := (4 * nm.2 + 1, 4 * nm.1)
def g2 (nm : ℤ × ℤ) : ℤ × ℤ := (4 * nm.2 - 1, 4 * nm.1 + 2)

lemma g1_inj : Function.Injective g1 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [g1, Prod.mk.injEq] at h
  ext <;> simp <;> omega

lemma g2_inj : Function.Injective g2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [g2, Prod.mk.injEq] at h
  ext <;> simp <;> omega

lemma normd_mem_ranges {x : ℤ × ℤ} (hN : Normd x.1 x.2) : x ∈ Set.range g1 ∨ x ∈ Set.range g2 := by
  unfold Normd at hN
  rcases (show x.2 % 4 = 0 ∨ x.2 % 4 = 2 by omega) with h | h
  · left
    refine ⟨(x.2 / 4, (x.1 - 1) / 4), ?_⟩
    simp only [g1]; ext <;> simp <;> omega
  · right
    refine ⟨((x.2 - 2) / 4, (x.1 + 1) / 4), ?_⟩
    simp only [g2]; ext <;> simp <;> omega

lemma ranges_disjoint {x : ℤ × ℤ} (h1 : x ∈ Set.range g1) (h2 : x ∈ Set.range g2) : False := by
  obtain ⟨⟨a, b⟩, rfl⟩ := h1
  obtain ⟨⟨c, d⟩, h⟩ := h2
  simp only [g1, g2, Prod.mk.injEq] at h
  omega

theorem latF_hasSum_of_parts {s a b : ℂ} (h1 : HasSum (latF s ∘ g1) a) (h2 : HasSum (latF s ∘ g2) b) :
    HasSum (latF s) (a + b) := by
  have hf : latF s = (Set.range g1).indicator (latF s) + (Set.range g2).indicator (latF s) := by
    funext x
    simp only [Pi.add_apply]
    by_cases hx1 : x ∈ Set.range g1
    · have hx2 : x ∉ Set.range g2 := fun h => ranges_disjoint hx1 h
      simp [Set.indicator, hx1, hx2]
    · by_cases hx2 : x ∈ Set.range g2
      · simp [Set.indicator, hx1, hx2]
      · have hN : ¬ Normd x.1 x.2 := fun hN => by
          rcases normd_mem_ranges hN with h | h
          · exact hx1 h
          · exact hx2 h
        simp [Set.indicator, hx1, hx2, latF, hN]
  have e1 : HasSum ((Set.range g1).indicator (latF s)) a := by
    rw [← g1_inj.hasSum_iff (fun x hx => by simp [Set.indicator, hx])]
    convert h1 using 1
    funext nm
    simp [Set.indicator]
  have e2 : HasSum ((Set.range g2).indicator (latF s)) b := by
    rw [← g2_inj.hasSum_iff (fun x hx => by simp [Set.indicator, hx])]
    convert h2 using 1
    funext nm
    simp [Set.indicator]
  rw [hf]
  exact e1.add e2

#print axioms latF_hasSum_of_parts
