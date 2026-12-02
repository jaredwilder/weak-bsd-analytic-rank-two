import Mathlib
/-! /solve run 6 step 15 (/jspace): the Normd lattice IS the disjoint union of the two scaled lattices.
latF / Normd copied verbatim from race y2. -/

def Normd (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1
instance (x y : ℤ) : Decidable (Normd x y) := by unfold Normd; infer_instance

noncomputable def latF (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then (ab.1 : ℂ) / (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ) : ℂ)) ^ s else 0

def latEmb : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun mn => (4 * mn.2 + 1, 4 * mn.1)) (fun mn => (4 * mn.2 - 1, 4 * mn.1 + 2))

theorem latEmb_injective : Function.Injective latEmb := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp [latEmb, Prod.ext_iff] at h <;>
    first | (congr 1; ext <;> omega) | omega

theorem latF_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmb) : latF s ab = 0 := by
  unfold latF
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  apply h
  obtain ⟨x, y⟩ := ab
  simp only at h1 h2 h3
  by_cases hy : y % 4 = 0
  · exact ⟨Sum.inl (y / 4, (x - 1) / 4), by simp [latEmb]; constructor <;> omega⟩
  · exact ⟨Sum.inr ((y - 2) / 4, (x + 1) / 4), by simp [latEmb]; constructor <;> omega⟩

theorem latF_hasSum_of_parts (s : ℂ) {A B : ℂ}
    (hA : HasSum (fun mn : ℤ × ℤ => latF s (4 * mn.2 + 1, 4 * mn.1)) A)
    (hB : HasSum (fun mn : ℤ × ℤ => latF s (4 * mn.2 - 1, 4 * mn.1 + 2)) B) :
    HasSum (latF s) (A + B) := by
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latF s (4 * mn.2 + 1, 4 * mn.1))
      (fun mn : ℤ × ℤ => latF s (4 * mn.2 - 1, 4 * mn.1 + 2))) (A + B) := HasSum.sum hA hB
  rw [← latEmb_injective.hasSum_iff (latF_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> rfl
