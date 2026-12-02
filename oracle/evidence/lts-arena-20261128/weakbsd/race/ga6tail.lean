

/-! GAP A piece 6: whole cosets, then the whole twisted lattice series. -/

theorem coset_hasSum (r t : ℤ) (hr : r % 4 = 1 ∨ r % 4 = 3) (ht : t % 2 = 0) (hn : (r + t) % 4 = 1)
    {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun MN : ℤ × ℤ => latF5 s (4 * MN.2 + r, 4 * MN.1 + t))
      (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
        χ5c ((4 * (l : ℤ) + r) ^ 2 + (4 * (j : ℤ) + t) ^ 2) * (M20 (4 * (j : ℤ) + t) (4 * (l : ℤ) + r) s / K20 s)) := by
  have H := hasSum_sum (fun j (_ : j ∈ Finset.range 5) =>
    hasSum_sum (fun l (_ : l ∈ Finset.range 5) => piece_hasSum r t hr ht hn (j : ℤ) (l : ℤ) hs))
  refine H.congr_fun ?_
  intro MN
  have hj : (MN.1 % 5).toNat ∈ Finset.range 5 := by simp; omega
  have hl : (MN.2 % 5).toNat ∈ Finset.range 5 := by simp; omega
  rw [Finset.sum_eq_single (MN.1 % 5).toNat, Finset.sum_eq_single (MN.2 % 5).toNat]
  · rw [if_pos (by constructor <;> omega)]
  · intro l hl5 hl'; have := Finset.mem_range.1 hl5; rw [if_neg (by omega)]
  · intro h; exact absurd hl h
  · intro j hj5 hj'
    have := Finset.mem_range.1 hj5
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [if_neg (by omega)]
  · intro h; exact absurd hj h

noncomputable def lat5Val (s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      χ5c ((4 * (l : ℤ) + 1) ^ 2 + (4 * (j : ℤ) + 0) ^ 2) * (M20 (4 * (j : ℤ) + 0) (4 * (l : ℤ) + 1) s / K20 s)) +
  (∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      χ5c ((4 * (l : ℤ) + -1) ^ 2 + (4 * (j : ℤ) + 2) ^ 2) * (M20 (4 * (j : ℤ) + 2) (4 * (l : ℤ) + -1) s / K20 s))

theorem latF5_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmb) : latF5 s ab = 0 := by
  unfold latF5; rw [latF_zero_off s ab h, mul_zero]

/-- THE TWISTED LATTICE SERIES, assembled: Σ over Normd α of χ₅(Nα)·Re α / Nα^s = lat5Val s. -/
theorem latF5_hasSum {s : ℂ} (hs : 3 / 2 < s.re) : HasSum (latF5 s) (lat5Val s) := by
  have hA := coset_hasSum 1 0 (Or.inl rfl) rfl rfl hs
  have hB := coset_hasSum (-1) 2 (Or.inr rfl) rfl rfl hs
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latF5 s (4 * mn.2 + 1, 4 * mn.1 + 0))
      (fun mn : ℤ × ℤ => latF5 s (4 * mn.2 + -1, 4 * mn.1 + 2))) (lat5Val s) := HasSum.sum hA hB
  rw [← latEmb_injective.hasSum_iff (latF5_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> simp [latEmb] <;> ring_nf

#print axioms latF5_hasSum
