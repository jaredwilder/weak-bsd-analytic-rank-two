

/-! GAP A piece 5: the χ₅-twisted normalized lattice series, split into the 50 mod-20 residue cosets, sums to
the χ₅-weighted Mellin combination (= Λ_E5 / K). -/

noncomputable def χ5c (n : ℤ) : ℂ :=
  if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

theorem χ5c_congr {a b : ℤ} (h : a % 5 = b % 5) : χ5c a = χ5c b := by
  unfold χ5c; rw [h]

noncomputable def latF5 (s : ℂ) (ab : ℤ × ℤ) : ℂ := χ5c (ab.1 ^ 2 + ab.2 ^ 2) * latF s ab

noncomputable def K20 (s : ℂ) : ℂ := Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi / 400 : ℝ) : ℂ) ^ (-s))

theorem K20_ne {s : ℂ} (hs : 3 / 2 < s.re) : K20 s ≠ 0 := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  refine mul_ne_zero hΓ (mul_ne_zero (by norm_num) ?_)
  rw [Ne, Complex.cpow_eq_zero_iff]; intro h
  exact absurd h.1 (Complex.ofReal_ne_zero.2 (by positivity))

noncomputable def M20 (p q : ℤ) (s : ℂ) : ℂ :=
  mellin (fun t => ((evenKernel (((p : ℝ) / 20 : ℝ) : UnitAddCircle) t *
    oddKernel (((q : ℝ) / 20 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s

/-- one residue piece of a coset (X, Y) = (4N + r, 4M + t): the subfamily M ≡ j, N ≡ l (mod 5). -/
theorem piece_hasSum (r t : ℤ) (hr : r % 4 = 1 ∨ r % 4 = 3) (ht : t % 2 = 0) (hn : (r + t) % 4 = 1)
    (j l : ℤ) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun MN : ℤ × ℤ => if MN.1 % 5 = j % 5 ∧ MN.2 % 5 = l % 5 then latF5 s (4 * MN.2 + r, 4 * MN.1 + t) else 0)
      (χ5c ((4 * l + r) ^ 2 + (4 * j + t) ^ 2) * (M20 (4 * j + t) (4 * l + r) s / K20 s)) := by
  have hK := K20_ne hs
  have hq : (4 * l + r) % 2 = 1 := by omega
  have H := (lat20_mellin (4 * l + r) (4 * j + t) hq hs).div_const (K20 s) |>.mul_left (χ5c ((4 * l + r) ^ 2 + (4 * j + t) ^ 2))
  let φ : ℤ × ℤ → ℤ × ℤ := fun mn => (5 * mn.1 + j, 5 * mn.2 + l)
  have hφ : Function.Injective φ := by
    intro a b h; simp only [φ, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  rw [← hφ.hasSum_iff]
  · refine H.congr_fun ?_
    intro mn
    simp only [φ, Function.comp]
    rw [if_pos (by constructor <;> omega)]
    unfold latF5 latF
    rw [if_pos (by unfold Normd; omega)]
    have hc : χ5c ((4 * (5 * mn.2 + l) + r) ^ 2 + (4 * (5 * mn.1 + j) + t) ^ 2) =
        χ5c ((4 * l + r) ^ 2 + (4 * j + t) ^ 2) := χ5c_congr (by
          have e1 : (4 * (5 * mn.2 + l) + r) = (4 * l + r) + 5 * (4 * mn.2) := by ring
          have e2 : (4 * (5 * mn.1 + j) + t) = (4 * j + t) + 5 * (4 * mn.1) := by ring
          rw [e1, e2]; ring_nf; omega)
    rw [hc]
    have hK' : Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi / 400 : ℝ) : ℂ) ^ (-s)) ≠ 0 := hK
    unfold K20
    congr 1
    rw [eq_div_iff hK']
    push_cast
    ring_nf
  · intro MN hMN
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hMN
    exact ⟨((MN.1 - j) / 5, (MN.2 - l) / 5), by simp only [φ]; exact Prod.ext (by omega) (by omega)⟩

#print axioms piece_hasSum
