
/- /kbk process r18: famF_closed (even m), WEIGHT HALF: a normalized lattice point's residue pair mod 4n is
normalized, and its weight is the Jacobi symbol of the point's OWN norm: famW n (X mod 4n, Y mod 4n) = (X²+Y² / n). -/
theorem normdN_mod (n : ℕ) (hn : 0 < n) (X Y : ℤ) (h : normdN X Y) :
    normdN (X % (4 * n : ℕ)) (Y % (4 * n : ℕ)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd : ((4 : ℤ)) ∣ ((4 * n : ℕ) : ℤ) := ⟨n, by push_cast; ring⟩
  have e2 : ∀ Z : ℤ, Z % ((4 * n : ℕ) : ℤ) % 2 = Z % 2 := fun Z =>
    Int.emod_emod_of_dvd Z (dvd_trans ⟨2, by norm_num⟩ hd)
  have e4 : ∀ Z : ℤ, Z % ((4 * n : ℕ) : ℤ) % 4 = Z % 4 := fun Z => Int.emod_emod_of_dvd Z hd
  refine ⟨by rw [e2]; exact h1, by rw [e2]; exact h2, ?_⟩
  rw [Int.add_emod, e4, e4, ← Int.add_emod]; exact h3

theorem famW_residue (n : ℕ) (hn : 0 < n) (X Y : ℤ) (h : normdN X Y) :
    famW n (X % (4 * n : ℕ), Y % (4 * n : ℕ)) = jacobiSym (X ^ 2 + Y ^ 2) n := by
  unfold famW
  rw [if_pos (normdN_mod n hn X Y h)]
  have hd : ((n : ℕ) : ℤ) ∣ ((4 * n : ℕ) : ℤ) := ⟨4, by push_cast; ring⟩
  rw [jacobiSym.mod_left, jacobiSym.mod_left (X ^ 2 + Y ^ 2)]
  congr 1
  have eX : X % ((4 * n : ℕ) : ℤ) % (n : ℤ) = X % n := Int.emod_emod_of_dvd X hd
  have eY : Y % ((4 * n : ℕ) : ℤ) % (n : ℤ) = Y % n := Int.emod_emod_of_dvd Y hd
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod, eX, Int.mul_emod (Y % _), eY, ← Int.mul_emod,
    ← Int.mul_emod]
  rw [pow_two X, pow_two Y, Int.add_emod (X * X)]

#print axioms famW_residue
