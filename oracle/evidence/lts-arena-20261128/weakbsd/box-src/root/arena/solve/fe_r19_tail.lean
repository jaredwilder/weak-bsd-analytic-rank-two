
/- /kbk process r19: famF_closed (even m), REINDEX HALF: block lattice points ↔ global normalized points.
blockPt i r = (N r.2 + i.1, N r.1 + i.2) and its inverse from a point's residues and quotients. -/
def blockPt (N : ℕ) (i : ℤ × ℤ) (r : ℤ × ℤ) : ℤ × ℤ := (N * r.2 + i.1, N * r.1 + i.2)

def blockOf (N : ℕ) (p : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((p.1 % (N : ℤ), p.2 % (N : ℤ)), (p.2 / (N : ℤ), p.1 / (N : ℤ)))

/-- every point is recovered from its block and block coordinates. -/
theorem blockPt_blockOf (N : ℕ) (p : ℤ × ℤ) : blockPt N (blockOf N p).1 (blockOf N p).2 = p := by
  unfold blockPt blockOf
  ext
  · show (N : ℤ) * (p.1 / N) + p.1 % N = p.1
    first | exact Int.mul_ediv_add_emod p.1 (N : ℤ) | (have := Int.emod_add_mul_ediv p.1 (N : ℤ); linarith)
  · show (N : ℤ) * (p.2 / N) + p.2 % N = p.2
    first | exact Int.mul_ediv_add_emod p.2 (N : ℤ) | (have := Int.emod_add_mul_ediv p.2 (N : ℤ); linarith)

/-- block coordinates are recovered from the point, for residues in range (block injectivity). -/
theorem blockOf_blockPt (N : ℕ) (hN : 0 < N) (i r : ℤ × ℤ) (h1 : 0 ≤ i.1 ∧ i.1 < N) (h2 : 0 ≤ i.2 ∧ i.2 < N) :
    blockOf N (blockPt N i r) = (i, r) := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  unfold blockOf blockPt
  have a1 : ((N : ℤ) * r.2 + i.1) % N = i.1 := by
    rw [Int.add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt h1.1 h1.2
  have a2 : ((N : ℤ) * r.1 + i.2) % N = i.2 := by
    rw [Int.add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt h2.1 h2.2
  have b1 : ((N : ℤ) * r.2 + i.1) / N = r.2 := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hNz.ne', Int.ediv_eq_zero_of_lt h1.1 h1.2, zero_add]
  have b2 : ((N : ℤ) * r.1 + i.2) / N = r.1 := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hNz.ne', Int.ediv_eq_zero_of_lt h2.1 h2.2, zero_add]
  simp [a1, a2, b1, b2]

/-- a block lattice point's F-exponent is twice its norm, and its coefficient is X/N. -/
theorem qF_blockPt (N : ℕ) (i r : ℤ × ℤ) :
    ((qF N i.2 i.1 r : ℕ) : ℤ) = 2 * ((blockPt N i r).1 ^ 2 + (blockPt N i r).2 ^ 2) := by
  unfold qF blockPt
  have h0 : (0 : ℤ) ≤ 2 * ((N * r.2 + i.1) ^ 2 + (N * r.1 + i.2) ^ 2) := by positivity
  rw [Int.toNat_of_nonneg h0]

#print axioms blockPt_blockOf
#print axioms blockOf_blockPt
#print axioms qF_blockPt
