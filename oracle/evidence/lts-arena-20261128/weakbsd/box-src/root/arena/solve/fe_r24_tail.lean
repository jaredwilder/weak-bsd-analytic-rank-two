
/- /solve#3 step 13 kbk r1: the fiber merge, finite form. Gset k = normalized lattice points of norm k as a Finset
(inside the box [-k,k]²); hcQ k = Σ_{p ∈ Gset k} X. -/
def Gset (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter (fun p => normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k)

theorem mem_Gset (k : ℕ) (p : ℤ × ℤ) : p ∈ Gset k ↔ normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k := by
  unfold Gset
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hp := h.2
    have a1 : |p.1| ≤ (k : ℤ) := by nlinarith [sq_abs p.1, abs_nonneg p.1, Int.le_self_sq |p.1|, sq_nonneg p.2]
    have a2 : |p.2| ≤ (k : ℤ) := by nlinarith [sq_abs p.2, abs_nonneg p.2, Int.le_self_sq |p.2|, sq_nonneg p.1]
    rw [abs_le] at a1 a2
    exact ⟨⟨a1.1, a1.2⟩, ⟨a2.1, a2.2⟩⟩

theorem hcQ_eq_sum (k : ℕ) : hcQ k = ∑ p ∈ Gset k, ((p.1 : ℤ) : ℂ) := by
  unfold hcQ
  let e : {p : ℤ × ℤ // normdN p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = k} ≃ (Gset k : Set (ℤ × ℤ)) :=
    Equiv.subtypeEquivRight (fun p => by rw [Finset.mem_coe, mem_Gset])
  rw [← e.symm.tsum_eq]
  exact Finset.tsum_subtype (Gset k) (fun p => ((p.1 : ℤ) : ℂ))

#print axioms hcQ_eq_sum
