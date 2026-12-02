
/- /kbk process r13: G side wired, UNIFORM: blockG S w N x = Σ' m, cGof S w N m · e^{-π m x}, with the explicit
coefficient cGof = Σ over j²+k² = m of the phase-weighted (-I k) terms. -/
open Complex Real in
noncomputable def gTerm (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (jk : ℤ × ℤ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * (cexp (2 * π * I * ((i.2 : ℝ) / N) * jk.1) *
    (-I * jk.2 * cexp (2 * π * I * ((i.1 : ℝ) / N) * jk.2)))

def qNorm (jk : ℤ × ℤ) : ℕ := (jk.1 ^ 2 + jk.2 ^ 2).toNat

noncomputable def cGof (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (m : ℕ) : ℂ :=
  ∑' p : qNorm ⁻¹' {m}, gTerm S w N p

open Complex Real in
theorem blockG_qseries (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    blockG S w N x = ∑' m : ℕ, cGof S w N m * rexp (-(π * m * x)) := by
  have h := blockG_lattice S w N hx
  have h' : HasSum (fun jk : ℤ × ℤ => gTerm S w N jk * rexp (-(π * qNorm jk * x))) (blockG S w N x) := by
    refine h.congr_fun ?_
    intro jk
    have hq : ((qNorm jk : ℕ) : ℝ) = (jk.1 : ℝ) ^ 2 + (jk.2 : ℝ) ^ 2 := by
      unfold qNorm
      have : (0 : ℤ) ≤ jk.1 ^ 2 + jk.2 ^ 2 := by positivity
      rw [show ((jk.1 ^ 2 + jk.2 ^ 2).toNat : ℝ) = ((jk.1 ^ 2 + jk.2 ^ 2 : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg this]
      push_cast; ring
    have he : rexp (-(π * (qNorm jk : ℝ) * x)) = rexp (-π * jk.1 ^ 2 * x) * rexp (-π * jk.2 ^ 2 * x) := by
      rw [← Real.exp_add, hq]; congr 1; ring
    unfold gTerm
    rw [he, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast
    ring
  exact lattice_regroup_tsum (gTerm S w N) qNorm h'

#print axioms blockG_qseries
