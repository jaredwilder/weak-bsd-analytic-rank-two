
/- /solve#2 step 15: W2(b) CLOSE - E_5 = 32a ⊗ χ₅ on every L-coefficient, no sorry in the chain. -/
section W2bFinal
open Finset

theorem E5_count_twist_final (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ5 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  haveI hpF : Fact p.Prime := ⟨hp⟩
  intro v
  have h5 := E5_red_count_all p hp2 hp5
  have h1 := E32_red_count_odd p hp2
  simp only at h5 h1
  rw [h5, h1]
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
  have ht := affine_count_twist p hp2 (5 : ZMod p) h5ne
  rw [← chi5_reciprocity p hp2 hp5]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht

theorem E5_ap_twist_final (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    E5Q.LFunction p = χ5 p * E32Q.LFunction p := by
  rw [E5_ap_formula p hp h2 h5, E32_ap_formula p hp h2]
  exact E5_count_twist_final p hp h2 h5

/-- **W2(b) CLOSED**: every Dirichlet coefficient of L(E₅) is χ₅ times that of L(32a). -/
theorem E5_coeff_match_final (n : ℕ) (hn : n ≠ 0) : E5Q.LFunction n = χ5 n * E32Q.LFunction n :=
  LFunction_twist E5Q E32Q χ5 (fun p => p ≠ 2 ∧ p ≠ 5) (fun p => (p : ℤ))
    (fun p hp hg => χ5_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E5_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E5_ap_twist_final p hp hg.1 hg.2)
    (fun p k hp hb => E5_bad_twist_full p k hp hb) n hn
end W2bFinal

#print axioms E5_coeff_match_final
