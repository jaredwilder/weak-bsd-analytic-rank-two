import Mathlib

/-! H^1 of a cyclic (procyclic) group: a crossed homomorphism on the powers of a generator gamma is
determined by its value at gamma, and it is a coboundary there as soon as f gamma = gamma b - b. So
H^1(<gamma>, B) embeds in B/(gamma - 1)B - the computation Mazur's control theorem uses for
Gamma = Gal(K_infty/K) = Z_p. -/

section Cyclic
variable {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B]

theorem crossed_at_one (d : G → B) (hd : ∀ g h, d (g * h) = d g + g • d h) : d 1 = 0 := by
  simpa using hd 1 1

/-- a crossed homomorphism vanishing at gamma vanishes on every power of gamma. -/
theorem crossed_zpow_zero (d : G → B) (hd : ∀ g h, d (g * h) = d g + g • d h) (γ : G)
    (h0 : d γ = 0) (n : ℤ) : d (γ ^ n) = 0 := by
  have d1 := crossed_at_one d hd
  have dinv : d γ⁻¹ = 0 := by
    have h := hd γ γ⁻¹
    rw [mul_inv_cancel, d1, h0, zero_add] at h
    exact (smul_eq_zero_iff_eq γ).mp h.symm
  induction n using Int.induction_on with
  | zero => simpa using d1
  | succ k ih => rw [zpow_add_one, hd, ih, h0, smul_zero, add_zero]
  | pred k ih => rw [zpow_sub_one, hd, ih, dinv, smul_zero, add_zero]

/-- **two crossed homomorphisms agreeing at gamma agree on all powers of gamma.** -/
theorem crossed_eq_of_gen (f f' : G → B) (hf : ∀ g h, f (g * h) = f g + g • f h)
    (hf' : ∀ g h, f' (g * h) = f' g + g • f' h) (γ : G) (he : f γ = f' γ) (n : ℤ) :
    f (γ ^ n) = f' (γ ^ n) := by
  have hd : ∀ g h, (fun x => f x - f' x) (g * h) =
      (fun x => f x - f' x) g + g • (fun x => f x - f' x) h := by
    intro g h; simp only [hf, hf', smul_sub]; abel
  exact sub_eq_zero.mp (crossed_zpow_zero (fun x => f x - f' x) hd γ (sub_eq_zero.mpr he) n)

/-- **the coboundary criterion on a cyclic group**: if f gamma = gamma b - b then f is the coboundary
of b on every power of gamma; so H^1(<gamma>, B) injects into B/(gamma - 1)B via f |-> f gamma. -/
theorem crossed_coboundary_of_gen (f : G → B) (hf : ∀ g h, f (g * h) = f g + g • f h) (γ : G) (b : B)
    (hb : f γ = γ • b - b) (n : ℤ) : f (γ ^ n) = γ ^ n • b - b := by
  have hc : ∀ g h, (fun x : G => x • b - b) (g * h) =
      (fun x : G => x • b - b) g + g • (fun x : G => x • b - b) h := by
    intro g h; simp only [mul_smul, smul_sub]; abel
  exact crossed_eq_of_gen f (fun x => x • b - b) hf hc γ hb n

end Cyclic

#print axioms crossed_zpow_zero
#print axioms crossed_eq_of_gen
#print axioms crossed_coboundary_of_gen
