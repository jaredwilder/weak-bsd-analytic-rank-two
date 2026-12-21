import SplitProduct
/-! Exact finite exceptional set for the all-good prime product route. -/
namespace BSDLift
noncomputable section
set_option maxRecDepth 20000
theorem good_prime_cover (p:ℕ) (hp:p.Prime)
    (h2:p≠2) (h3:p≠3) (h5:p≠5) (h31:p≠31) (h521:p≠521) :
    3<p ∧ (¬p∣2605) ∧
      (jacobiSym (-31:ℤ) p = -1 ∨
        ∃ d:ZMod p, d^2=(-31:ZMod p) ∧ d≠0 ∧ (2:ZMod p)≠0) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hlarge:3<p := by have := hp.two_le; omega
  have hgood:¬p∣2605 := by
    intro h
    rw [show 2605=5*521 by decide,hp.dvd_mul] at h
    rcases h with h|h
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 5)).mp h)
    · exact h521 ((Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 521)).mp h)
  have hn31:(31:ZMod p)≠0 := by
    intro h
    exact h31 ((Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 31)).mp ((ZMod.natCast_eq_zero_iff 31 p).mp h))
  have hD:(-31:ZMod p)≠0 := neg_ne_zero.mpr hn31
  have hn2:(2:ZMod p)≠0 := by
    intro h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 2)).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  refine ⟨hlarge,hgood,?_⟩
  rcases jacobiSym.trichotomy (-31:ℤ) p with h|h|h
  · rw [←jacobiSym.legendreSym.to_jacobiSym] at h
    exact False.elim (hD (by simpa using (legendreSym.eq_zero_iff p (-31)).mp h))
  · right
    obtain ⟨d,hd⟩:=ZMod.isSquare_of_jacobiSym_eq_one h
    have he:d^2=(-31:ZMod p) := by simpa [pow_two] using hd.symm
    exact ⟨d,he,fun hz=>hD (by rw [←he,hz];simp),hn2⟩
  · exact Or.inl h
#print axioms good_prime_cover
end
end BSDLift
