
/- /solve#4 step 14: hprime reduced to ONE official-side bridge - the point count. -/
theorem hcA6_odd_prime (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    hcA6 p = (p : ℤ) - ((Finset.univ.filter
      (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) := by
  rw [show hcA6 p = hc p from rfl]
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases h13 with h1 | h3
  · exact hc_split_prime p h1
  · rw [hc_inert_prime h3, card_affine_E32 p h3]; ring

theorem E32_weakBSD_of_count
    (hcount : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → E32Q.LFunction p = (p : ℤ) - ((Finset.univ.filter
      (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_hprime (fun p hp hp2 => by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [hcount p hp2, hcA6_odd_prime p hp2])

#print axioms E32_weakBSD_of_count
