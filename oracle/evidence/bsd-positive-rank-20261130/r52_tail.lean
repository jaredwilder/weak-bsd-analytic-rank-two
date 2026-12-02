
/- /solve#2 step 19 kbk r1: hχ for the WHOLE n ≡ 1 mod 4 family. χ_n(m) = J(m | n) as a monoid hom,
and (n/p) = χ_n(p) at every odd prime p by Jacobi reciprocity. -/
def χJ (n : ℕ) : ℕ →* ℤ where
  toFun m := jacobiSym m n
  map_one' := by simp [jacobiSym.one_left]
  map_mul' a b := by push_cast; exact jacobiSym.mul_left a b n

theorem chiJ_reciprocity (n : ℕ) (hn4 : n % 4 = 1) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    χJ n p = quadraticChar (ZMod p) (((n : ℤ) : ZMod p)) := by
  have hodd : Odd p := hpF.out.odd_of_ne_two hp2
  have h := jacobiSym.quadratic_reciprocity_one_mod_four hn4 hodd
  change jacobiSym (p : ℤ) n = _
  rw [← h, ← jacobiSym.legendreSym.to_jacobiSym]
  rfl

/-- The family coefficient match with reciprocity DISCHARGED: only the bad primes remain. -/
theorem En_coeff_match_J (n : ℕ) (hn4 : n % 4 = 1)
    (hbad : ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) →
      (EnQ n).LFunction (p ^ k) = χJ n p ^ k * E32Q.LFunction (p ^ k))
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χJ n m * E32Q.LFunction m :=
  En_coeff_match_v2 (n : ℤ) (χJ n) (fun p _ hp2 _ => chiJ_reciprocity n hn4 p hp2) hbad m hm

#print axioms En_coeff_match_J
