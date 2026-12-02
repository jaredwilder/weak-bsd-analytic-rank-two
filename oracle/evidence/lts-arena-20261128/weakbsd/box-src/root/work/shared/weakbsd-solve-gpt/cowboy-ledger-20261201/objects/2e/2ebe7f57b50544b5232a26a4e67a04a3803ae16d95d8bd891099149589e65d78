import FormalConjectures.Millennium.BSD
/-! /solve#2 step 17 (/jspace): the Hecke coefficient c(n) = Σ_{a²+b²=n, a odd, b even, a+b ≡ 1 (4)} a of y² = x³ - x:
c(even) = 0 in general (matches the peer's a(2^k) = 0), c(1) = 1, multiplicativity and p≡3 prime-square checks. -/

def hc (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem hc_even {n : ℕ} (hn : Even n) : hc n = 0 := by
  unfold hc
  rw [Finset.sum_eq_zero]
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨-, hsq, ha, hb, -⟩ := hab
  exfalso
  have hao : Odd ab.1 := Int.odd_iff.mpr ha
  have hbe : Even ab.2 := Int.even_iff.mpr hb
  have hodd : Odd (ab.1 ^ 2 + ab.2 ^ 2) := (hao.pow).add_even (hbe.pow_of_ne_zero (by norm_num))
  rw [hsq] at hodd
  exact (Int.not_even_iff_odd.mpr hodd) (by exact_mod_cast hn)

theorem hc_one : hc 1 = 1 := by decide

set_option maxRecDepth 400000 in
theorem hc_checks : hc 9 = -3 ∧ hc 3 = 0 ∧ hc 5 = -2 ∧ hc 15 = hc 3 * hc 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/- /solve#3 step 9 (/jspace): kernel-decided control - hc(p) = p - #{(x,y) ∈ F_p² : y² = x³ - x}
   (= p + 1 - #Ẽ(F_p) with the point at infinity) at the split primes 5, 13, 17, 29, 37. -/
def affCount (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card

set_option maxRecDepth 400000 in
theorem hc_eq_count_split :
    hc 5 = 5 - (affCount 5 : ℤ) ∧ hc 13 = 13 - (affCount 13 : ℤ) ∧ hc 17 = 17 - (affCount 17 : ℤ) ∧
    hc 29 = 29 - (affCount 29 : ℤ) ∧ hc 37 = 37 - (affCount 37 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms hc_eq_count_split
