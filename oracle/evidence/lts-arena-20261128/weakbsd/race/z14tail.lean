
/- /solve#3 step 16 (/thinkbigger): hc AS AN ArithmeticFunction in the PEER'S E32_wallA form, with hrec
   discharged at p = 2 and every inert prime. -/
lemma hc_zero : hc 0 = 0 := hc_even (by decide)

def hcA : ArithmeticFunction ℤ := ⟨fun n => hc n, hc_zero⟩

lemma hcA_apply (n : ℕ) : hcA n = hc n := rfl

theorem hcA_rec_two (k : ℕ) :
    hcA (2 ^ (k + 2)) = hcA 2 * hcA (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hcA (2 ^ k) := by
  simp only [hcA_apply, if_pos rfl, zero_mul, sub_zero]
  rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2), zero_mul]
  simp

theorem hcA_rec_inert {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (k : ℕ) :
    hcA (p ^ (k + 2)) = hcA p * hcA (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * hcA (p ^ k) := by
  have hp2 : p ≠ 2 := by omega
  simp only [hcA_apply, if_neg hp2]
  rw [hc_inert_step h3, hc_inert_prime h3]
  ring

#print axioms hcA_rec_two
#print axioms hcA_rec_inert
