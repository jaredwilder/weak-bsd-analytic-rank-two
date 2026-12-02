
/- /solve#4 step 8 (/thinkbigger): THE SPLIT-PRIME HECKE RECURSION
   hc(p^(k+2)) = hc p · hc(p^(k+1)) - p · hc(p^k). -/
lemma powSumG_succ (x y : GaussianInt) (k : ℕ) :
    powSumG x y (k + 1) = x ^ (k + 1) + y * powSumG x y k := by
  unfold powSumG
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have : k + 1 - i = (k - i) + 1 := by omega
  rw [this, pow_succ]
  ring

lemma powSumG_rec (x y : GaussianInt) (k : ℕ) :
    powSumG x y (k + 2) = (x + y) * powSumG x y (k + 1) - x * y * powSumG x y k := by
  rw [powSumG_succ x y (k + 1), powSumG_succ x y k]; ring

theorem hc_split_rec {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    hc (p ^ (k + 2)) = hc p * hc (p ^ (k + 1)) - (p : ℤ) * hc (p ^ k) := by
  obtain ⟨Nz, -⟩ := gaussS_spec hz
  have hsum : z + star z = ((2 * z.re : ℤ) : GaussianInt) := by
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star] <;> ring
  have hprod : z * star z = ((p : ℤ) : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hre : ∀ (c : ℤ) (X : GaussianInt), ((c : GaussianInt) * X).re = c * X.re := by
    intro c X; simp [Zsqrtd.re_mul]
  rw [hc_ppow_split hp hz, hc_ppow_split hp hz, hc_ppow_split hp hz, hc_prime_eq_two_re hp hz,
    powSumG_rec, hsum, hprod, Zsqrtd.re_sub, hre, hre]

#print axioms hc_split_rec
