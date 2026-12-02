
/- /solve#4 kbk r1: hc (p^k) = Re (Σ_{j≤k} z^j z̄^(k-j)) at a split prime (the tower is exactly that image,
   injectively). -/
def powSumG (x y : GaussianInt) (k : ℕ) : GaussianInt :=
  ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)

lemma re_sumG (s : Finset ℕ) (f : ℕ → GaussianInt) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

lemma normdG_pow {z : GaussianInt} (hz : NormdG z) (n : ℕ) : NormdG (z ^ n) := by
  induction n with
  | zero => simpa using normdG_one
  | succ n ih => rw [pow_succ]; exact normdG_mul ih hz

lemma z_ne_star {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) : z ≠ star z := by
  intro h
  have him : z.im = 0 := by
    have := congrArg Zsqrtd.im h
    rw [Zsqrtd.im_star] at this
    omega
  obtain ⟨Nz, -⟩ := gaussS_spec hz
  rw [Zsqrtd.norm_def, him] at Nz
  have hk : z.re.natAbs * z.re.natAbs = p := by
    have : z.re * z.re = (p : ℤ) := by linarith
    have h2 := congrArg Int.natAbs this
    rw [Int.natAbs_mul] at h2
    simpa using h2
  rw [← hk, Nat.prime_mul_iff] at hp
  rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)

theorem tower_inj {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    Set.InjOn (fun j => z ^ j * star z ^ (k - j)) (Finset.range (k + 1) : Set ℕ) := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
  have hz0 : z ≠ 0 := hpz.ne_zero
  have hsz0 : star z ≠ 0 := by
    intro h; apply hz0; have := congrArg star h; simpa using this
  have key : ∀ i j, i < j → j ≤ k → z ^ i * star z ^ (k - i) ≠ z ^ j * star z ^ (k - j) := by
    intro i j hij hjk heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have e1 : k - i = (k - (i + (d + 1))) + (d + 1) := by omega
    rw [e1, pow_add, pow_add] at heq
    have hc : z ^ i * star z ^ (k - (i + (d + 1))) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ hsz0)
    have heq2 : (z ^ i * star z ^ (k - (i + (d + 1)))) * star z ^ (d + 1)
        = (z ^ i * star z ^ (k - (i + (d + 1)))) * z ^ (d + 1) := by
      linear_combination heq
    have hpow := mul_left_cancel₀ hc heq2
    have hdvd : z ∣ star z := by
      apply hpz.dvd_of_dvd_pow (n := d + 1)
      rw [hpow]; exact dvd_pow_self z (Nat.succ_ne_zero d)
    obtain ⟨u, hu⟩ := hdvd
    have hnu : Zsqrtd.norm u = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul] at this
      have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have hu1 := normdG_unit_eq_one Dz (hu ▸ normdG_star Dz) hnu
    rw [hu1, mul_one] at hu
    exact z_ne_star hp hz hu.symm
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j h (by omega))
  · exact h
  · exact absurd hij.symm (key j i h (by omega))

theorem gaussS_ppow_eq {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    gaussS (p ^ k) = (Finset.range (k + 1)).image (fun j => z ^ j * star z ^ (k - j)) := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨j, m, hjm, rfl⟩ := gaussS_ppow_form hp hz k w hw
    exact ⟨j, Finset.mem_range.mpr (by omega), by rw [show k - j = m by omega]⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    apply mem_gaussS_of
    · have hn : ∀ (x : GaussianInt) (n : ℕ), Zsqrtd.norm (x ^ n) = (Zsqrtd.norm x) ^ n :=
        fun x n => map_pow Zsqrtd.normMonoidHom x n
      rw [Zsqrtd.norm_mul, hn, hn, Zsqrtd.norm_conj, Nz]
      push_cast
      rw [← pow_add, show j + (k - j) = k by omega]
    · exact normdG_mul (normdG_pow Dz j) (normdG_pow (normdG_star Dz) (k - j))

theorem hc_ppow_split {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    hc (p ^ k) = (powSumG z (star z) k).re := by
  rw [hc_eq_gauss, gaussS_ppow_eq hp hz k, Finset.sum_image (tower_inj hp hz k), powSumG, re_sumG]

#print axioms hc_ppow_split
