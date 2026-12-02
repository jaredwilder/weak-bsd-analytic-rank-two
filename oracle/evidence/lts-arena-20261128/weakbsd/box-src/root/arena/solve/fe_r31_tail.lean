
/- /solve#3 step 14: famG_even reduced by a REAL proof to two exact statements, both verified numerically
(geven_split_check.py: A 313/313 lattice points at n = 5, 13, 29; B 200/200 K):
 (A) gauss_pointwise: j+k even => Σ_i χ_n(X²+Y²) e((Yj+Xk)/4n) = -2n·χ_n((j²+k²)/2)·i^k  (CRT: Z/4 × Z/n,
     the Z/n factor is quad_twisted_sum, CLEAN in the peer's e13close.lean)
 (B) lattice_fiber: Σ_{j²+k²=2K} k·i^(k+1) = -4·hcQ(K)  (the (j,k) ↦ ((j+k)/2,(k-j)/2) Gaussian halving) -/
open Complex in
noncomputable def gaussT (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (jk : ℤ × ℤ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * (cexp (2 * Real.pi * I * ((i.2 : ℝ) / N) * jk.1) * cexp (2 * Real.pi * I * ((i.1 : ℝ) / N) * jk.2))

theorem gTerm_eq_gaussT (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (jk : ℤ × ℤ) :
    gTerm S w N jk = -Complex.I * jk.2 * gaussT S w N jk := by
  unfold gTerm gaussT
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem even_of_norm_even (j k : ℤ) (K : ℕ) (h : j ^ 2 + k ^ 2 = 2 * (K : ℤ)) : (j + k) % 2 = 0 := by
  have e : (j + k) % 2 = (j ^ 2 + k ^ 2) % 2 := by
    rw [Int.add_emod, Int.add_emod (j ^ 2), pow_two, pow_two, Int.mul_emod j, Int.mul_emod k]
    rcases Int.emod_two_eq_zero_or_one j with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one k with h2 | h2 <;>
      simp [h1, h2]
  rw [e, h]; omega

/-- **famG_even from (A) + (B)** - a real proof: pointwise Gauss sum, factor the constant out of the fiber
tsum, the lattice identity, and the arithmetic -2(4n)²·χ(K)hcQ(K)/(4n) = -8n·χ(K)hcQ(K). -/
theorem famG_even_of_parts (n : ℕ) (hn : n.Prime ∧ n % 8 = 5)
    (hA : ∀ jk : ℤ × ℤ, (jk.1 + jk.2) % 2 = 0 → gaussT (famS n) (famW n) (4 * n) jk =
      -(2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2)
    (hB : ∀ K : ℕ, ∑' p : qNorm ⁻¹' {2 * K}, ((p.1.2 : ℂ) * (Complex.I * Complex.I ^ p.1.2)) =
      -4 * hcQ K)
    (m : ℕ) (hm : m % 2 = 0) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  obtain ⟨K, rfl⟩ : ∃ K, m = 2 * K := ⟨m / 2, by omega⟩
  have hpt : ∀ p : qNorm ⁻¹' {2 * K}, gTerm (famS n) (famW n) (4 * n) p =
      (2 * (n : ℂ) * (jacobiSym (K : ℤ) n : ℂ)) * ((p.1.2 : ℂ) * (Complex.I * Complex.I ^ p.1.2)) := by
    intro p
    have hq0 : qNorm p.1 = 2 * K := p.2
    have h0 : (0 : ℤ) ≤ p.1.1 ^ 2 + p.1.2 ^ 2 := by positivity
    have hq : p.1.1 ^ 2 + p.1.2 ^ 2 = 2 * (K : ℤ) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) hq0
      simp only [qNorm] at this
      rw [Int.toNat_of_nonneg h0] at this; rw [this]; push_cast; ring
    have hev := even_of_norm_even p.1.1 p.1.2 K hq
    have hK : (p.1.1 ^ 2 + p.1.2 ^ 2) / 2 = (K : ℤ) := by rw [hq]; omega
    rw [gTerm_eq_gaussT, hA p.1 hev, hK]
    ring
  unfold cGof
  rw [tsum_congr hpt, tsum_mul_left, hB K]
  unfold famH
  rw [if_pos (by omega), show 2 * K / 2 = K by omega]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.1.ne_zero
  push_cast
  field_simp

/-- GAP A (Gauss sum, CRT Z/4 × Z/n; Z/n factor = quad_twisted_sum). -/
theorem gauss_pointwise (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk =
      -(2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2 := by
  sorry

/-- GAP B (lattice, Gaussian halving (j,k) ↦ ((j+k)/2, (k-j)/2)). -/
theorem lattice_fiber (K : ℕ) :
    ∑' p : qNorm ⁻¹' {2 * K}, ((p.1.2 : ℂ) * (Complex.I * Complex.I ^ p.1.2)) = -4 * hcQ K := by
  sorry

theorem famG_even_v2 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (m : ℕ) (hm : m % 2 = 0) :
    cGof (famS n) (famW n) (4 * n) m = -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m :=
  famG_even_of_parts n hn (fun jk h => gauss_pointwise n hn jk h) lattice_fiber m hm

/-- **THE FAMILY KERNEL FE v5**: F CLEAN, G-odd CLEAN, G-even = famG_even_of_parts (CLEAN) at GAP A + GAP B. -/
theorem fam_kernel_FE_v5 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd_clean n hn m) (famG_even_v2 n hn m), famF_closed_clean n hn m]

#print axioms gTerm_eq_gaussT
#print axioms famG_even_of_parts
#print axioms fam_kernel_FE_v5
