
/- /solve#3 step 15: gauss_pointwise (the LAST sorry in the family kernel FE) attacked: G² = p evaluated for every
p ≡ 1 mod 4, the mod-n Gauss sum closed (= χ(a²+b²)·p), and the whole Jacobi-symbol algebra
(χ(4⁻²) = 1, χ_n(2) = -1, j²+k² = 2·((j²+k²)/2)) proved. OPEN only at crt_split: the CRT factorisation
Z/4n = Z/4 × Z/n of the residue sum (145/145 points at n = 5, 13, 29, jspace_gauss_check.py). -/
theorem gauss_sq_p (p : ℕ) [Fact p.Prime] [NeZero p] (hp4 : p % 4 = 1) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) (ZMod.stdAddChar (N := p)) ^ 2 = p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hne : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    obtain ⟨a0, ha0⟩ := quadraticChar_exists_neg_one hch
    have hu : IsUnit a0 := Ne.isUnit (by rintro rfl; simp at ha0)
    intro h
    have h2 := DFunLike.congr_fun h a0
    rw [MulChar.ringHomComp_apply, MulChar.one_apply hu, ha0] at h2
    norm_num at h2
  have hq : ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp _
  rw [gaussSum_sq hne hq (ZMod.isPrimitive_stdAddChar p), MulChar.ringHomComp_apply,
    quadraticChar_neg_one hch, ZMod.card p, ZMod.χ₄_nat_one_mod_four hp4]
  simp

/-- the mod-n norm-form Gauss sum, evaluated: Σ χ(x²+y²) e((ax+by)/p) = χ(a²+b²)·p. -/
theorem norm_form_sum_p (p : ℕ) [Fact p.Prime] [NeZero p] (hp4 : p % 4 = 1) (a b : ZMod p) :
    ∑ x : ZMod p, ∑ y : ZMod p, (quadraticChar (ZMod p) (x ^ 2 + y ^ 2) : ℂ) *
      ZMod.stdAddChar (N := p) (a * x + b * y) = (quadraticChar (ZMod p) (a ^ 2 + b ^ 2) : ℂ) * p := by
  rw [norm_form_gauss p hp4 _ a b, gauss_sq_p p hp4]

/-- GAP (CRT): the residue sum mod 4n factors as (Z/4 part = 2 i^k) × (the Z/n norm-form sum at 4⁻¹·(k, j)). -/
theorem crt_split (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (jk : ℤ × ℤ) (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk = 2 * Complex.I ^ jk.2 *
      ∑ x : ZMod n, ∑ y : ZMod n, (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
        ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y) := by
  sorry

/-- **gauss_pointwise from the CRT split** - real proof: norm-form sum, χ(4⁻²) = 1, Legendre = Jacobi,
J(2|n) = -1 for n ≡ 5 mod 8, multiplicativity. -/
theorem gauss_pointwise_v2 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk =
      -(2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2 := by
  haveI : Fact n.Prime := ⟨hn.1⟩
  haveI : NeZero n := ⟨hn.1.ne_zero⟩
  have hch : ringChar (ZMod n) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod n) ≠ 0 := Ring.two_ne_zero hch
  have h4 : (4 : ZMod n)⁻¹ ≠ 0 := inv_ne_zero (by rw [show (4 : ZMod n) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
  rw [crt_split n hn.2 jk hev, norm_form_sum_p n (by omega)]
  have e : ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n)) ^ 2 + ((4 : ZMod n)⁻¹ * (jk.1 : ZMod n)) ^ 2 =
      ((4 : ZMod n)⁻¹) ^ 2 * (((jk.1 ^ 2 + jk.2 ^ 2 : ℤ)) : ZMod n) := by push_cast; ring
  rw [e, map_mul, quadraticChar_sq_one' h4, one_mul]
  have hJ : quadraticChar (ZMod n) (((jk.1 ^ 2 + jk.2 ^ 2 : ℤ)) : ZMod n) = jacobiSym (jk.1 ^ 2 + jk.2 ^ 2) n := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; rfl
  have hs : (jk.1 ^ 2 + jk.2 ^ 2) % 2 = 0 := by rw [← par_sq]; exact hev
  have hsplit : jk.1 ^ 2 + jk.2 ^ 2 = 2 * ((jk.1 ^ 2 + jk.2 ^ 2) / 2) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hs)).symm
  have hodd : Odd n := hn.1.odd_of_ne_two (by omega)
  have h2n : jacobiSym 2 n = -1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight n]
    simp [show n % 2 = 1 by omega, show n % 8 = 5 from hn.2]
  rw [hJ]
  conv_lhs => rw [hsplit]
  rw [jacobiSym.mul_left, h2n]
  push_cast
  ring

/-- **THE FAMILY KERNEL FE v7**: every prime n ≡ 5 mod 8; OPEN only at crt_split. -/
theorem fam_kernel_FE_v7 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd_clean n hn m)
      (famG_even_of_parts n hn (fun jk h => gauss_pointwise_v2 n hn jk h) lattice_fiber' m),
    famF_closed_clean n hn m]

#print axioms gauss_sq_p
#print axioms norm_form_sum_p
#print axioms gauss_pointwise_v2
#print axioms fam_kernel_FE_v7
