import FamHB
/-! E41 analytic package: the sign-PLUS port (n prime, n % 8 = 1, chi_n(2) = +1) of the family kernel FE,
q-series, Mellin bridge and analytic package. Copies of the CLEAN n % 8 = 5 chain with the sign flipped. -/
set_option maxHeartbeats 4000000
open HurwitzZeta Filter Asymptotics ZMod MeasureTheory Set

theorem P41_fam_FE_of_coeff (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (M : ℝ) (cF cG : ℕ → ℂ)
    (hF : ∀ x : ℝ, 0 < x → blockF S w N (M * x) = ∑' m : ℕ, cF m * Real.exp (-(Real.pi * m * x)))
    (hG : ∀ x : ℝ, 0 < x → blockG S w N x = ∑' m : ℕ, cG m * Real.exp (-(Real.pi * m * x)))
    (hc : ∀ m, cG m = (M : ℂ) * cF m) {x : ℝ} (hx : 0 < x) :
    blockF S w N (1 / x) = ((M : ℂ) * (x : ℂ) ^ 2) * blockF S w N (M * x) := by
  rw [blockF_inv S w N hx, hG x hx, hF x hx]
  simp_rw [hc]
  have h2 : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by rw [Real.rpow_two]; push_cast; ring
  rw [h2]
  have : ∑' m : ℕ, (M : ℂ) * cF m * Real.exp (-(Real.pi * m * x)) =
      (M : ℂ) * ∑' m : ℕ, cF m * Real.exp (-(Real.pi * m * x)) := by
    rw [← tsum_mul_left]; congr 1; funext m; ring
  rw [this]; ring


theorem P41_fam_kernel_FE_of_coeff (n : ℕ) (hn : 0 < n)
    (hcoef : ∀ m : ℕ, cGof (famS n) (famW n) (4 * n) m =
      (((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * cFof (famS n) (famW n) (4 * n) m)
    {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      (((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  have hN : 0 < 4 * n := by omega
  refine P41_fam_FE_of_coeff (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2)
    (cFof (famS n) (famW n) (4 * n)) (cGof (famS n) (famW n) (4 * n)) (fun y hy => ?_)
    (fun y hy => blockG_qseries (famS n) (famW n) (4 * n) hy) hcoef hx
  have h := blockF_qseries (famS n) (famW n) (4 * n) hN hy
  rw [← h]


theorem P41_famF_closed_even_clean (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (m : ℕ) (hm : m % 2 = 0) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  have hn0 := hn.1.pos
  rw [cFof_blocks n hn0 m]
  rw [Finset.sum_congr rfl (fun i hi => weight_factor n hn0 i hi m hm), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => block_tsum_eq_sum n hn0 i hi m hm)]
  rw [residue_partition n hn0 (m / 2) (fun p => ((((p.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ))]
  unfold famH
  rw [if_pos hm, hcQ_eq_sum, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  push_cast; ring


theorem P41_famF_closed_clean (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact P41_famF_closed_even_clean n hn m h
  · exact famF_closed_odd n m h


theorem P41_gTerm_odd_zeroq (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (jk : ℤ × ℤ) (hodd : (jk.1 + jk.2) % 2 = 1) :
    gTerm (famS n) (famW n) (4 * n) jk = 0 := by
  have hn0 := hn.1.pos
  unfold gTerm
  refine Finset.sum_involution (fun i _ => shiftN n i) (fun i hi => ?_) (fun i hi _ => shiftN_ne n hn0 i hi)
    (fun i hi => shiftN_mem n hn0 i hi) (fun i hi => shiftN_invol n i hi)
  rw [famW_shift n hn0 i hi, gphase_shift n hn0 i hi jk hodd]
  ring


theorem P41_famG_odd_clean (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (m : ℕ) (hm : m % 2 = 1) :
    cGof (famS n) (famW n) (4 * n) m = 0 := by
  refine cGof_zero_of_pointwise _ _ _ m (fun jk hq => P41_gTerm_odd_zeroq n hn jk ?_)
  have h0 : (0 : ℤ) ≤ jk.1 ^ 2 + jk.2 ^ 2 := by positivity
  have hq' : jk.1 ^ 2 + jk.2 ^ 2 = (m : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hq
    simp only [qNorm] at this
    rw [Int.toNat_of_nonneg h0] at this; exact this
  have : (jk.1 ^ 2 + jk.2 ^ 2) % 2 = 1 := by rw [hq']; omega
  have e : (jk.1 + jk.2) % 2 = (jk.1 ^ 2 + jk.2 ^ 2) % 2 := by
    rw [Int.add_emod, Int.add_emod (jk.1 ^ 2), pow_two, pow_two, Int.mul_emod jk.1, Int.mul_emod jk.2]
    rcases Int.emod_two_eq_zero_or_one jk.1 with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one jk.2 with h2 | h2 <;>
      simp [h1, h2]
  rw [e]; exact this


theorem P41_famG_even_of_parts (n : ℕ) (hn : n.Prime ∧ n % 8 = 1)
    (hA : ∀ jk : ℤ × ℤ, (jk.1 + jk.2) % 2 = 0 → gaussT (famS n) (famW n) (4 * n) jk =
      (2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2)
    (hB : ∀ K : ℕ, ∑' p : qNorm ⁻¹' {2 * K}, ((p.1.2 : ℂ) * (Complex.I * Complex.I ^ p.1.2)) =
      -4 * hcQ K)
    (m : ℕ) (hm : m % 2 = 0) :
    cGof (famS n) (famW n) (4 * n) m = (((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  obtain ⟨K, rfl⟩ : ∃ K, m = 2 * K := ⟨m / 2, by omega⟩
  have hpt : ∀ p : qNorm ⁻¹' {2 * K}, gTerm (famS n) (famW n) (4 * n) p =
      (-(2 * (n : ℂ) * (jacobiSym (K : ℤ) n : ℂ))) * ((p.1.2 : ℂ) * (Complex.I * Complex.I ^ p.1.2)) := by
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


theorem P41_famG_closed_split (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (m : ℕ)
    (hodd : m % 2 = 1 → cGof (famS n) (famW n) (4 * n) m = 0)
    (heven : m % 2 = 0 → cGof (famS n) (famW n) (4 * n) m =
      (((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m) :
    cGof (famS n) (famW n) (4 * n) m = (((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) * famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact heven h
  · rw [hodd h]; unfold famH; rw [if_neg (by omega)]; ring


theorem P41_famS_fiber_pairq (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 1) (x y : ZMod n) :
    (famS n).filter (fun i => ((i.1 : ZMod n), (i.2 : ZMod n)) = (x, y)) =
      {(Llift n x 1, Llift n y 0), (Llift n x 3, Llift n y 2)} := by
  have hn4 : n % 4 = 1 := by omega
  ext ⟨X, Y⟩
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  unfold famS
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  simp only [Prod.mk.injEq]
  unfold normdN
  constructor
  · rintro ⟨⟨⟨⟨hX0, hX1⟩, hY0, hY1⟩, ha, hb, hc⟩, hx, hy⟩
    rcases (by omega : X % 4 = 1 ∨ X % 4 = 3) with h | h
    · left
      exact ⟨lift_eq n hn4 x 1 X hX0 hX1 hx (by omega), lift_eq n hn4 y 0 Y hY0 hY1 hy (by omega)⟩
    · right
      exact ⟨lift_eq n hn4 x 3 X hX0 hX1 hx (by omega), lift_eq n hn4 y 2 Y hY0 hY1 hy (by omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have m1 := Llift_mod4 n hn4 x 1
      have m2 := Llift_mod4 n hn4 y 0
      exact ⟨⟨⟨Llift_range n x 1, Llift_range n y 0⟩, by omega, by omega, by omega⟩,
        Llift_cast n x 1, Llift_cast n y 0⟩
    · have m1 := Llift_mod4 n hn4 x 3
      have m2 := Llift_mod4 n hn4 y 2
      exact ⟨⟨⟨Llift_range n x 3, Llift_range n y 2⟩, by omega, by omega, by omega⟩,
        Llift_cast n x 3, Llift_cast n y 2⟩


theorem P41_famS_crt_reindexqq (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 1) (j k : ℤ)
    (G : ZMod n → ZMod n → ℂ) :
    ∑ i ∈ famS n, Complex.exp (2 * Real.pi * Complex.I * ((i.2 * j + i.1 * k : ℤ) : ℂ) / 4) *
      G (i.1 : ZMod n) (i.2 : ZMod n) =
    (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) +
      Complex.exp (2 * Real.pi * Complex.I * ((2 * j + 3 * k : ℤ) : ℂ) / 4)) *
      ∑ x : ZMod n, ∑ y : ZMod n, G x y := by
  have hn4 : n % 4 = 1 := by omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : ℤ × ℤ => ((i.1 : ZMod n), (i.2 : ZMod n)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hne : (Llift n x 1, Llift n y 0) ≠ (Llift n x 3, Llift n y 2) := by
    intro h
    have h1 := congrArg (fun p : ℤ × ℤ => p.1 % 4) h
    simp only [Llift_mod4 n hn4] at h1
    norm_num at h1
  rw [P41_famS_fiber_pairq n hn x y, Finset.sum_pair hne]
  simp only [Llift_cast]
  rw [phase4 (Llift n x 1) (Llift n y 0) j k 1 0 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num),
    phase4 (Llift n x 3) (Llift n y 2) j k 3 2 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num)]
  push_cast
  ring_nf


theorem P41_crt_split_v3 (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 1) (jk : ℤ × ℤ)
    (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk = 2 * Complex.I ^ jk.2 *
      ∑ x : ZMod n, ∑ y : ZMod n, (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
        ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y) := by
  have hn4 : n % 4 = 1 := by omega
  have hpt : ∀ i ∈ famS n, (famW n i : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * ((i.2 : ℝ) / (4 * n : ℕ)) * jk.1) *
        Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℝ) / (4 * n : ℕ)) * jk.2)) =
      Complex.exp (2 * Real.pi * Complex.I * ((i.2 * jk.1 + i.1 * jk.2 : ℤ) : ℂ) / 4) *
        ((quadraticChar (ZMod n) ((i.1 : ZMod n) ^ 2 + (i.2 : ZMod n) ^ 2) : ℂ) *
          ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * (i.1 : ZMod n) +
            (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * (i.2 : ZMod n))) := by
    intro i hi
    rw [famW_chi n i hi, phase_split n hn4 i.1 i.2 jk.1 jk.2]
    ring
  unfold gaussT
  rw [Finset.sum_congr rfl hpt,
    P41_famS_crt_reindexqq n hn jk.1 jk.2 (fun x y => (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
      ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y)),
    mod4_value jk.1 jk.2 hev]


theorem P41_gauss_pointwise_v3 (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (jk : ℤ × ℤ) (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk =
      (2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2 := by
  haveI : Fact n.Prime := ⟨hn.1⟩
  haveI : NeZero n := ⟨hn.1.ne_zero⟩
  have hch : ringChar (ZMod n) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod n) ≠ 0 := Ring.two_ne_zero hch
  have h4 : (4 : ZMod n)⁻¹ ≠ 0 := inv_ne_zero (by rw [show (4 : ZMod n) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
  rw [P41_crt_split_v3 n hn.2 jk hev, norm_form_sum_p n (by omega)]
  have e : ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n)) ^ 2 + ((4 : ZMod n)⁻¹ * (jk.1 : ZMod n)) ^ 2 =
      ((4 : ZMod n)⁻¹) ^ 2 * (((jk.1 ^ 2 + jk.2 ^ 2 : ℤ)) : ZMod n) := by push_cast; ring
  rw [e, map_mul, quadraticChar_sq_one' h4, one_mul]
  have hJ : quadraticChar (ZMod n) (((jk.1 ^ 2 + jk.2 ^ 2 : ℤ)) : ZMod n) = jacobiSym (jk.1 ^ 2 + jk.2 ^ 2) n := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; rfl
  have hs : (jk.1 ^ 2 + jk.2 ^ 2) % 2 = 0 := by rw [← par_sq]; exact hev
  have hsplit : jk.1 ^ 2 + jk.2 ^ 2 = 2 * ((jk.1 ^ 2 + jk.2 ^ 2) / 2) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hs)).symm
  have hodd : Odd n := hn.1.odd_of_ne_two (by omega)
  have h2n : jacobiSym 2 n = 1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight n]
    simp [show n % 2 = 1 by omega, show n % 8 = 1 from hn.2]
  rw [hJ]
  conv_lhs => rw [hsplit]
  rw [jacobiSym.mul_left, h2n]
  push_cast
  ring


theorem P41_fam_kernel_FE_v8 (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      (((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine P41_fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [P41_famG_closed_split n hn m (P41_famG_odd_clean n hn m)
      (P41_famG_even_of_parts n hn (fun jk h => P41_gauss_pointwise_v3 n hn jk h) lattice_fiber' m),
    P41_famF_closed_clean n hn m]


theorem P41_fam_qseries_L (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (L : ℕ → ℤ)
    (hcoef : ∀ k : ℕ, k ≠ 0 → (L k : ℂ) = (jacobiSym (k : ℤ) n : ℂ) * hcQ k) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, (L (k + 1) : ℂ) * Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  have hN : 0 < 4 * n := by have := hn.1.pos; omega
  rw [blockF_qseries _ _ _ hN hx]
  have hodd : ∀ m : ℕ, m % 2 = 1 → cFof (famS n) (famW n) (4 * n) m = 0 := by
    intro m hm
    rw [P41_famF_closed_clean n hn m]
    unfold famH
    rw [if_neg (by omega)]
  have hzero : cFof (famS n) (famW n) (4 * n) 0 = 0 := by
    rw [P41_famF_closed_clean n hn 0]
    unfold famH
    rw [if_pos (by norm_num)]
    simp [jacobiSym.zero_left hn.1.one_lt]
  set f : ℕ → ℂ := fun m => cFof (famS n) (famW n) (4 * n) m * Real.exp (-(Real.pi * m * x)) with hf
  have h2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have hsupp2 : Function.support f ⊆ Set.range (fun k : ℕ => 2 * k) := by
    intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact ⟨k, rfl⟩
    · exfalso
      apply hm
      simp only [hf]
      rw [hodd (2 * k + 1) (by omega), zero_mul]
  rw [← h2.tsum_eq hsupp2]
  have hsupps : Function.support (fun k : ℕ => f (2 * k)) ⊆ Set.range Nat.succ := by
    intro k hk
    rcases k with _ | k
    · exfalso
      apply hk
      simp only [hf, mul_zero, Nat.cast_zero]
      rw [hzero, zero_mul]
    · exact ⟨k, rfl⟩
  rw [← Nat.succ_injective.tsum_eq hsupps, ← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  simp only [hf]
  rw [P41_famF_closed_clean n hn, show 2 * Nat.succ k = 2 * (k + 1) from rfl]
  unfold famH
  rw [if_pos (by omega), show 2 * (k + 1) / 2 = k + 1 by omega, ← hcoef (k + 1) (by omega)]
  have hn0 : ((4 * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp


theorem P41_En_qseries_L (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℂ) *
        Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  refine P41_fam_qseries_L n hn (fun k => W.LFunction k) (fun k hk => ?_) hx
  rw [hW k hk, hE k, hcQ_eq_hcE]
  push_cast
  ring


theorem P41_En_real_kernel (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) :
    ∃ (Fr : ℝ → ℝ) (M κ c : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) x = (Fr x : ℂ)) := by
  have hN : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by have := hn.1.pos; exact_mod_cast (show 0 < 4 * n by omega)
  set M : ℝ := 2 * ((4 * n : ℕ) : ℝ) ^ 2 with hMdef
  have hM : 0 < M := by positivity
  set Fr : ℝ → ℝ := fun x => (1 / ((4 * n : ℕ) : ℝ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
    Real.exp (-(2 * Real.pi * (k + 1) * (x / M))) with hFr
  have key : ∀ y : ℝ, 0 < y → blockF (famS n) (famW n) (4 * n) y = (Fr y : ℂ) := by
    intro y hy
    have h := P41_En_qseries_L n hn W E hW hE (x := y / M) (by positivity)
    rw [show 2 * ((4 * n : ℕ) : ℝ) ^ 2 * (y / M) = y by rw [hMdef]; field_simp] at h
    rw [h, hFr]
    push_cast
    try rfl
  refine ⟨Fr, M, 1 / ((4 * n : ℕ) : ℝ), 2 * Real.pi / Real.sqrt M, hM, by positivity,
    by positivity, ?_, ?_, key⟩
  · intro x hx
    have hFE := P41_fam_kernel_FE_v8 n hn hx
    rw [key _ (by positivity), key _ (by positivity), ← hMdef] at hFE
    have : ((Fr (1 / x) : ℝ) : ℂ) = (((M * x ^ 2) * Fr (M * x) : ℝ) : ℂ) := by
      rw [hFE]; push_cast; ring
    exact_mod_cast this
  · intro x hx
    simp only [hFr]
    congr 1
    refine tsum_congr (fun k => ?_)
    congr 2
    have hs : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    have hs0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    field_simp
    rw [Real.sq_sqrt hM.le]


theorem P41_blkFn_hasSum (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ)
    (hi : i ∈ famS n) :
    HasSum (blkFn n s i) ((famW n i : ℂ) * mellin (blkKN (4 * (n : ℤ)) i.1 i.2) s /
      (Complex.Gamma s * ((1 / ((4 * (n : ℤ) : ℤ) : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_famS] at hi
  obtain ⟨hr, hq, hNd⟩ := hi
  simp only at hr hq hNd ⊢
  set N : ℤ := 4 * (n : ℤ) with hNdef
  have hN : 0 < N := by have : (0 : ℤ) < n := by exact_mod_cast hn.1.pos
                        rw [hNdef]; linarith
  have hNe : N % 2 = 0 := by rw [hNdef]; omega
  have hr2 : r % 2 = 1 := hNd.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by simpa using hNc) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (N * mn.2 + r, N * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hN.ne' (by linarith [h.2])) (mul_left_cancel₀ hN.ne' (by linarith [h.1]))
  have hoff : ∀ ab ∉ Set.range e, blkFn n s (r, q) ab = 0 := by
    intro ab hab
    unfold blkFn
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / N, ab.1 / N), ?_⟩
    have h1 := Int.mul_ediv_add_emod ab.1 N
    have h2 := Int.mul_ediv_add_emod ab.2 N
    refine Prod.ext ?_ ?_
    · show N * (ab.1 / N) + r = ab.1
      rw [← hrq.1]; exact h1
    · show N * (ab.2 / N) + q = ab.2
      rw [← hrq.2]; exact h2
  rw [← he.hasSum_iff hoff]
  have hB := ((blkN_mellin N hN hNe r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / (N : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (famW n (r, q) : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkFn n s (r, q) (N * mn.2 + r, N * mn.1 + q) = _
  unfold blkFn
  have hm1 : (N * mn.2 + r) % N = r := by
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]
  have hm2 : (N * mn.1 + q) % N = q := by
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hq.1 hq.2]
  rw [if_pos (by rw [hm1, hm2]), latn_block n s r q mn.2 mn.1]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]


theorem P41_latn_hasSum (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latn n s) (∑ i ∈ famS n, (famW n i : ℂ) * mellin (blkKN (4 * (n : ℤ)) i.1 i.2) s /
      (Complex.Gamma s * ((1 / ((4 * (n : ℤ) : ℤ) : ℂ)) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => P41_blkFn_hasSum n hn hs i hi)
  rw [show latn n s = fun ab => _ from funext (fun ab => latn_eq_sum n hn.1.pos s ab)]
  exact h


theorem P41_En_hB (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {s : ℂ} (hs : 3 / 2 < s.re) :
    LamN n hn.1.pos s * GN n s = LSeries (fun m => (W.LFunction m : ℂ)) s := by
  have H := P41_latn_hasSum n hn hs
  rw [lseries_latn n W E hW hE H.summable, H.tsum_eq, LamN_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hps : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact hq h.1
  have hN : ((4 * (n : ℤ) : ℤ) : ℂ) ≠ 0 := by
    have : (0 : ℤ) < 4 * (n : ℤ) := by have : (0 : ℤ) < n := by exact_mod_cast hn.1.pos
                                       linarith
    exact_mod_cast this.ne'
  unfold GN Gnorm
  rw [hexp, Complex.cpow_neg]
  field_simp


theorem P41_En_analytic_package (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) := by
  obtain ⟨Fr, M, κ, c, hM, hκ, hc, hFE, hser, key⟩ := P41_En_real_kernel n hn W E hW hE
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hcont : ContinuousOn Fr (Set.Ioi 0) :=
    (continuousOn_const.mul (series_contOn _ hb _ ha)).congr (fun x hx => hser x hx)
  have hdec : (fun x => Fr x) =O[atTop] (fun x => Real.exp (-(c / Real.sqrt M) * x)) := by
    refine ((series_decay _ hb _ ha).const_mul_left κ).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hser x hx).symm
  set A : ℂ := (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) with hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn.1.pos
  have hN4 : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hApos : (0 : ℝ) < (((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 := by positivity
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hApos.ne'
  refine ⟨Fr, M, κ, c, c / Real.sqrt M, fun s => A ^ (-s) * GN n s, hM, hκ, hc, ha, hcont, hFE, hdec, hser,
    (differentiable_id.neg.const_cpow (Or.inl hA0)).mul (GN_differentiable n), ?_, ?_⟩
  · refine mul_ne_zero ?_ (GN_one_ne_zero n hn.1.pos)
    rw [Complex.cpow_def_of_ne_zero hA0]; exact Complex.exp_ne_zero _
  · intro s hs
    have hmel : mellin (fun x => (Fr x : ℂ)) s = mellin (blockF (famS n) (famW n) (4 * n)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only
      rw [key t ht]
    rw [hmel, blockF_mellin n hn.1.pos s]
    have hc1 : A ^ s * A ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ hA0]; simp
    show A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s) = _root_.LSeries (fun m => ((W.LFunction m : ℤ) : ℂ)) s
    calc A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s)
        = (A ^ s * A ^ (-s)) * (LamN n hn.1.pos s * GN n s) := by ring
      _ = _ := by rw [hc1, one_mul, P41_En_hB n hn W E hW hE hs]


#print axioms P41_En_analytic_package
