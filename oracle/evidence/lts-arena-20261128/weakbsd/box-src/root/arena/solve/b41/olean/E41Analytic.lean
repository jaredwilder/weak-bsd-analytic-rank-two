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




/-! E41 coefficient twist, sign-plus port of EnT (n % 8 = 5 replaced by n % 8 = 1 ∧ 3 < n; every use was
only oddness / n % 4 = 1 / n > 3). -/

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace EnT41
open IsDedekindDomain WithZero IsDiscreteValuationRing

section EnPart
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

def EnQ (n : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩

theorem EnQ_Δ (n : ℕ) : (EnQ n).Δ = ((64 * (n : ℤ) ^ 6 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem EnQ_c₄ (n : ℕ) : (EnQ n).c₄ = ((48 * (n : ℤ) ^ 2 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

instance En_isIntegral (n : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) ((EnQ n).baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, ((-((n : ℤ) ^ 2) : ℤ) : v.adicCompletionIntegers ℚ), 0⟩, by
    ext <;> simp [EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩

theorem En_D_notin (n : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (hn : ((n : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((64 * (n : ℤ) ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
  intro h
  have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((n : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by
    have e : ((64 * (n : ℤ) ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) =
        ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((n : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 := by
      push_cast; ring
    rwa [e] at h
  rcases v.isPrime.mem_or_mem this with h' | h'
  · exact h2 (v.isPrime.mem_of_pow_mem 6 h')
  · exact hn (v.isPrime.mem_of_pow_mem 6 h')

theorem En_good_at (n : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (hn : ((n : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    (((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hD := En_D_notin n v h2 hn
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit v hD
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

theorem En_LFunction_rec (n : ℕ) (hn : n.Prime) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : p ≠ n) (k : ℕ) :
    (EnQ n).LFunction (p ^ (k + 2)) =
      (EnQ n).LFunction p * (EnQ n).LFunction (p ^ (k + 1)) - (p : ℤ) * (EnQ n).LFunction (p ^ k) := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have := WeierstrassCurve.LFunction_rec_of_good (EnQ n) v
    (En_good_at n v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (hq n hn (Ne.symm hpn))) k
  simpa only [hpv] using this
end EnPart

theorem int_not_two_dvd_of_odd {x : ℤ} (hx : Odd x) : ¬ (2 : ℤ) ∣ x :=
  fun h => (Int.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr h)

section EnTwo
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem En_vals_at_two (n : ℕ) (hodd : n % 2 = 1)
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (2 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have ho : Odd (n : ℤ) := Int.odd_iff.mpr (by omega)
  have h2 := dvr_val_two v hv
  have hA := hu ((n : ℤ) ^ 6) (int_not_two_dvd_of_odd (ho.pow))
  have hB := hu (3 * (n : ℤ) ^ 2) (int_not_two_dvd_of_odd ((by decide : Odd (3 : ℤ)).mul ho.pow))
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  constructor
  · rw [show ((64 * (n : ℤ) ^ 6 : ℤ) : v.adicCompletion ℚ) = 2 ^ 6 * (((n : ℤ) ^ 6 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, h2, hA, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * (n : ℤ) ^ 2 : ℤ) : v.adicCompletion ℚ) = 2 ^ 4 * ((3 * (n : ℤ) ^ 2 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, h2, hB, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_ppow_two (n : ℕ) (hodd : n % 2 = 1) (k : ℕ) (hk : 1 ≤ k) : (EnQ n).LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  have hvals := En_vals_at_two v n hodd hv
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : ((EnQ n).baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_hasMultiplicativeReduction_minimal _ _ hvals.1 hvals.2)
      (fun h => not_hasMultiplicativeReduction_minimal _ _ hvals.1 hvals.2 h.toHasMultiplicativeReduction)
      (hq v) k hk
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · rwa [hcard v, hp2] at hloc
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ m
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))
end EnTwo

section EnAtN
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_gen (n : ℕ) (hn0 : (n : ℤ) ≠ 0)
    (hv : v.asIdeal = Ideal.span {((n : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) ((n : ℤ) : v.adicCompletion ℚ) = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := (n : ℤ)) hn0 hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((n : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((n : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((n : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((n : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v hn0 hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp

theorem En_vals_at_n (n : ℕ) (hn : n.Prime) (h8 : n % 8 = 1 ∧ 3 < n)
    (hv : v.asIdeal = Ideal.span {((n : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (n : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have hn2 : ¬ n ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hn3 : ¬ n ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h64 := hu 64 (by
    intro h
    have h' : n ∣ 2 ^ 6 := by exact_mod_cast h
    exact hn2 (hn.dvd_of_dvd_pow h'))
  have h48 := hu 48 (by
    intro h
    have h' : n ∣ 2 ^ 4 * 3 := by exact_mod_cast h
    rcases (Nat.Prime.dvd_mul hn).1 h' with h'' | h''
    · exact hn2 (hn.dvd_of_dvd_pow h'')
    · exact hn3 h'')
  have hnv := dvr_val_gen v n (by exact_mod_cast hn.ne_zero) hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  constructor
  · rw [show ((64 * (n : ℤ) ^ 6 : ℤ) : v.adicCompletion ℚ) = ((n : ℤ) : v.adicCompletion ℚ) ^ 6 * ((64 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hnv, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * (n : ℤ) ^ 2 : ℤ) : v.adicCompletion ℚ) = ((n : ℤ) : v.adicCompletion ℚ) ^ 2 * ((48 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hnv, h48, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_ppow_n (n : ℕ) (hn : n.Prime) (h8 : n % 8 = 1 ∧ 3 < n) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (n ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
    (⟨n, hn⟩ : Nat.Primes)
  have hpn : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = n := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((n : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hpn]
  have hvals := En_vals_at_n v n hn h8 hv
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : ((EnQ n).baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hn v ?ht k]
  · rwa [hcard v, hpn] at hloc
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ m
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hn.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ n ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hn).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpn.symm)))
end EnAtN

/-- the quadratic character mod the prime n: m ↦ (m / n), 0 when n ∣ m. -/
noncomputable def χn (n : ℕ) [Fact n.Prime] : ℕ →* ℤ :=
  (quadraticChar (ZMod n)).toMonoidHom.comp (Nat.castRingHom (ZMod n)).toMonoidHom

theorem χn_eq_jacobiSym (n : ℕ) [hF : Fact n.Prime] (m : ℕ) : χn n m = jacobiSym (m : ℤ) n := by
  rw [← jacobiSym.legendreSym.to_jacobiSym n (m : ℤ)]
  change quadraticChar (ZMod n) ((m : ℕ) : ZMod n) = quadraticChar (ZMod n) (((m : ℕ) : ℤ) : ZMod n)
  push_cast; rfl

theorem χn_sq (n : ℕ) [hF : Fact n.Prime] (p : ℕ) (hpn : p ≠ n) (hp : p.Prime) : χn n p * χn n p = 1 := by
  have hne : ((p : ℕ) : ZMod n) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpn ((Nat.prime_dvd_prime_iff_eq hF.out hp).1 h).symm
  change quadraticChar (ZMod n) (p : ZMod n) * quadraticChar (ZMod n) (p : ZMod n) = 1
  rw [← sq]; exact quadraticChar_sq_one hne

theorem En_bad_twist_full (n : ℕ) [hF : Fact n.Prime] (h8 : n % 8 = 1 ∧ 3 < n) (p k : ℕ) (hp : p.Prime)
    (hbad : ¬ (p ≠ 2 ∧ p ≠ n)) :
    (EnQ n).LFunction (p ^ k) = χn n p ^ k * E32Q.LFunction (p ^ k) := by
  have hp2n : p = 2 ∨ p = n := by tauto
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(WeierstrassCurve.LFunction_isMultiplicative (EnQ n)).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one]
  · rcases hp2n with rfl | hpe
    · rw [En_LFunction_ppow_two n (by omega) k hk, E32_LFunction_ppow_zero k hk, mul_zero]
    · rw [hpe]
      have hz : χn n n = 0 := by
        change quadraticChar (ZMod n) ((n : ℕ) : ZMod n) = 0
        rw [ZMod.natCast_self]
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [En_LFunction_ppow_n n hF.out h8 k hk, hz, zero_pow (by omega), zero_mul]

theorem En_ap_formula (n : ℕ) (hn : n.Prime) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : p ≠ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (EnQ n).LFunction p = (p : ℤ) + 1 -
      Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have h := WeierstrassCurve.LFunction_apply_prime_of_good (EnQ n) v
    (En_good_at n v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (hq n hn (Ne.symm hpn)))
  rw [hpv] at h
  exact h

theorem chin_reciprocity (n : ℕ) [hF : Fact n.Prime] (h8 : n % 8 = 1 ∧ 3 < n) (p : ℕ) [hpF : Fact p.Prime]
    (hp2 : p ≠ 2) (hpn : p ≠ n) :
    quadraticChar (ZMod p) ((n : ℕ) : ZMod p) = χn n p := by
  have h := legendreSym.quadratic_reciprocity_one_mod_four (p := n) (q := p) (by omega) hp2
  unfold legendreSym at h
  change quadraticChar (ZMod p) ((n : ℕ) : ZMod p) = quadraticChar (ZMod n) ((p : ℕ) : ZMod n)
  have e1 : (((n : ℕ) : ℤ) : ZMod p) = ((n : ℕ) : ZMod p) := by push_cast; rfl
  have e2 : (((p : ℕ) : ℤ) : ZMod n) = ((p : ℕ) : ZMod n) := by push_cast; rfl
  rw [e1, e2] at h
  exact h

theorem zmod_natCast_prime_ne_zero (p : ℕ) [hpF : Fact p.Prime] (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) :
    ((q : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 h).symm

section EnRedAll
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem En_red_count_all (n : ℕ) (hn : n.Prime) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : p ≠ n) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card ((((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + (-((n : ℕ) : ZMod p) ^ 2) * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2n := hnot 2 Nat.prime_two (Ne.symm hp2)
  have hnn := hnot n hn (Ne.symm hpn)
  have hgood := En_good_at n w (by exact_mod_cast h2n) hnn
  have hD := En_D_notin n w (by exact_mod_cast h2n) hnn
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-((n : ℤ) ^ 2) : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = (EnQ n).baseChange K := by
    ext <;> simp [W', EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-((n : ℤ) ^ 2) : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  have h2z := zmod_natCast_prime_ne_zero p 2 Nat.prime_two (Ne.symm hp2)
  have hnz := zmod_natCast_prime_ne_zero p n hn (Ne.symm hpn)
  have hDp : (64 * ((n : ℕ) : ZMod p) ^ 6 : ZMod p) ≠ 0 := by
    rw [show (64 : ZMod p) = ((2 : ℕ) : ZMod p) ^ 6 by push_cast; norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2z) (pow_ne_zero _ hnz)
  have hEΔ : E.Δ = 64 * ((n : ℕ) : ZMod p) ^ 6 := by
    simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit hDp)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact hDp this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : ((((EnQ n).baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit w hD
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card ((((EnQ n).baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
end EnRedAll

section EnFinal
open Finset

theorem En_count_twist_final (n : ℕ) [hF : Fact n.Prime] (h8 : n % 8 = 1 ∧ 3 < n) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpn : p ≠ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χn n p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  haveI hpF : Fact p.Prime := ⟨hp⟩
  intro v
  have hn' := En_red_count_all n hF.out p hp2 hpn
  have h1 := E32_red_count_odd p hp2
  simp only at hn' h1
  rw [hn', h1]
  have hnz := zmod_natCast_prime_ne_zero p n hF.out (Ne.symm hpn)
  have ht := affine_count_twist p hp2 ((n : ℕ) : ZMod p) hnz
  rw [← chin_reciprocity n h8 p hp2 hpn]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht

theorem En_ap_twist_final (n : ℕ) [hF : Fact n.Prime] (h8 : n % 8 = 1 ∧ 3 < n) (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (hpn : p ≠ n) :
    (EnQ n).LFunction p = χn n p * E32Q.LFunction p := by
  rw [En_ap_formula n hF.out p hp h2 hpn, E32_ap_formula p hp h2]
  exact En_count_twist_final n h8 p hp h2 hpn

theorem En_coeff_match_chi (n : ℕ) [hF : Fact n.Prime] (h8 : n % 8 = 1 ∧ 3 < n) (m : ℕ) (hm : m ≠ 0) :
    (EnQ n).LFunction m = χn n m * E32Q.LFunction m :=
  LFunction_twist (EnQ n) E32Q (χn n) (fun p => p ≠ 2 ∧ p ≠ n) (fun p => (p : ℤ))
    (fun p hp hg => χn_sq n p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => En_LFunction_rec n hF.out p hp hg.1 hg.2 k)
    (fun p hp hg => En_ap_twist_final n h8 p hp hg.1 hg.2)
    (fun p k hp hb => En_bad_twist_full n h8 p k hp hb) m hm
end EnFinal

/-- **GENERAL E_n COEFFICIENT TWIST**: for every prime n ≡ 5 mod 8, every Dirichlet coefficient of
L(y² = x³ - n²x) is the Jacobi symbol (m/n) times that of L(32a) (E32Q : y² = x³ - x). -/
theorem En_coeff_match (n : ℕ) (hn : n.Prime) (h8 : n % 8 = 1 ∧ 3 < n) (m : ℕ) (hm : m ≠ 0) :
    (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m =
      jacobiSym (m : ℤ) n * E32Q.LFunction m := by
  haveI : Fact n.Prime := ⟨hn⟩
  rw [← χn_eq_jacobiSym n m]
  exact En_coeff_match_chi n h8 m hm

end EnT41

/-- |a_m(E_41)| ≤ m² (twist of 32a by the Jacobi symbol mod 41). -/
theorem E41_abs_le_sq (m : ℕ) : |(EnT41.EnQ 41).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have h := EnT41.En_coeff_match_chi 41 (by norm_num) m hm.ne'
  rw [EnT41.χn_eq_jacobiSym 41 m] at h
  change |(EnT41.EnQ 41).LFunction m| ≤ (m : ℤ) ^ 2
  rw [h, abs_mul]
  have hχ : |jacobiSym (m : ℤ) 41| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) 41 with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) 41| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

/-- **E41 ANALYTIC PACKAGE** (y² = x³ − 41²x, root number +1): sign-PLUS functional equation. -/
theorem E41_analytic_package : ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, (((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = (EnT41.EnQ 41).toAffine.LSeries s) := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have hW : ∀ m : ℕ, m ≠ 0 → (EnT41.EnQ 41).LFunction m = jacobiSym (m : ℤ) 41 * E32Q.LFunction m := by
    intro m hm
    rw [← EnT41.χn_eq_jacobiSym 41 m]
    exact EnT41.En_coeff_match_chi 41 (by norm_num) m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  exact P41_En_analytic_package 41 ⟨by norm_num, by norm_num⟩ (EnT41.EnQ 41) E32Q hW hE E41_abs_le_sq

#print axioms P41_En_analytic_package
#print axioms EnT41.En_coeff_match_chi
#print axioms E41_abs_le_sq
#print axioms E41_analytic_package
