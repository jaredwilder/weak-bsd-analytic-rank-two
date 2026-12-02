
/- /solve#3 step 16: famS_fiber_pair attacked for real (CRT uniqueness of the lift in [0,4n)), and the whole
chain re-wired: crt_split_v3 -> gauss_pointwise_v3 -> fam_kernel_FE_v8 rest on famS_crt_reindex'. -/
theorem lift_eq (n : ℕ) [NeZero n] (hn4 : n % 4 = 1) (z : ZMod n) (r X : ℤ) (h0 : 0 ≤ X) (h1 : X < 4 * n)
    (hz : (X : ZMod n) = z) (hr : X % 4 = r % 4) : X = Llift n z r := by
  have hn0 : (0 : ℤ) < n := by have := NeZero.pos n; exact_mod_cast this
  have hv : (z.val : ℤ) = X % n := by rw [← hz, ZMod.val_intCast]
  have hX : X % n + n * (X / n) = X := by have := Int.mul_ediv_add_emod X n; linarith
  have hq0 : 0 ≤ X / n := Int.ediv_nonneg h0 hn0.le
  have hq4 : X / n < 4 := Int.ediv_lt_of_lt_mul hn0 (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) = 4 * m + 1 := ⟨(n : ℤ) / 4, by omega⟩
  have key : X = X % n + X / n + 4 * (m * (X / n)) := by
    have hX' := hX
    rw [hm] at hX'
    rw [hm]
    linear_combination (-1 : ℤ) * hX'
  have hqr : (r - X % n) % 4 = X / n := by
    generalize X % (n : ℤ) = v at key ⊢
    generalize X / (n : ℤ) = q at key hq0 hq4 ⊢
    generalize m * q = P at key
    omega
  unfold Llift
  rw [hv, hqr]
  linarith [hX]

theorem Llift_range (n : ℕ) [NeZero n] (z : ZMod n) (r : ℤ) : 0 ≤ Llift n z r ∧ Llift n z r < 4 * n := by
  unfold Llift
  have hv : (z.val : ℤ) < n := by exact_mod_cast ZMod.val_lt z
  have hv0 : (0 : ℤ) ≤ z.val := by positivity
  have ht0 : 0 ≤ (r - z.val) % 4 := Int.emod_nonneg _ (by norm_num)
  have ht4 : (r - z.val) % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have hn0 : (0 : ℤ) ≤ n := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- **GAP CLOSED**: the fiber of famS n over (x,y) is exactly the two CRT lifts. -/
theorem famS_fiber_pair' (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (x y : ZMod n) :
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

theorem famS_crt_reindex'' (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (j k : ℤ)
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
  rw [famS_fiber_pair' n hn x y, Finset.sum_pair hne]
  simp only [Llift_cast]
  rw [phase4 (Llift n x 1) (Llift n y 0) j k 1 0 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num),
    phase4 (Llift n x 3) (Llift n y 2) j k 3 2 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num)]
  push_cast
  ring_nf

theorem crt_split_v3 (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (jk : ℤ × ℤ)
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
    famS_crt_reindex'' n hn jk.1 jk.2 (fun x y => (quadraticChar (ZMod n) (x ^ 2 + y ^ 2) : ℂ) *
      ZMod.stdAddChar (N := n) ((4 : ZMod n)⁻¹ * (jk.2 : ZMod n) * x + (4 : ZMod n)⁻¹ * (jk.1 : ZMod n) * y)),
    mod4_value jk.1 jk.2 hev]

theorem gauss_pointwise_v3 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (jk : ℤ × ℤ) (hev : (jk.1 + jk.2) % 2 = 0) :
    gaussT (famS n) (famW n) (4 * n) jk =
      -(2 * (n : ℂ)) * (jacobiSym ((jk.1 ^ 2 + jk.2 ^ 2) / 2) n : ℂ) * Complex.I ^ jk.2 := by
  haveI : Fact n.Prime := ⟨hn.1⟩
  haveI : NeZero n := ⟨hn.1.ne_zero⟩
  have hch : ringChar (ZMod n) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h2 : (2 : ZMod n) ≠ 0 := Ring.two_ne_zero hch
  have h4 : (4 : ZMod n)⁻¹ ≠ 0 := inv_ne_zero (by rw [show (4 : ZMod n) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
  rw [crt_split_v3 n hn.2 jk hev, norm_form_sum_p n (by omega)]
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

/-- **THE FAMILY KERNEL FE v8** - every prime n ≡ 5 mod 8. -/
theorem fam_kernel_FE_v8 (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  refine fam_kernel_FE_of_coeff n hn.1.pos (fun m => ?_) hx
  rw [famG_closed_split n hn m (famG_odd_clean n hn m)
      (famG_even_of_parts n hn (fun jk h => gauss_pointwise_v3 n hn jk h) lattice_fiber' m),
    famF_closed_clean n hn m]

#print axioms lift_eq
#print axioms famS_fiber_pair'
#print axioms crt_split_v3
#print axioms gauss_pointwise_v3
#print axioms fam_kernel_FE_v8
