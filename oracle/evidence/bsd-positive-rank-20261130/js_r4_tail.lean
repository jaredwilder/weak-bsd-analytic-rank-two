
/- /solve#3 step 16: famS_crt_reindex (the last sorry of the family kernel FE) attacked: fiberwise over
(Z/n)², each fiber = the two explicit CRT lifts L(z,r) = z.val + n·((r - z.val) mod 4), r ∈ {(1,0),(3,2)};
phase periodic mod 4. OPEN only at famS_fiber_pair (uniqueness of the lifts in [0,4n)). -/
def Llift (n : ℕ) (z : ZMod n) (r : ℤ) : ℤ := (z.val : ℤ) + n * ((r - z.val) % 4)

theorem Llift_cast (n : ℕ) [NeZero n] (z : ZMod n) (r : ℤ) : ((Llift n z r : ℤ) : ZMod n) = z := by
  unfold Llift
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem Llift_mod4 (n : ℕ) (hn4 : n % 4 = 1) (z : ZMod n) (r : ℤ) : Llift n z r % 4 = r % 4 := by
  unfold Llift
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) = 4 * m + 1 := ⟨(n : ℤ) / 4, by omega⟩
  rw [hm, show (z.val : ℤ) + (4 * m + 1) * ((r - z.val) % 4) =
      ((z.val : ℤ) + (r - z.val) % 4) + 4 * (m * ((r - z.val) % 4)) by ring, Int.add_mul_emod_self_left]
  omega

theorem phase4 (X Y j k a b : ℤ) (hX : X % 4 = a) (hY : Y % 4 = b) :
    Complex.exp (2 * Real.pi * Complex.I * ((Y * j + X * k : ℤ) : ℂ) / 4) =
      Complex.exp (2 * Real.pi * Complex.I * ((b * j + a * k : ℤ) : ℂ) / 4) := by
  obtain ⟨u, hu⟩ : ∃ u, X = a + 4 * u := ⟨X / 4, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, Y = b + 4 * w := ⟨Y / 4, by omega⟩
  rw [hu, hw, show 2 * (Real.pi : ℂ) * Complex.I * ((((b + 4 * w) * j + (a + 4 * u) * k : ℤ)) : ℂ) / 4 =
      2 * Real.pi * Complex.I * ((b * j + a * k : ℤ) : ℂ) / 4 + ((w * j + u * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- GAP (finite, CRT uniqueness): over each (x,y) ∈ (Z/n)² the fiber of famS n is exactly the two lifts. -/
theorem famS_fiber_pair (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (x y : ZMod n) :
    (famS n).filter (fun i => ((i.1 : ZMod n), (i.2 : ZMod n)) = (x, y)) =
      {(Llift n x 1, Llift n y 0), (Llift n x 3, Llift n y 2)} := by
  sorry

/-- **famS_crt_reindex, real proof** from the fiber pair. -/
theorem famS_crt_reindex' (n : ℕ) [Fact n.Prime] [NeZero n] (hn : n % 8 = 5) (j k : ℤ)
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
  rw [famS_fiber_pair n hn x y, Finset.sum_pair hne]
  simp only [Llift_cast]
  rw [phase4 (Llift n x 1) (Llift n y 0) j k 1 0 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num),
    phase4 (Llift n x 3) (Llift n y 2) j k 3 2 (by rw [Llift_mod4 n hn4]; norm_num)
      (by rw [Llift_mod4 n hn4]; norm_num)]
  push_cast
  ring_nf

#print axioms Llift_cast
#print axioms Llift_mod4
#print axioms phase4
#print axioms famS_crt_reindex'
