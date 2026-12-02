

/-! GAP A piece 16: the dual kernel Gk (built from the table T) as a lattice sum with coefficient
−i·n·S(m mod 20, n mod 20)·e^{−π(m²+n²)x}. -/

noncomputable def Gk (x : ℝ) : ℂ :=
  (T.map (fun t => (t.1 : ℂ) * ((cosKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
    sinKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))).sum

theorem zeta_exp_congr (p q : ℕ) (m n : ℤ) :
    ζ20 ^ ((((p : ℤ) * m + (q : ℤ) * n) % 20).toNat) =
      ζ20 ^ ((p * (m % 20).toNat + q * (n % 20).toNat) % 20) := by
  have hm : 0 ≤ m % 20 := Int.emod_nonneg m (by norm_num)
  have hn : 0 ≤ n % 20 := Int.emod_nonneg n (by norm_num)
  congr 1
  have h1 : ((p : ℤ) * m + (q : ℤ) * n) % 20 = ((p : ℤ) * (m % 20) + (q : ℤ) * (n % 20)) % 20 := by
    have : (p : ℤ) * m + (q : ℤ) * n ≡ (p : ℤ) * (m % 20) + (q : ℤ) * (n % 20) [ZMOD 20] :=
      Int.ModEq.add (Int.ModEq.mul_left _ (Int.mod_modEq m 20).symm)
        (Int.ModEq.mul_left _ (Int.mod_modEq n 20).symm)
    exact this
  rw [h1]
  have h2 : (p : ℤ) * (m % 20) + (q : ℤ) * (n % 20) = (((p * (m % 20).toNat + q * (n % 20).toNat) : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn]
  rw [h2]; omega
  

theorem Gk_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => -I * mn.2 * SD (mn.1 % 20).toNat (mn.2 % 20).toNat *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)) (Gk x) := by
  have H := hasSum_list_map T
    (fun t (mn : ℤ × ℤ) => (t.1 : ℂ) * ((cexp (2 * π * I * ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) * mn.1) *
        rexp (-π * mn.1 ^ 2 * x)) *
      (-I * mn.2 * cexp (2 * π * I * ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) * mn.2) * rexp (-π * mn.2 ^ 2 * x))))
    (fun t => (t.1 : ℂ) * ((cosKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
      sinKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))
    (fun t _ => by
      have := (dual_product_hasSum ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20) ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20) hx).mul_left (t.1 : ℂ)
      push_cast at this ⊢
      exact this)
  refine H.congr_fun ?_
  intro mn
  simp only [dual_term, SD]
  have hf : ∀ t : ℤ × ℕ × ℕ, (t.1 : ℂ) * (-I * (mn.2 : ℂ) * ζ20 ^ (((t.2.1 : ℤ) * mn.1 + (t.2.2 : ℤ) * mn.2) % 20).toNat *
      ((rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) : ℝ) : ℂ)) =
      ((t.1 : ℂ) * ζ20 ^ ((t.2.1 * (mn.1 % 20).toNat + t.2.2 * (mn.2 % 20).toNat) % 20)) *
        (-I * (mn.2 : ℂ) * ((rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) : ℝ) : ℂ)) := by
    intro t; rw [zeta_exp_congr]; ring
  rw [List.map_congr_left (fun t _ => hf t), List.sum_map_mul_right]
  ring

#print axioms Gk_hasSum
