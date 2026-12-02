
/-- GENERAL Fricke law for ANY eta-quotient of level N: under W_N (z ↦ -1/(N z)) each factor η(m·) becomes the
complementary factor η((N/m)·) times (√i)⁻¹ √((N/m) z). This is the functional equation of the form's L-function
(the analytic FE we hand-built for E5 in ga28, now for every eta-quotient at once). -/
theorem etaProd_fricke (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (e : ℕ → ℕ) (z : ℂ) (hz : 0 < z.im) :
    ∏ m ∈ S, η (m * (-1 / (N * z))) ^ e m =
      ∏ m ∈ S, ((sqrt I)⁻¹ * (sqrt (((N / m : ℕ) : ℂ) * z) * η (((N / m : ℕ) : ℂ) * z))) ^ e m := by
  refine Finset.prod_congr rfl (fun m hm => ?_)
  obtain ⟨hm0, hmN⟩ := hS m hm
  have hd0 : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN hmN) hm0
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hd' : ((N / m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hNm : ((N : ℕ) : ℂ) = (m : ℂ) * ((N / m : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hmN).symm
  have key : (m : ℂ) * (-1 / (N * z)) = -1 / (((N / m : ℕ) : ℂ) * z) := by
    rw [hNm]
    field_simp
  rw [key, eta_neg_inv_mul (N / m) hd0 z hz]

/-- 32a's form η(4z)²η(8z)² under W_32: the 4-factor and 8-factor swap. -/
example (z : ℂ) (hz : 0 < z.im) :
    ∏ m ∈ ({4, 8} : Finset ℕ), η (m * (-1 / ((32 : ℕ) * z))) ^ (2 : ℕ) =
      ∏ m ∈ ({4, 8} : Finset ℕ),
        ((sqrt I)⁻¹ * (sqrt (((32 / m : ℕ) : ℂ) * z) * η (((32 / m : ℕ) : ℂ) * z))) ^ (2 : ℕ) :=
  etaProd_fricke 32 (by norm_num) {4, 8} (by decide) (fun _ => 2) z hz

#print axioms etaProd_fricke
