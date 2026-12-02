import FearlessEvenFamily
namespace FearlessEvenFE
set_option maxHeartbeats 10000000
theorem famF_closed_even_positive (n : ℕ) (hn : 0 < n) (m : ℕ) (hm : m % 2 = 0) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  have hn0 := hn
  rw [cFof_blocks n hn0 m]
  rw [Finset.sum_congr rfl (fun i hi => weight_factor n hn0 i hi m hm), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => block_tsum_eq_sum n hn0 i hi m hm)]
  rw [residue_partition n hn0 (m / 2) (fun p => ((((p.1 : ℤ) : ℝ) / (4 * n : ℕ) : ℝ) : ℂ))]
  unfold famH
  rw [if_pos hm, hcQ_eq_sum, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  push_cast; ring

theorem famF_closed_positive (n : ℕ) (hn : 0 < n) (m : ℕ) :
    cFof (famS n) (famW n) (4 * n) m = famH n m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact famF_closed_even_positive n hn m h
  · exact famF_closed_odd n m h


theorem fam_qseries_positive (n : ℕ) (hn : 1 < n) (L : ℕ → ℤ)
    (hcoef : ∀ k : ℕ, k ≠ 0 → (L k : ℂ) = (jacobiSym (k : ℤ) n : ℂ) * hcQ k) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, (L (k + 1) : ℂ) * Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  have hN : 0 < 4 * n := by have := hn; omega
  rw [blockF_qseries _ _ _ hN hx]
  have hodd : ∀ m : ℕ, m % 2 = 1 → cFof (famS n) (famW n) (4 * n) m = 0 := by
    intro m hm
    rw [famF_closed_positive n (by omega) m]
    unfold famH
    rw [if_neg (by omega)]
  have hzero : cFof (famS n) (famW n) (4 * n) 0 = 0 := by
    rw [famF_closed_positive n (by omega) 0]
    unfold famH
    rw [if_pos (by norm_num)]
    simp [jacobiSym.zero_left hn]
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
  rw [famF_closed_positive n (by omega), show 2 * Nat.succ k = 2 * (k + 1) from rfl]
  unfold famH
  rw [if_pos (by omega), show 2 * (k + 1) / 2 = k + 1 by omega, ← hcoef (k + 1) (by omega)]
  have hn0 : ((4 * n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

#print axioms fam_qseries_positive

/- /solve#3 step 17: the q-series conjunct instantiated on the curve. hcE is the peer's hc VERBATIM
(e13close.lean:5857); its two hypotheses are VERBATIM the CLEAN peer theorems En_family_coeff_sqfree
(t3_r59.lean, χJ n m = jacobiSym m n) and E32_LFunction_eq_hc (e13close.lean:12076). -/

theorem En_qseries_positive (n : ℕ) (hn : 1 < n) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (2 * ((4 * n : ℕ) : ℝ) ^ 2 * x) =
      (1 / ((4 * n : ℕ) : ℂ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℂ) *
        Real.exp (-(2 * Real.pi * (k + 1) * x)) := by
  refine fam_qseries_positive n hn (fun k => W.LFunction k) (fun k hk => ?_) hx
  rw [hW k hk, hE k, hcQ_eq_hcE]
  push_cast
  ring

#print axioms hcQ_eq_hcE
#print axioms En_qseries_positive



end FearlessEvenFE
