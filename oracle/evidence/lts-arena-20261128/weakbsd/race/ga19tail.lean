

/-! GAP A piece 19: Gk splits as (odd/odd part) + (even/even part = 0); the odd/odd part reindexed by
(a, b) ↦ (a − b, a + b) is −10·Σ hw(a,b)·χ₅(a²+b²)·e^{−2π(a²+b²)x}. -/

noncomputable def Codd (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 1 ∧ mn.2 % 2 = 1 then
    ((-10 * mn.2 * chi4i mn.2 * chi5i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) : ℤ) : ℂ) * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem coef_split (x : ℝ) (hSD : ∀ r1 r2 : ℕ, r1 < 20 → r2 < 20 → SD r1 r2 = R r1 r2) (mn : ℤ × ℤ) :
    -I * mn.2 * SD (mn.1 % 20).toNat (mn.2 % 20).toNat * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) =
      Codd x mn + Ceven x mn := by
  rw [hSD _ _ (by omega) (by omega), R_eq]
  unfold Codd Ceven
  split_ifs <;> ring

theorem Gk_eq_odd_tsum {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 20 → r2 < 20 → SD r1 r2 = R r1 r2)
    (hsum : Summable (Ceven x)) : Gk x = ∑' mn, Codd x mn := by
  have H := Gk_hasSum hx
  have H' : HasSum (fun mn => Codd x mn + Ceven x mn) (Gk x) := H.congr_fun (fun mn => (coef_split x hSD mn).symm)
  have hodd : Summable (Codd x) := by
    have := H'.summable.sub hsum
    simpa using this
  rw [← H'.tsum_eq, Summable.tsum_add hodd hsum, Ceven_tsum_zero, add_zero]

/-- the odd/odd reindex -/
theorem Codd_reindex (x : ℝ) :
    ∑' mn, Codd x mn = ∑' ab : ℤ × ℤ, Codd x (ab.1 - ab.2, ab.1 + ab.2) := by
  have hinj : Function.Injective (fun ab : ℤ × ℤ => (ab.1 - ab.2, ab.1 + ab.2)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  refine (hinj.tsum_eq ?_).symm
  intro mn hmn
  by_cases h : mn.1 % 2 = 1 ∧ mn.2 % 2 = 1
  · exact ⟨((mn.1 + mn.2) / 2, (mn.2 - mn.1) / 2), by simp only; exact Prod.ext (by omega) (by omega)⟩
  · exact absurd (show Codd x mn = 0 by unfold Codd; rw [if_neg h]) hmn

theorem Codd_at (x : ℝ) (a b : ℤ) :
    Codd x (a - b, a + b) = ((-10 * ((a + b) * chi4i (a + b)) * chi5i (a ^ 2 + b ^ 2) : ℤ) : ℂ) *
      rexp (-π * (2 * (a ^ 2 + b ^ 2)) * x) := by
  unfold Codd
  simp only
  have hq : ((a - b) ^ 2 + (a + b) ^ 2) / 2 = a ^ 2 + b ^ 2 := by
    rw [show (a - b) ^ 2 + (a + b) ^ 2 = (a ^ 2 + b ^ 2) * 2 by ring, Int.mul_ediv_cancel _ two_ne_zero]
  by_cases h : (a + b) % 2 = 1
  · rw [if_pos ⟨by omega, h⟩, hq]
    push_cast; ring_nf
  · rw [if_neg (by omega)]
    have : chi4i (a + b) = 0 := by unfold chi4i; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; simp

#print axioms Gk_eq_odd_tsum
#print axioms Codd_at
