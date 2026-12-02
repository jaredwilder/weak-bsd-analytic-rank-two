import Mathlib

/-!
# (Z) Manin-Drinfeld link 2a: the Hecke averaging operator on q-series FUNCTIONS
(/solve step 12 /thinkbigger, Claude Opus 5.5)

(1/p) Σ_{k<p} f((z+k)/p) = Σ_m a(pm) e(mz): the roots-of-unity filter keeps exactly the coefficients
divisible by p. With HeckeEigen.tp_eigen (CLEAN) this is T_p f = a_p f on functions; integrating along
the vertical ray then gives Σ_k {k/p, ∞} = (a_p - 1){0, ∞}, the Manin-Drinfeld relation.
-/

open Complex Real

namespace HeckeFun

/-- **Roots-of-unity filter.** Σ_{k<p} e(nk/p) = p·[p | n]. -/
theorem rou_sum (p n : ℕ) (hp : 0 < p) :
    ∑ k ∈ Finset.range p, Complex.exp (2 * π * I * ((n : ℂ) * k / p)) =
      if p ∣ n then (p : ℂ) else 0 := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set w := Complex.exp (2 * π * I * ((n : ℂ) / p)) with hw
  have hpow : ∀ k : ℕ, Complex.exp (2 * π * I * ((n : ℂ) * k / p)) = w ^ k := by
    intro k
    rw [hw, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have hw1 : w = 1 := by
      rw [hw]
      have : 2 * π * I * (((p * m : ℕ) : ℂ) / p) = (m : ℂ) * (2 * π * I) := by
        push_cast; field_simp <;> ring
      rw [this]
      exact Complex.exp_nat_mul_two_pi_mul_I m
    simp [hw1]
  · have hw1 : w ≠ 1 := by
      intro h1
      rw [hw, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      apply h
      have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h2 : (n : ℂ) / p = k := by
        apply mul_left_cancel₀ hpi
        linear_combination hk
      rw [div_eq_iff hp'] at h2
      have h4 : (n : ℤ) = k * p := by exact_mod_cast h2
      exact Int.natCast_dvd_natCast.mp ⟨k, by rw [h4]; ring⟩
    have hwp : w ^ p = 1 := by
      rw [hw, ← Complex.exp_nat_mul]
      have : (p : ℂ) * (2 * π * I * ((n : ℂ) / p)) = (n : ℂ) * (2 * π * I) := by
        field_simp <;> ring
      rw [this]
      exact Complex.exp_nat_mul_two_pi_mul_I n
    rw [geom_sum_eq hw1, hwp, sub_self, zero_div]

/-- **Hecke averaging on a q-series function**: the filter keeps n ≡ 0 (mod p). -/
theorem avg_filter (a : ℕ → ℂ) (z : ℂ) (p : ℕ) (hp : 0 < p)
    (hs : ∀ k ∈ Finset.range p,
      Summable fun n : ℕ => a n * Complex.exp (2 * π * I * n * ((z + k) / p))) :
    (1 / (p : ℂ)) * ∑ k ∈ Finset.range p, ∑' n : ℕ, a n * Complex.exp (2 * π * I * n * ((z + k) / p)) =
      ∑' n : ℕ, (if p ∣ n then a n * Complex.exp (2 * π * I * n * (z / p)) else 0) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← Summable.tsum_finsetSum hs, ← tsum_mul_left]
  congr 1
  funext n
  have hsplit : ∀ k : ℕ, a n * Complex.exp (2 * π * I * n * ((z + k) / p)) =
      a n * Complex.exp (2 * π * I * n * (z / p)) * Complex.exp (2 * π * I * ((n : ℂ) * k / p)) := by
    intro k
    rw [mul_assoc (a n), ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hsplit]
  rw [← Finset.mul_sum, rou_sum p n hp]
  split_ifs
  · field_simp
  · simp

/-- Reindex the filtered series by n = p m. -/
theorem filter_reindex (g : ℕ → ℂ) (p : ℕ) (hp : 0 < p) :
    ∑' n : ℕ, (if p ∣ n then g n else 0) = ∑' m : ℕ, g (p * m) := by
  have hinj : Function.Injective (fun m : ℕ => p * m) := fun x y h => by
    simpa [hp.ne'] using h
  rw [← hinj.tsum_eq]
  · simp
  · intro n hn
    by_contra hnr
    apply hn
    have : ¬ p ∣ n := fun ⟨m, hm⟩ => hnr ⟨m, hm.symm⟩
    simp [this]

end HeckeFun

#print axioms HeckeFun.rou_sum
#print axioms HeckeFun.avg_filter
#print axioms HeckeFun.filter_reindex
