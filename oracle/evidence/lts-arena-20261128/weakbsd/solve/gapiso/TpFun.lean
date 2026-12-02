
/-! # (Z) link 2b - T_p f = a_p f as an identity of FUNCTIONS (general; the open lemma behind the E41 close
`hL1 : L 1 = 0` is reached through this chain). /solve step 13, Claude Opus 5.5. -/

namespace TpFun
open Complex Real

/-- **Hecke operator on functions**: p·f(pz) + (1/p)Σ_{k<p} f((z+k)/p) = a_p·f(z), for every q-series
f(z) = Σ a_n e(nz) whose coefficients are multiplicative with the good-prime Hecke recursion. -/
theorem tp_fun (a : ℕ → ℂ) (p : ℕ) (hp : p.Prime)
    (hmul : ∀ u v : ℕ, Nat.Coprime u v → a (u * v) = a u * a v)
    (hrec : ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k))
    (ha0 : a 0 = 0) (z : ℂ)
    (hs : ∀ k ∈ Finset.range p,
      Summable fun n : ℕ => a n * Complex.exp (2 * π * I * n * ((z + k) / p)))
    (hsA : Summable fun m : ℕ => a (p * m) * Complex.exp (2 * π * I * m * z))
    (hsB : Summable fun m : ℕ => (p : ℂ) * a m * Complex.exp (2 * π * I * ((p * m : ℕ) : ℂ) * z)) :
    (p : ℂ) * ∑' m : ℕ, a m * Complex.exp (2 * π * I * m * (p * z)) +
      (1 / (p : ℂ)) * ∑ k ∈ Finset.range p, ∑' n : ℕ, a n * Complex.exp (2 * π * I * n * ((z + k) / p)) =
      a p * ∑' n : ℕ, a n * Complex.exp (2 * π * I * n * z) := by
  have hp0 : 0 < p := hp.pos
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  -- the averaging half
  rw [HeckeFun.avg_filter a z p hp0 hs]
  rw [HeckeFun.filter_reindex (fun n => a n * Complex.exp (2 * π * I * n * (z / p))) p hp0]
  have hA : ∀ m : ℕ, a (p * m) * Complex.exp (2 * π * I * ((p * m : ℕ) : ℂ) * (z / p)) =
      a (p * m) * Complex.exp (2 * π * I * m * z) := by
    intro m; congr 2; push_cast; field_simp
  simp_rw [hA]
  -- the p f(pz) half, as a filtered series
  set g : ℕ → ℂ := fun n => (p : ℂ) * a (n / p) * Complex.exp (2 * π * I * n * z) with hg
  have hB : (p : ℂ) * ∑' m : ℕ, a m * Complex.exp (2 * π * I * m * (p * z)) =
      ∑' n : ℕ, (if p ∣ n then g n else 0) := by
    rw [HeckeFun.filter_reindex g p hp0, ← tsum_mul_left]
    congr 1; funext m
    simp only [hg, Nat.mul_div_cancel_left m hp0]
    push_cast; ring_nf
  rw [hB]
  have hinj : Function.Injective (fun m : ℕ => p * m) := fun x y h => by simpa [hp0.ne'] using h
  have hsG : Summable fun n : ℕ => (if p ∣ n then g n else 0) := by
    rw [← hinj.summable_iff]
    · refine hsB.congr fun m => ?_
      simp only [hg, Function.comp, dvd_mul_right, if_true, Nat.mul_div_cancel_left m hp0]
      all_goals (try push_cast)
      all_goals (try ring)
    · intro n hn
      have : ¬ p ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
      simp [this]
  -- combine the halves: coefficientwise this is HeckeEigen.tp_eigen
  have hsum : ∑' m : ℕ, a (p * m) * Complex.exp (2 * π * I * m * z) +
      ∑' n : ℕ, (if p ∣ n then g n else 0) =
      ∑' n : ℕ, (a p * a n) * Complex.exp (2 * π * I * n * z) := by
    rw [add_comm, ← hsG.tsum_add hsA]
    congr 1; funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hg, ha0]
    · have key := HeckeEigen.tp_eigen a p hp hmul hrec n hn
      by_cases hd : p ∣ n
      · simp only [if_pos hd] at key ⊢
        simp only [hg]
        rw [← key]; ring
      · simp only [if_neg hd, add_zero] at key ⊢
        rw [← key]; ring
  rw [add_comm, hsum, ← tsum_mul_left]
  congr 1; funext n; ring

end TpFun

#print axioms TpFun.tp_fun
