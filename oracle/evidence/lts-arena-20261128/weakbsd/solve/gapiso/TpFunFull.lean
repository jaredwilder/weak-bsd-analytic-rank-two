import Mathlib

/-!
# (Z) exact zero, link 1 of Manin-Drinfeld: the Hecke eigen-identity from coefficients alone
(/solve step 11 /impossible, Claude Opus 5.5)

Manin-Drinfeld integrality (L(f,1)/period in (1/(1+p-a_p)) Z) starts from T_p f = a_p f. On q-expansions:
coefficient m of T_p f is a(pm) + p·a(m/p)·[p | m]. This theorem proves T_p f = a_p f for EVERY
multiplicative coefficient sequence with the good-prime Hecke recursion - E32's, E41's, E34's - no
modularity input. Next links: integrate along {k/p, ∞}, then move k/p to 0 by Γ0(N).
-/

namespace HeckeEigen

/-- **Hecke eigen-identity, coefficient form.** -/
theorem tp_eigen (a : ℕ → ℂ) (p : ℕ) (hp : p.Prime)
    (hmul : ∀ u v : ℕ, Nat.Coprime u v → a (u * v) = a u * a v)
    (hrec : ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k))
    (m : ℕ) (hm : 0 < m) :
    a (p * m) + (if p ∣ m then (p : ℂ) * a (m / p) else 0) = a p * a m := by
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hcop : ∀ j, Nat.Coprime (p ^ j) u := fun j =>
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu)
  cases k with
  | zero =>
    have hnd : ¬ p ∣ p ^ 0 * u := by simpa using hu
    rw [if_neg hnd, add_zero, pow_zero, one_mul]
    exact hmul p u (by simpa using hcop 1)
  | succ j =>
    have hd : p ∣ p ^ (j + 1) * u := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero j)) u
    rw [if_pos hd]
    have e1 : p * (p ^ (j + 1) * u) = p ^ (j + 2) * u := by ring
    have e2 : p ^ (j + 1) * u / p = p ^ j * u := by
      rw [pow_succ, mul_comm (p ^ j) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [e1, e2, hmul _ _ (hcop _), hmul _ _ (hcop _), hmul _ _ (hcop _), hrec j]
    ring

end HeckeEigen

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
