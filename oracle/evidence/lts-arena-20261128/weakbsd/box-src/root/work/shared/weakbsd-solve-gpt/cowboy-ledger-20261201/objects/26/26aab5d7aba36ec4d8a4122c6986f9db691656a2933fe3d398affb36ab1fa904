import FormalConjectures.Millennium.BSD

/-! /solve run 4 step 8 (/thinkbigger): the GLOBAL lift at prime powers. If g is trivial on the
powers of p (g 1 = 1, g(p^j) = 0 for j ≥ 1), then (f * g)(p^k) = f(p^k). Iterated over the Euler
product, only the factor at p survives on powers of p. -/

open ArithmeticFunction

theorem mul_apply_ppow_of_trivial {f g : ArithmeticFunction ℤ} {p : ℕ} (hp : p.Prime)
    (hg1 : g 1 = 1) (hg : ∀ j, 1 ≤ j → g (p ^ j) = 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply, Finset.sum_eq_single (p ^ k, 1)]
  · simp [hg1]
  · rintro ⟨a, b⟩ hab hne
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have hb : b ∣ p ^ k := ⟨a, by rw [← hab.1]; ring⟩
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hb
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exfalso; apply hne; simp at hab; simp [hab.1]
    · simp [hg j hj]
  · intro h; exfalso; apply h
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by ring, pow_ne_zero _ hp.ne_zero⟩

/-! /solve run 4 step 10 (/thinkbigger): the PRODUCT lift. A finite product of functions trivial on
p-powers is trivial on p-powers; so on p^k a finite Euler product equals its p-factor. -/

theorem prod_trivial_ppow {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ) {p : ℕ}
    (hp : p.Prime) (h1 : ∀ i ∈ s, f i 1 = 1) (ht : ∀ i ∈ s, ∀ j, 1 ≤ j → f i (p ^ j) = 0) :
    (∏ i ∈ s, f i) 1 = 1 ∧ ∀ j, 1 ≤ j → (∏ i ∈ s, f i) (p ^ j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j hj => by
      simp [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt).ne']⟩
  | insert a s ha ih =>
    obtain ⟨ih1, iht⟩ := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    refine ⟨?_, fun j hj => ?_⟩
    · have := mul_apply_ppow_of_trivial (f := f a) hp ih1 iht 0
      simpa using this.trans (by simpa using h1 a (Finset.mem_insert_self a s))
    · rw [mul_apply_ppow_of_trivial hp ih1 iht j]
      exact ht a (Finset.mem_insert_self a s) j hj

theorem prod_apply_ppow_single {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) {i0 : ι} (hi0 : i0 ∈ s)
    (h1 : ∀ i, f i 1 = 1) (ht : ∀ i, i ≠ i0 → ∀ j, 1 ≤ j → f i (p ^ j) = 0) (k : ℕ) :
    (∏ i ∈ s, f i) (p ^ k) = f i0 (p ^ k) := by
  rw [← Finset.mul_prod_erase s f hi0]
  obtain ⟨t1, tt⟩ := prod_trivial_ppow (s.erase i0) f hp (fun i _ => h1 i)
    (fun i hi => ht i (Finset.ne_of_mem_erase hi))
  exact mul_apply_ppow_of_trivial hp t1 tt k

/-! /solve run 4 step 11 (/impossible): the GLOBAL Euler-product lift at prime powers. -/
theorem eulerProduct_apply_ppow_single {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) (i0 : ι)
    (ht : ∀ i, i ≠ i0 → ∀ j, 1 ≤ j → f i (p ^ j) = 0) (k : ℕ) :
    eulerProduct f (p ^ k) = f i0 (p ^ k) := by
  classical
  obtain ⟨s, hs, hsub⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf (p ^ k)).and
    (Filter.eventually_ge_atTop ({i0} : Finset ι))).exists
  rw [← hs]
  exact prod_apply_ppow_single s f hp (hsub (Finset.mem_singleton_self i0)) h1 ht k

