import Mathlib

/-! A finitely generated torsion module over a domain is killed by one nonzero element, and over a UFD
only finitely many primes (up to associates) divide it: a f.g. torsion Lambda-module lives at finitely
many height-one primes - the finiteness step of the structure theorem. -/

open scoped nonZeroDivisors

section Ann
variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

/-- **one nonzero element kills a finitely generated torsion module.** -/
theorem exists_ne_zero_smul_eq_zero [Module.Finite R M] (ht : Module.IsTorsion R M) :
    ∃ a : R, a ≠ 0 ∧ ∀ x : M, a • x = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  choose c hc using fun x : M => ht (x := x)
  refine ⟨∏ x ∈ s, (c x : R), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    exact fun x _ => nonZeroDivisors.ne_zero (c x).2
  · have hgen : ∀ x ∈ s, (∏ y ∈ s, (c y : R)) • x = 0 := by
      intro x hx
      rw [← Finset.prod_erase_mul _ _ hx, mul_smul]
      have : (c x : R) • x = 0 := hc x
      rw [this, smul_zero]
    intro y
    have hy : y ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => exact smul_zero _
    | add x z _ _ hx hz => rw [smul_add, hx, hz, add_zero]
    | smul r x _ hx => rw [smul_comm, hx, smul_zero]

end Ann

section Support
variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- **finitely many prime divisors**: a nonzero element of a UFD has only finitely many prime divisors
up to associates. -/
theorem finite_prime_divisors {a : R} (ha : a ≠ 0) :
    ∃ S : Finset R, ∀ π : R, Prime π → π ∣ a → ∃ q ∈ S, Associated π q := by
  classical
  refine ⟨(UniqueFactorizationMonoid.factors a).toFinset, fun π hπ hd => ?_⟩
  obtain ⟨q, hq, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd ha hπ.irreducible hd
  exact ⟨q, Multiset.mem_toFinset.mpr hq, hassoc⟩

/-- **a f.g. torsion module over a UFD lives at finitely many height-one primes**: there is a nonzero a
killing M and a finite set S of primes such that every prime outside S (up to associates) does not divide
a, hence acts invertibly after localization. -/
theorem torsion_module_finite_support {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ht : Module.IsTorsion R M) :
    ∃ a : R, a ≠ 0 ∧ (∀ x : M, a • x = 0) ∧
      ∃ S : Finset R, ∀ π : R, Prime π → π ∣ a → ∃ q ∈ S, Associated π q := by
  obtain ⟨a, ha, hka⟩ := exists_ne_zero_smul_eq_zero ht
  exact ⟨a, ha, hka, finite_prime_divisors ha⟩

end Support

/-- applied to Lambda. -/
theorem lambda_torsion_finite_support {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M]
    (ht : Module.IsTorsion (PowerSeries ℤ_[p]) M) :
    ∃ a : PowerSeries ℤ_[p], a ≠ 0 ∧ (∀ x : M, a • x = 0) ∧
      ∃ S : Finset (PowerSeries ℤ_[p]), ∀ π, Prime π → π ∣ a → ∃ q ∈ S, Associated π q :=
  torsion_module_finite_support ht


/-- **the localization vanishes off the support**: if a kills M and the prime pi does not divide a, then
M localized at (pi) is zero (a is a unit there). -/
theorem localized_eq_zero_of_not_dvd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {π a : R} [(Ideal.span {π}).IsPrime] (hka : ∀ x : M, a • x = 0) (hnd : ¬ π ∣ a)
    (y : LocalizedModule (Ideal.span {π}).primeCompl M) : y = 0 := by
  have ha : a ∈ (Ideal.span {π}).primeCompl := fun h => hnd (Ideal.mem_span_singleton.mp h)
  induction y using LocalizedModule.induction_on with
  | h m s =>
    rw [← LocalizedModule.zero_mk (1 : (Ideal.span {π}).primeCompl), LocalizedModule.mk_eq]
    refine ⟨⟨a, ha⟩, ?_⟩
    simp [Submonoid.smul_def, hka, smul_comm a]

/-- **a f.g. torsion Lambda-module has nonzero localization at only finitely many height-one primes**. -/
theorem lambda_torsion_localized_support {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M]
    (ht : Module.IsTorsion (PowerSeries ℤ_[p]) M) :
    ∃ S : Finset (PowerSeries ℤ_[p]), ∀ π : PowerSeries ℤ_[p], ∀ hπ : Prime π,
      (∀ q ∈ S, ¬ Associated π q) →
        haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
        ∀ y : LocalizedModule (Ideal.span {π}).primeCompl M, y = 0 := by
  obtain ⟨a, ha, hka, S, hS⟩ := lambda_torsion_finite_support ht
  refine ⟨S, fun π hπ hout => ?_⟩
  haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  intro y
  refine localized_eq_zero_of_not_dvd hka (fun hd => ?_) y
  obtain ⟨q, hq, hassoc⟩ := hS π hπ hd
  exact hout q hq hassoc

#print axioms localized_eq_zero_of_not_dvd
#print axioms lambda_torsion_localized_support
