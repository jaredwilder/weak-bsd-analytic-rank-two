import Mathlib

/-! Lambda = Z_p[[T]] is (p, T)-adically Hausdorff: (p, T)^n is contained in the ideal J_n of power series
whose k-th coefficient is divisible by p^(n-k) for k < n, and an element of every J_n has every coefficient
divisible by every power of p, so it is 0. -/

open PowerSeries

variable {p : ℕ} [Fact p.Prime]

/-- J_n: p^(n-k) divides the k-th coefficient for k < n. -/
def Jn (p : ℕ) [Fact p.Prime] (n : ℕ) : Ideal (PowerSeries ℤ_[p]) where
  carrier := {g | ∀ k < n, (p : ℤ_[p]) ^ (n - k) ∣ coeff k g}
  add_mem' := fun {a b} ha hb k hk => by rw [map_add]; exact dvd_add (ha k hk) (hb k hk)
  zero_mem' := fun k _ => by simp
  smul_mem' := fun c g hg k hk => by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.dvd_sum fun x hx => ?_
    have hj : x.2 ≤ k := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ (by omega)).trans (hg x.2 (by omega))) _

theorem Cp_mul_mem {n : ℕ} {b : PowerSeries ℤ_[p]} (hb : b ∈ Jn p n) : C (p : ℤ_[p]) * b ∈ Jn p (n + 1) := by
  intro k hk
  rw [coeff_C_mul]
  rcases Nat.lt_or_ge k n with h | h
  · rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ, mul_comm]
    exact mul_dvd_mul_left _ (hb k h)
  · rw [show n + 1 - k = 1 by omega, pow_one]
    exact dvd_mul_right _ _

theorem X_mul_mem {n : ℕ} {b : PowerSeries ℤ_[p]} (hb : b ∈ Jn p n) : X * b ∈ Jn p (n + 1) := by
  intro k hk
  rcases k with _ | j
  · rw [coeff_zero_X_mul]; exact dvd_zero _
  · rw [coeff_succ_X_mul, show n + 1 - (j + 1) = n - j by omega]
    exact hb j (by omega)

/-- the maximal ideal (p, T). -/
noncomputable abbrev mLam (p : ℕ) [Fact p.Prime] : Ideal (PowerSeries ℤ_[p]) := Ideal.span {C (p : ℤ_[p]), X}

theorem mLam_pow_le (n : ℕ) : mLam p ^ n ≤ Jn p n := by
  induction n with
  | zero => intro g _ k hk; omega
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hb
    have e : a * (r * C (p : ℤ_[p]) + s * X) = r * (C (p : ℤ_[p]) * a) + s * (X * a) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Cp_mul_mem (ih ha)))
      (Ideal.mul_mem_left _ _ (X_mul_mem (ih ha)))

theorem padic_eq_zero_of_dvd_all {x : ℤ_[p]} (h : ∀ m : ℕ, (p : ℤ_[p]) ^ m ∣ x) : x = 0 := by
  by_contra hx
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp
    (Ideal.mem_span_singleton.mpr (h _))
  omega

/-- **Lambda is (p, T)-adically Hausdorff.** -/
theorem lambda_isHausdorff : IsHausdorff (mLam p) (PowerSeries ℤ_[p]) := by
  refine ⟨fun x hx => ?_⟩
  ext k
  rw [map_zero]
  apply padic_eq_zero_of_dvd_all
  intro m
  have hmem : x ∈ mLam p ^ (m + k + 1) := by
    have := (SModEq.zero).mp (hx (m + k + 1))
    have hle : mLam p ^ (m + k + 1) • (⊤ : Submodule (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p])) ≤
        mLam p ^ (m + k + 1) := Submodule.smul_le.mpr fun a ha b _ => by
      rw [smul_eq_mul]; exact Ideal.mul_mem_right b _ ha
    exact hle this
  have := mLam_pow_le (m + k + 1) hmem k (by omega)
  exact (pow_dvd_pow _ (by omega)).trans this


/-- **J_n <= (p, T)^n**: split g into its low part sum_{k<n} C(c_k) T^k (each term p^(n-k) u T^k in
(p,T)^n) and T^n h. -/
theorem Jn_le_mLam_pow (n : ℕ) : Jn p n ≤ mLam p ^ n := by
  intro g hg
  classical
  let S : PowerSeries ℤ_[p] := ∑ k ∈ Finset.range n, C (coeff k g) * X ^ k
  have hcoeffS : ∀ j, coeff j S = if j < n then coeff j g else 0 := by
    intro j
    simp only [S, map_sum, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range n) j (fun k => coeff k g)]
    simp [Finset.mem_range]
  have hdvd : (X : PowerSeries ℤ_[p]) ^ n ∣ g - S := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hcoeffS, if_pos hm, sub_self]
  obtain ⟨h, hh⟩ := hdvd
  have hg' : g = S + X ^ n * h := by rw [← hh]; ring
  rw [hg']
  have hXm : (X : PowerSeries ℤ_[p]) ∈ mLam p := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hpm : C (p : ℤ_[p]) ∈ mLam p := Ideal.subset_span (Set.mem_insert _ _)
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun k hk => ?_) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hXm n))
  have hkn : k < n := Finset.mem_range.mp hk
  obtain ⟨u, hu⟩ := hg k hkn
  rw [hu, map_mul, map_pow, show mLam p ^ n = mLam p ^ (n - k) * mLam p ^ k by
    rw [← pow_add, Nat.sub_add_cancel hkn.le], mul_assoc]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hpm _) (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hXm _))

/-- (p, T)^n = J_n. -/
theorem mLam_pow_eq (n : ℕ) : mLam p ^ n = Jn p n := le_antisymm (mLam_pow_le n) (Jn_le_mLam_pow n)


theorem ideal_of_smul_top {R : Type*} [CommRing R] {J : Ideal R} {r : R}
    (h : r ∈ J • (⊤ : Submodule R R)) : r ∈ J :=
  (Submodule.smul_le.mpr fun a ha b _ => by rw [smul_eq_mul]; exact J.mul_mem_right b ha) h

theorem smul_top_of_ideal {R : Type*} [CommRing R] {J : Ideal R} {r : R} (h : r ∈ J) :
    r ∈ J • (⊤ : Submodule R R) := by
  have := Submodule.smul_mem_smul h (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule R R))
  rwa [show r • (1 : R) = r from mul_one r] at this

theorem padic_pow_mem_iff (j : ℕ) (x : ℤ_[p]) :
    x ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ j ↔ (p : ℤ_[p]) ^ j ∣ x := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- **Lambda is (p, T)-adically precomplete**: a (p,T)-Cauchy sequence converges coefficientwise in Z_p. -/
theorem lambda_isPrecomplete : IsPrecomplete (mLam p) (PowerSeries ℤ_[p]) := by
  refine ⟨fun f hf => ?_⟩
  have hdiff : ∀ {m n : ℕ}, m ≤ n → ∀ k < m, (p : ℤ_[p]) ^ (m - k) ∣ coeff k (f m) - coeff k (f n) := by
    intro m n hmn k hk
    have h1 := ideal_of_smul_top ((SModEq.sub_mem).mp (hf hmn))
    rw [mLam_pow_eq] at h1
    have := h1 k hk
    rwa [map_sub] at this
  -- the shifted coefficient sequences are p-adically Cauchy
  have hcauchy : ∀ k, ∀ {i j : ℕ}, i ≤ j → coeff k (f (i + k)) ≡ coeff k (f (j + k))
      [SMOD (IsLocalRing.maximalIdeal ℤ_[p] ^ i • (⊤ : Submodule ℤ_[p] ℤ_[p]))] := by
    intro k i j hij
    rw [SModEq.sub_mem]
    apply smul_top_of_ideal
    rw [padic_pow_mem_iff]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [pow_zero]; exact one_dvd _
    · have := hdiff (m := i + k) (n := j + k) (by omega) k (by omega)
      rwa [show i + k - k = i by omega] at this
  choose c hc using fun k => IsPrecomplete.prec (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p])
    (hcauchy k)
  refine ⟨PowerSeries.mk c, fun n => ?_⟩
  rw [SModEq.sub_mem]
  apply smul_top_of_ideal
  rw [mLam_pow_eq]
  intro k hk
  have h1 := hc k (n - k)
  rw [SModEq.sub_mem] at h1
  have h2 := (padic_pow_mem_iff (n - k) _).mp (ideal_of_smul_top h1)
  rw [show n - k + k = n by omega] at h2
  rwa [map_sub, coeff_mk]

/-- **Lambda = Z_p[[T]] is (p, T)-adically complete.** -/
theorem lambda_isAdicComplete : IsAdicComplete (mLam p) (PowerSeries ℤ_[p]) :=
  { toIsHausdorff := lambda_isHausdorff, toIsPrecomplete := lambda_isPrecomplete }

#print axioms lambda_isPrecomplete
#print axioms lambda_isAdicComplete
