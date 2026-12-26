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


section Nak
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)
  {ι : Type*} [Fintype ι] (g : ι → M)

/-- **approximation step**: if g spans M mod I M, every e in I^n M is sum c_i g_i (c_i in I^n) plus an
element of I^(n+1) M. -/
theorem approx_step (hs : Submodule.span R (Set.range g) ⊔ I • ⊤ = ⊤) (n : ℕ) (e : M)
    (he : e ∈ I ^ n • (⊤ : Submodule R M)) :
    ∃ c : ι → R, (∀ i, c i ∈ I ^ n) ∧ e - ∑ i, c i • g i ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
  classical
  have hsplit : I ^ n • (⊤ : Submodule R M) =
      I ^ n • Submodule.span R (Set.range g) ⊔ I ^ (n + 1) • (⊤ : Submodule R M) := by
    conv_lhs => rw [← hs]
    rw [Submodule.smul_sup, pow_succ, Submodule.mul_smul]
  rw [hsplit] at he
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp he
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (I ^ n) g a).mp ha
  refine ⟨fun i => f i, hf, ?_⟩
  rw [← hsum, Finsupp.sum_fintype _ _ (fun i => zero_smul R (g i)), add_sub_cancel_left]
  exact hb


theorem mem_of_smul_top {J : Ideal R} {r : R} (h : r ∈ J • (⊤ : Submodule R R)) : r ∈ J := by
  have : J • (⊤ : Submodule R R) ≤ J := Submodule.smul_le.mpr fun a ha b _ => by
    rw [smul_eq_mul]; exact J.mul_mem_right b ha
  exact this h

theorem smul_top_of_mem {J : Ideal R} {r : R} (h : r ∈ J) : r ∈ J • (⊤ : Submodule R R) := by
  have := Submodule.smul_mem_smul h (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule R R))
  rwa [show r • (1 : R) = r from mul_one r] at this

/-- **complete Nakayama**: over an I-adically precomplete ring R, a finite family spanning an I-adically
Hausdorff module M modulo I M spans M. -/
theorem complete_nakayama [IsPrecomplete I R] [IsHausdorff I M]
    (hs : Submodule.span R (Set.range g) ⊔ I • ⊤ = ⊤) : Submodule.span R (Set.range g) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  choose c hc he' using fun (n : ℕ) (e : {e : M // e ∈ I ^ n • (⊤ : Submodule R M)}) =>
    approx_step I g hs n e.1 e.2
  let seq : (n : ℕ) → {e : M // e ∈ I ^ n • (⊤ : Submodule R M)} := fun n =>
    Nat.rec ⟨x, by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial⟩
      (fun n e => ⟨e.1 - ∑ i, c n e i • g i, he' n e⟩) n
  let coef : ℕ → ι → R := fun n i => c n (seq n) i
  let S : ℕ → ι → R := fun n i => ∑ k ∈ Finset.range n, coef k i
  have hid : ∀ n, x - ∑ i, S n i • g i = (seq n).1 := by
    intro n
    induction n with
    | zero => simp [S, seq]
    | succ n ih =>
      show x - ∑ i, (∑ k ∈ Finset.range (n + 1), coef k i) • g i = (seq n).1 - ∑ i, c n (seq n) i • g i
      rw [← ih]
      simp only [Finset.sum_range_succ, add_smul, Finset.sum_add_distrib, coef]
      abel
  have hcoef : ∀ k i, coef k i ∈ I ^ k := fun k i => hc k (seq k) i
  have hcauchy : ∀ i, ∀ {m n : ℕ}, m ≤ n → S m i ≡ S n i [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro i m n hmn
    rw [SModEq.sub_mem]
    have : S m i - S n i = -∑ k ∈ Finset.Ico m n, coef k i := by
      simp only [S]
      rw [← Finset.sum_range_add_sum_Ico _ hmn]
      ring
    rw [this]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => smul_top_of_mem ?_)
    exact Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1 (hcoef k i)
  choose C hC using fun i => IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (hcauchy i)
  have hx : x = ∑ i, C i • g i := by
    rw [← sub_eq_zero]
    apply IsHausdorff.haus (inferInstance : IsHausdorff I M)
    intro n
    rw [SModEq.zero]
    have e : x - ∑ i, C i • g i = (seq n).1 + ∑ i, (S n i - C i) • g i := by
      rw [← hid n]
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [e]
    refine Submodule.add_mem _ (seq n).2 (Submodule.sum_mem _ fun i _ => ?_)
    have hm : S n i - C i ∈ I ^ n := mem_of_smul_top ((SModEq.sub_mem).mp (hC i n))
    exact Submodule.smul_mem_smul hm Submodule.mem_top
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

end Nak


open CharacterModule

theorem smul_top_vanishes {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (J : Ideal R) (v : V)
    (hv : ∀ a ∈ J, a • v = 0) (c : CharacterModule V) (hc : c ∈ J • (⊤ : Submodule R (CharacterModule V))) :
    c v = 0 := by
  let K : Submodule R (CharacterModule V) :=
    { carrier := {d | ∀ r : R, d (r • v) = 0}
      add_mem' := fun {d₁ d₂} h₁ h₂ r => by
        show d₁ (r • v) + d₂ (r • v) = 0
        rw [h₁ r, h₂ r, add_zero]
      zero_mem' := fun r => rfl
      smul_mem' := fun s d hd r => by
        rw [CharacterModule.smul_apply, smul_smul]; exact hd (s * r) }
  have hle : J • (⊤ : Submodule R (CharacterModule V)) ≤ K := by
    rw [Submodule.smul_le]
    intro a ha d _ r
    rw [CharacterModule.smul_apply, smul_smul, mul_comm, ← smul_smul, hv a ha, smul_zero, map_zero]
  have := hle hc 1
  rwa [one_smul] at this

/-- **the dual of an I-power-torsion module is I-adically Hausdorff.** -/
theorem charModule_isHausdorff {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (I : Ideal R)
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ I ^ n, a • v = 0) : IsHausdorff I (CharacterModule V) := by
  refine ⟨fun c hc => ?_⟩
  ext v
  obtain ⟨n, hn⟩ := hV v
  exact smul_top_vanishes (I ^ n) v hn c ((SModEq.zero).mp (hc n))


/-- **characters vanishing on V[J] lie in J X** for J = (f_1, .., f_r): such a character factors through
v |-> (f_i v)_i, extends to V^r (Q/Z injective), and so equals sum_i f_i D_i. -/
theorem mem_smul_top_of_vanish {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {ι : Type*} [Fintype ι] (f : ι → R) (d : CharacterModule V)
    (hd : ∀ v : V, (∀ i, f i • v = 0) → d v = 0) :
    d ∈ Ideal.span (Set.range f) • (⊤ : Submodule R (CharacterModule V)) := by
  classical
  let φ : V →+ (ι → V) :=
    { toFun := fun v i => f i • v
      map_zero' := by funext i; exact smul_zero _
      map_add' := fun v w => by funext i; exact smul_add _ _ _ }
  have hker : φ.ker ≤ d.ker := fun v hv => hd v fun i => congrFun ((AddMonoidHom.mem_ker).mp hv) i
  let d₀ : V ⧸ φ.ker →+ AddCircle (1 : ℚ) := QuotientAddGroup.lift φ.ker d hker
  let e := QuotientAddGroup.quotientKerEquivRange φ
  let d₁ : φ.range →+ AddCircle (1 : ℚ) := d₀.comp e.symm.toAddMonoidHom
  obtain ⟨D, hD⟩ := dual_surjective_of_injective (R := ℤ) (φ.range.subtype.toIntLinearMap)
    Subtype.val_injective d₁
  -- D : (ι → V) →+ Q/Z, D restricted to range phi = d1
  have hdD : ∀ v, d v = D (φ v) := by
    intro v
    have h1 := congrArg (fun g : φ.range →+ AddCircle (1 : ℚ) => g ⟨φ v, AddMonoidHom.mem_range.mpr ⟨v, rfl⟩⟩) hD
    have h2 : e.symm ⟨φ v, AddMonoidHom.mem_range.mpr ⟨v, rfl⟩⟩ = (v : V ⧸ φ.ker) := by
      rw [AddEquiv.symm_apply_eq]; rfl
    change D (φ v) = d₀ (e.symm _) at h1
    rw [h1, h2]; rfl
  let Di : ι → CharacterModule V := fun i => D.comp (AddMonoidHom.single (fun _ => V) i)
  have hsum : d = ∑ i, f i • Di i := by
    ext v
    rw [hdD v]
    have hv : φ v = ∑ i, Pi.single i (f i • v) := by
      funext j; simp [φ, Finset.sum_apply, Pi.single_apply]
    let ev : CharacterModule V →+ AddCircle (1 : ℚ) :=
      { toFun := fun c => c v, map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [hv, map_sum, show (∑ i, f i • Di i) v = ev (∑ i, f i • Di i) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show D (Pi.single i (f i • v)) = (f i • Di i) v
    rw [CharacterModule.smul_apply]; rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self i)) Submodule.mem_top


theorem killed_of_gens {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {ι : Type*} (g : ι → R)
    (v : V) (h : ∀ i, g i • v = 0) : ∀ a ∈ Ideal.span (Set.range g), a • v = 0 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => exact zero_smul _ _
  | add x y _ _ hx hy => rw [add_smul, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_eq_mul, mul_smul, hx, smul_zero]

/-- **the dual of an I-power-torsion module is I-adically precomplete** (I^n finitely generated, e.g. over a
Noetherian ring): a Cauchy sequence of characters stabilizes on each V[I^n], and the pointwise limit is
congruent to the n-th term mod I^n X by mem_smul_top_of_vanish. -/
theorem charModule_isPrecomplete {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (I : Ideal R)
    (hfg : ∀ n : ℕ, (I ^ n).FG) (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ I ^ n, a • v = 0) :
    IsPrecomplete I (CharacterModule V) := by
  classical
  refine ⟨fun f hf => ?_⟩
  let N : V → ℕ := fun v => Nat.find (hV v)
  have hN : ∀ v, ∀ a ∈ I ^ N v, a • v = 0 := fun v => Nat.find_spec (hV v)
  -- terms agree on V[I^m] from index m on
  have hstab : ∀ (v : V) {m n : ℕ}, m ≤ n → (∀ a ∈ I ^ m, a • v = 0) → f m v = f n v := by
    intro v m n hmn hv
    have hd : f m - f n ∈ I ^ m • (⊤ : Submodule R (CharacterModule V)) := (SModEq.sub_mem).mp (hf hmn)
    have := smul_top_vanishes (I ^ m) v hv _ hd
    change f m v - f n v = 0 at this
    rw [sub_eq_zero] at this
    exact this
  let Lfun : V → AddCircle (1 : ℚ) := fun v => f (N v) v
  have hL : ∀ (v : V) (n : ℕ), N v ≤ n → Lfun v = f n v := fun v n h => hstab v h (hN v)
  let L : CharacterModule V :=
    { toFun := Lfun
      map_zero' := by
        show f (N 0) 0 = 0
        exact map_zero _
      map_add' := fun v w => by
        let K := max (N (v + w)) (max (N v) (N w))
        rw [hL (v + w) K (le_max_left _ _), hL v K (le_trans (le_max_left _ _) (le_max_right _ _)),
          hL w K (le_trans (le_max_right _ _) (le_max_right _ _)), map_add] }
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem]
  obtain ⟨s, hs⟩ := hfg n
  have hspan : Ideal.span (Set.range (fun x : s => (x : R))) = I ^ n := by
    rw [Subtype.range_coe_subtype, Finset.setOf_mem]; exact hs
  rw [← hspan]
  refine mem_smul_top_of_vanish (fun x : s => (x : R)) _ fun v hv => ?_
  have hvn : ∀ a ∈ I ^ n, a • v = 0 := by
    rw [← hspan]; exact killed_of_gens _ v hv
  have hNn : N v ≤ n := Nat.find_min' (hV v) hvn
  change f n v - Lfun v = 0
  rw [sub_eq_zero]
  exact (hL v n hNn).symm


abbrev QZ := AddCircle (1 : ℚ)

theorem torsion_encard (n : ℕ) (hn : 0 < n) : {u : QZ | n • u = 0}.encard ≤ n := by
  have hreg : IsSMulRegular ℚ n := fun a b h => by
    have h' : (n : ℚ) * a = (n : ℚ) * b := by simpa [nsmul_eq_mul] using h
    exact mul_left_cancel₀ (by exact_mod_cast hn.ne') h'
  exact AddCircle.card_torsion_le_of_isSMulRegular (p := (1 : ℚ)) n hn.ne' hreg

theorem torsion_finite (n : ℕ) (hn : 0 < n) : {u : QZ | n • u = 0}.Finite :=
  Set.finite_of_encard_le_coe (torsion_encard n hn)

theorem torsion_card_le (n : ℕ) (hn : 0 < n) : Nat.card {u : QZ // n • u = 0} ≤ n := by
  have e : Nat.card {u : QZ // n • u = 0} = ({u : QZ | n • u = 0}).ncard := Nat.card_coe_set_eq _
  rw [e]
  have h2 := (torsion_finite n hn).cast_ncard_eq
  have : (({u : QZ | n • u = 0}).ncard : ℕ∞) ≤ n := h2 ▸ torsion_encard n hn
  exact_mod_cast this

/-- characters of a finite group land in the |F|-torsion, so there are finitely many. -/
theorem finite_chars (F : Type*) [AddCommGroup F] [Finite F] : Finite (F →+ QZ) := by
  classical
  have hN : 0 < Nat.card F := Nat.card_pos
  haveI : Finite {u : QZ // Nat.card F • u = 0} := (torsion_finite _ hN).to_subtype
  refine Finite.of_injective (fun c : F →+ QZ => fun y : F => (⟨c y, by
    rw [← map_nsmul, card_nsmul_eq_zero', map_zero]⟩ : {u : QZ // Nat.card F • u = 0})) ?_
  intro c d h
  ext y
  exact congrArg Subtype.val (congrFun h y)

/-- characters of a cyclic group zmultiples x inject into the n-torsion, n = order of x. -/
theorem card_chars_cyclic_le {F : Type*} [AddCommGroup F] [Finite F] (x : F) :
    Nat.card (AddSubgroup.zmultiples x →+ QZ) ≤ addOrderOf x := by
  have hpos : 0 < addOrderOf x := addOrderOf_pos x
  haveI : Finite {u : QZ // addOrderOf x • u = 0} := (torsion_finite _ hpos).to_subtype
  refine le_trans (Nat.card_le_card_of_injective (fun c => (⟨c ⟨x, AddSubgroup.mem_zmultiples x⟩, by
    rw [← map_nsmul]
    have : addOrderOf x • (⟨x, AddSubgroup.mem_zmultiples x⟩ : AddSubgroup.zmultiples x) = 0 :=
      Subtype.ext (by simp [addOrderOf_nsmul_eq_zero])
    rw [this, map_zero]⟩ : {u : QZ // addOrderOf x • u = 0})) ?_) (torsion_card_le _ hpos)
  intro c d h
  have hx : c ⟨x, AddSubgroup.mem_zmultiples x⟩ = d ⟨x, AddSubgroup.mem_zmultiples x⟩ := congrArg Subtype.val h
  ext ⟨y, hy⟩
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  have e : (⟨k • x, hy⟩ : AddSubgroup.zmultiples x) = k • ⟨x, AddSubgroup.mem_zmultiples x⟩ := rfl
  rw [e, map_zsmul, map_zsmul, hx]


/-- **#Hom(F, Q/Z) <= #F** for finite F, by strong induction on #F. -/
theorem card_chars_le : ∀ (n : ℕ) (F : Type) [AddCommGroup F] [Finite F], Nat.card F = n →
    Nat.card (F →+ QZ) ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F _ _ hF
  haveI := finite_chars F
  by_cases hs : Subsingleton F
  · haveI : Subsingleton (F →+ QZ) := ⟨fun a b => by
      ext y; rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
    rw [← hF]
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩]
    exact Nat.card_pos
  · obtain ⟨x, hx⟩ : ∃ x : F, x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hs ⟨fun a b => by rw [h a, h b]⟩
    let C := AddSubgroup.zmultiples x
    haveI := finite_chars C
    let r : (F →+ QZ) →+ (C →+ QZ) :=
      { toFun := fun c => c.comp C.subtype
        map_zero' := AddMonoidHom.zero_comp _
        map_add' := fun a b => AddMonoidHom.add_comp a b _ }
    have hpos : 0 < addOrderOf x := addOrderOf_pos x
    have hne1 : addOrderOf x ≠ 1 := fun h => hx (by
      have := addOrderOf_nsmul_eq_zero x
      rwa [h, one_nsmul] at this)
    have hFC : Nat.card F = Nat.card (F ⧸ C) * addOrderOf x := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C, Nat.card_zmultiples]
    have hlt : Nat.card (F ⧸ C) < n := by
      rw [← hF, hFC]
      exact lt_mul_of_one_lt_right Nat.card_pos (by omega)
    have hker : Nat.card r.ker ≤ Nat.card (F ⧸ C) := by
      have hinj : Function.Injective (fun c : r.ker => QuotientAddGroup.lift C c.1 (fun y hy => by
          have := congrArg (fun f : C →+ QZ => f ⟨y, hy⟩) ((AddMonoidHom.mem_ker).mp c.2)
          exact this)) := by
        intro c d h
        apply Subtype.ext
        ext y
        exact congrArg (fun f : F ⧸ C →+ QZ => f (y : F ⧸ C)) h
      haveI := finite_chars (F ⧸ C)
      exact le_trans (Nat.card_le_card_of_injective _ hinj) (ih _ hlt (F ⧸ C) rfl)
    have hrange : Nat.card r.range ≤ addOrderOf x :=
      le_trans (Nat.card_le_card_of_injective (fun y : r.range => y.1) Subtype.val_injective)
        (card_chars_cyclic_le x)
    have hsplit : Nat.card (F →+ QZ) = Nat.card r.ker * Nat.card r.range := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup r.ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange r).toEquiv, mul_comm]
    rw [hsplit, ← hF, hFC]
    exact Nat.mul_le_mul hker hrange

/-- **a finite abelian group and its Q/Z-character group have the same order.** -/
theorem card_chars (F : Type) [AddCommGroup F] [Finite F] : Nat.card (F →+ QZ) = Nat.card F := by
  haveI := finite_chars F
  haveI := finite_chars (F →+ QZ)
  refine le_antisymm (card_chars_le _ F rfl) ?_
  let ev : F → ((F →+ QZ) →+ QZ) := fun x =>
    { toFun := fun c => c x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro x y h
    have hc : ∀ c : CharacterModule F, c (x - y) = 0 := fun c => by
      have := congrArg (fun f : (F →+ QZ) →+ QZ => f c) h
      change c x = c y at this
      rw [map_sub, this, sub_self]
    exact sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply hc)
  exact le_trans (Nat.card_le_card_of_injective ev hinj) (card_chars_le _ (F →+ QZ) rfl)


open PowerSeries

/-- **the compact Iwasawa module is finitely generated**: if every element of a Lambda-module V is killed by
some power of m = (p, T) and V[m] is finite, then X = Hom(V, Q/Z) is a finitely generated Lambda-module
(complete Nakayama: Lambda complete (I136), X complete (I130c/I132c), X/mX = V[m]^dual finite). -/
theorem dual_finite_of_finite_socle {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [hsoc : Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))] :
    Module.Finite (PowerSeries ℤ_[p]) (CharacterModule V) := by
  classical
  let Λ := PowerSeries ℤ_[p]
  let X := CharacterModule V
  let S := Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p]))
  haveI : IsAdicComplete (mLam p) (PowerSeries ℤ_[p]) := lambda_isAdicComplete
  have hfg : ∀ n : ℕ, (mLam p ^ n).FG := fun n => IsNoetherian.noetherian _
  haveI : IsHausdorff (mLam p) X := charModule_isHausdorff (mLam p) hV
  -- generators of m as a family
  let f : Fin 2 → PowerSeries ℤ_[p] := ![C (p : ℤ_[p]), PowerSeries.X]
  have hf : Ideal.span (Set.range f) = mLam p := by
    congr 1; ext x; simp [f, Fin.exists_fin_two, eq_comm, or_comm]
  -- restriction to V[m]
  let r : X → (S →+ QZ) := fun c => (c : V →+ QZ).comp S.subtype.toAddMonoidHom
  haveI : Finite (S →+ QZ) := finite_chars S
  -- X / mX is finite: the classes inject into Hom(V[m], Q/Z)
  have hker : ∀ c d : X, r c = r d → c - d ∈ mLam p • (⊤ : Submodule (PowerSeries ℤ_[p]) X) := by
    intro c d hcd
    rw [← hf]
    refine mem_smul_top_of_vanish f (c - d) fun v hv => ?_
    have hvS : v ∈ S := by
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨a, ha⟩
      rw [← hf] at ha
      exact killed_of_gens f v hv a ha
    have := congrArg (fun g : S →+ QZ => g ⟨v, hvS⟩) hcd
    change c v = d v at this
    change c v - d v = 0
    rw [this, sub_self]
  haveI hQ : Finite (X ⧸ mLam p • (⊤ : Submodule (PowerSeries ℤ_[p]) X)) := by
    refine Finite.of_injective (fun q => r (Quotient.out q)) fun q₁ q₂ h => ?_
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound ((Submodule.quotientRel_def _).mpr (hker _ _ h))
  haveI : Fintype (X ⧸ mLam p • (⊤ : Submodule (PowerSeries ℤ_[p]) X)) := Fintype.ofFinite _
  let g : (X ⧸ mLam p • (⊤ : Submodule (PowerSeries ℤ_[p]) X)) → X := fun q => Quotient.out q
  have hs : Submodule.span (PowerSeries ℤ_[p]) (Set.range g) ⊔ mLam p • ⊤ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x - g (Submodule.Quotient.mk x) ∈ mLam p • (⊤ : Submodule (PowerSeries ℤ_[p]) X) := by
      have h := Quotient.out_eq (Submodule.Quotient.mk x : X ⧸ mLam p • (⊤ : Submodule (PowerSeries ℤ_[p]) X))
      exact (Submodule.Quotient.eq _).mp h.symm
    have : x = g (Submodule.Quotient.mk x) + (x - g (Submodule.Quotient.mk x)) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_range_self _)) hx
  have htop := complete_nakayama (mLam p) g hs
  exact ⟨⟨(Finset.univ.image g), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact htop⟩⟩


#print axioms dual_finite_of_finite_socle
