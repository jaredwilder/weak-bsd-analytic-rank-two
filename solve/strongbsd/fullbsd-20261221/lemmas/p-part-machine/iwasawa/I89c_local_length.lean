import Mathlib

/-! The structure theorem for p-adic L-functions in the Iwasawa algebra Lambda = Z_p[[T]]: every nonzero
g in Z_p[[T]] is p^mu * (distinguished polynomial) * (unit). The mu-split is proved here; the rest is
Mathlib's Weierstrass preparation. Applied to L_p(E, T) (C16L12: a bounded measure, so an element of
Lambda) it gives the analytic mu- and lambda-invariants of the Iwasawa main conjecture. -/

open PowerSeries

variable {p : ℕ} [Fact p.Prime]

/-- **the mu-split**: g = p^mu * g0 with g0 nonzero mod p. -/
theorem exists_mu_split (g : PowerSeries ℤ_[p]) (hg : g ≠ 0) :
    ∃ (μ : ℕ) (g₀ : PowerSeries ℤ_[p]), g = ((p : ℤ_[p]) ^ μ) • g₀ ∧
      g₀.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
  classical
  have hex : ∃ k, ∃ n, coeff n g ≠ 0 ∧ (coeff n g).valuation = k := by
    obtain ⟨n, hn⟩ : ∃ n, coeff n g ≠ 0 := by
      by_contra h
      push_neg at h
      exact hg (by ext n; simpa using h n)
    exact ⟨_, n, hn, rfl⟩
  set μ := Nat.find hex with hμ
  obtain ⟨n₀, hn₀, hv₀⟩ := Nat.find_spec hex
  have hdvd : ∀ n, ∃ c, coeff n g = (p : ℤ_[p]) ^ μ * c := by
    intro n
    by_cases h : coeff n g = 0
    · exact ⟨0, by simp [h]⟩
    · have hle : μ ≤ (coeff n g).valuation := Nat.find_min' hex ⟨n, h, rfl⟩
      obtain ⟨c, hc⟩ :=
        Ideal.mem_span_singleton'.mp ((PadicInt.mem_span_pow_iff_le_valuation _ h μ).mpr hle)
      exact ⟨c, by rw [← hc, mul_comm]⟩
  choose c hc using hdvd
  refine ⟨μ, PowerSeries.mk c, ?_, ?_⟩
  · ext n
    simp [hc n]
  · intro h0
    have hz := congrArg (coeff n₀) h0
    simp only [coeff_map, coeff_mk, map_zero] at hz
    have hcne : c n₀ ≠ 0 := by
      intro hz'
      apply hn₀
      rw [hc n₀, hz', mul_zero]
    have hval : (c n₀).valuation = 0 := by
      have e := congrArg PadicInt.valuation (hc n₀)
      rw [PadicInt.valuation_p_pow_mul _ _ hcne, hv₀] at e
      omega
    have hu : IsUnit (c n₀) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation hcne, hval]
      simp
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu hz

/-- **the p-adic Weierstrass structure theorem**: every nonzero g in Z_p[[T]] is
p^mu * f * h with f a distinguished polynomial and h a unit power series. -/
theorem padic_weierstrass_structure (g : PowerSeries ℤ_[p]) (hg : g ≠ 0) :
    ∃ (μ : ℕ) (g₀ : PowerSeries ℤ_[p]) (f : Polynomial ℤ_[p]) (h : PowerSeries ℤ_[p]),
      g = ((p : ℤ_[p]) ^ μ) • g₀ ∧ g₀.IsWeierstrassFactorization f h := by
  obtain ⟨μ, g₀, hg₀, hmap⟩ := exists_mu_split g hg
  obtain ⟨f, h, H⟩ := g₀.exists_isWeierstrassFactorization hmap
  exact ⟨μ, g₀, f, h, hg₀, H⟩


theorem residue_p_eq_zero : IsLocalRing.residue ℤ_[p] (p : ℤ_[p]) = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span rfl

theorem smul_pow_cancel {k : ℕ} {a b : PowerSeries ℤ_[p]}
    (h : ((p : ℤ_[p]) ^ k) • a = ((p : ℤ_[p]) ^ k) • b) : a = b := by
  have hp : ((p : ℤ_[p]) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  ext n
  have e := congrArg (coeff n) h
  simp only [coeff_smul, smul_eq_mul] at e
  exact mul_left_cancel₀ hp e

theorem map_smul_pow_eq_zero {d : ℕ} (hd : 0 < d) (x : PowerSeries ℤ_[p]) :
    (((p : ℤ_[p]) ^ d) • x).map (IsLocalRing.residue ℤ_[p]) = 0 := by
  ext n
  simp only [coeff_map, coeff_smul, smul_eq_mul, map_mul, map_pow, residue_p_eq_zero, zero_pow hd.ne',
    zero_mul, map_zero]

/-- **mu and g0 are unique**: p^mu g0 = p^mu' g0' with g0, g0' nonzero mod p forces mu = mu' and
g0 = g0'; so mu(g) and lambda(g) = deg of the distinguished factor of g0 are invariants of g. -/
theorem mu_split_unique {μ μ' : ℕ} {g₀ g₀' : PowerSeries ℤ_[p]}
    (h : ((p : ℤ_[p]) ^ μ) • g₀ = ((p : ℤ_[p]) ^ μ') • g₀')
    (h0 : g₀.map (IsLocalRing.residue ℤ_[p]) ≠ 0) (h0' : g₀'.map (IsLocalRing.residue ℤ_[p]) ≠ 0) :
    μ = μ' ∧ g₀ = g₀' := by
  rcases lt_trichotomy μ μ' with hl | he | hg
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have e : ((p : ℤ_[p]) ^ (μ + d + 1)) • g₀' = ((p : ℤ_[p]) ^ μ) • (((p : ℤ_[p]) ^ (d + 1)) • g₀') := by
      rw [← mul_smul, ← pow_add]; rfl
    rw [e] at h
    have := smul_pow_cancel h
    apply h0
    rw [this]
    exact map_smul_pow_eq_zero (Nat.succ_pos d) g₀'
  · subst he
    exact ⟨rfl, smul_pow_cancel h⟩
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hg
    have e : ((p : ℤ_[p]) ^ (μ' + d + 1)) • g₀ = ((p : ℤ_[p]) ^ μ') • (((p : ℤ_[p]) ^ (d + 1)) • g₀) := by
      rw [← mul_smul, ← pow_add]; rfl
    rw [e] at h
    have := smul_pow_cancel h
    apply h0'
    rw [← this]
    exact map_smul_pow_eq_zero (Nat.succ_pos d) g₀


theorem constCoeff_eq_coeff_zero (φ : PowerSeries ℤ_[p]) : constantCoeff φ = coeff 0 φ :=
  (congrFun coeff_zero_eq_constantCoeff φ).symm

/-- **g(0) is a p-adic unit iff mu = 0 and lambda = 0**: for g = p^mu g0, the constant term of g is a
unit exactly when mu = 0 and the reduction of g0 mod p has order 0 (the degree of the distinguished
factor). For L_p(E,T) this is the analytic side of "L_p(E,0) a unit iff Sel_p^infty(E/Q_infty) = 0". -/
theorem constCoeff_isUnit_iff {μ : ℕ} {g g₀ : PowerSeries ℤ_[p]} (hg : g = ((p : ℤ_[p]) ^ μ) • g₀) :
    IsUnit (constantCoeff g) ↔ μ = 0 ∧ (g₀.map (IsLocalRing.residue ℤ_[p])).order = 0 := by
  have hc : constantCoeff g = (p : ℤ_[p]) ^ μ * constantCoeff g₀ := by
    rw [hg, constCoeff_eq_coeff_zero, constCoeff_eq_coeff_zero, coeff_smul, smul_eq_mul]
  have ho : (g₀.map (IsLocalRing.residue ℤ_[p])).order = 0 ↔ IsUnit (constantCoeff g₀) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have e := order_ne_zero_iff_constCoeff_eq_zero (φ := g₀.map (IsLocalRing.residue ℤ_[p]))
    have key : constantCoeff (g₀.map (IsLocalRing.residue ℤ_[p])) =
        IsLocalRing.residue ℤ_[p] (constantCoeff g₀) := by
      rw [← congrFun (coeff_zero_eq_constantCoeff (R := IsLocalRing.ResidueField ℤ_[p])),
        coeff_map, constCoeff_eq_coeff_zero]
    rw [key] at e
    constructor
    · intro h0 hz
      exact e.mpr hz h0
    · intro hne
      by_contra hn
      exact hne (e.mp hn)
  have hpu : ¬ IsUnit (p : ℤ_[p]) := fun h =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h residue_p_eq_zero
  have hμ : IsUnit ((p : ℤ_[p]) ^ μ) ↔ μ = 0 := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · subst h; simp
    · rw [isUnit_pow_iff h.ne']
      exact ⟨fun hu => absurd hu hpu, fun h' => by omega⟩
  rw [hc, IsUnit.mul_iff, hμ, ho]


/-- **lambda is a Z_p-rank**: if g0 = f * h is a Weierstrass factorization (f distinguished, h a unit),
then Lambda/(g0) is a free Z_p-module of rank deg f = lambda. For a mu = 0 characteristic power series
of a Selmer group this is the Z_p-corank lambda of Sel_p^infty(E/Q_infty). -/
theorem lambda_is_rank {g₀ : PowerSeries ℤ_[p]} {f : Polynomial ℤ_[p]} {h : PowerSeries ℤ_[p]}
    (H : g₀.IsWeierstrassFactorization f h) :
    Module.Free ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {g₀}) ∧
      Module.finrank ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {g₀}) = f.natDegree := by
  let pb := AdjoinRoot.powerBasis' H.isDistinguishedAt.monic
  let e : AdjoinRoot f ≃ₗ[ℤ_[p]] (PowerSeries ℤ_[p] ⧸ Ideal.span {g₀}) :=
    H.algEquivQuotient.toLinearEquiv
  haveI : Module.Free ℤ_[p] (AdjoinRoot f) := Module.Free.of_basis pb.basis
  refine ⟨Module.Free.of_equiv e, ?_⟩
  rw [← e.finrank_eq, pb.finrank]
  first | rfl | simp [pb, AdjoinRoot.powerBasis']


/-- in Z_p, divisibility of nonzero elements bounds valuations. -/
theorem valuation_le_of_dvd {x y : ℤ_[p]} (h : x ∣ y) (hy : y ≠ 0) : x.valuation ≤ y.valuation := by
  obtain ⟨c, rfl⟩ := h
  have hx : x ≠ 0 := left_ne_zero_of_mul hy
  have hc : c ≠ 0 := right_ne_zero_of_mul hy
  rw [PadicInt.valuation_mul hx hc]
  exact Nat.le_add_right _ _

/-- **a Lambda-divisibility bounds the value at T = 0**: if g1 | g2 in Z_p[[T]] and g2(0) != 0 then
v_p(g1(0)) <= v_p(g2(0)). With g1 = the characteristic power series of Sel_p^infty(E/Q_infty) and
g2 = L_p(E,T), this turns Kato's divisibility into the p-part upper bound on #Sha. -/
theorem constCoeff_valuation_le_of_dvd {g₁ g₂ : PowerSeries ℤ_[p]} (h : g₁ ∣ g₂)
    (h0 : constantCoeff g₂ ≠ 0) : (constantCoeff g₁).valuation ≤ (constantCoeff g₂).valuation :=
  valuation_le_of_dvd (map_dvd _ h) h0

/-- **both divisibilities give equality at T = 0** (the main conjecture as an equality of ideals gives the
exact p-part). -/
theorem constCoeff_valuation_eq_of_dvd_dvd {g₁ g₂ : PowerSeries ℤ_[p]} (h₁ : g₁ ∣ g₂) (h₂ : g₂ ∣ g₁)
    (h0 : constantCoeff g₂ ≠ 0) : (constantCoeff g₁).valuation = (constantCoeff g₂).valuation := by
  have h0' : constantCoeff g₁ ≠ 0 := fun hz => h0 (by
    obtain ⟨c, hc⟩ := map_dvd (constantCoeff (R := ℤ_[p])) h₁
    rw [hc, hz, zero_mul])
  exact le_antisymm (constCoeff_valuation_le_of_dvd h₁ h0) (constCoeff_valuation_le_of_dvd h₂ h0')

/-- **mu is additive**: for splits g = p^a g0 and c = p^b c0 (both nonzero mod p), g * c = p^(a+b) (g0 c0)
with g0 c0 nonzero mod p (the reduction ring is a domain). -/
theorem mu_split_mul {a b : ℕ} {g g₀ c c₀ : PowerSeries ℤ_[p]}
    (hg : g = ((p : ℤ_[p]) ^ a) • g₀) (hc : c = ((p : ℤ_[p]) ^ b) • c₀)
    (hg₀ : g₀.map (IsLocalRing.residue ℤ_[p]) ≠ 0) (hc₀ : c₀.map (IsLocalRing.residue ℤ_[p]) ≠ 0) :
    g * c = ((p : ℤ_[p]) ^ (a + b)) • (g₀ * c₀) ∧ (g₀ * c₀).map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [hg, hc, smul_mul_smul_comm, ← pow_add]
  · rw [map_mul]
    exact mul_ne_zero hg₀ hc₀

/-- **mu is monotone under divisibility**: g1 | g2 (g2 != 0) forces mu(g1) <= mu(g2). -/
theorem mu_le_of_dvd {a b : ℕ} {g₁ g₂ g₁₀ g₂₀ : PowerSeries ℤ_[p]} (h : g₁ ∣ g₂) (hne : g₂ ≠ 0)
    (h1 : g₁ = ((p : ℤ_[p]) ^ a) • g₁₀) (h2 : g₂ = ((p : ℤ_[p]) ^ b) • g₂₀)
    (h10 : g₁₀.map (IsLocalRing.residue ℤ_[p]) ≠ 0) (h20 : g₂₀.map (IsLocalRing.residue ℤ_[p]) ≠ 0) :
    a ≤ b := by
  obtain ⟨c, hc⟩ := h
  have hcne : c ≠ 0 := by rintro rfl; exact hne (by rw [hc, mul_zero])
  obtain ⟨μc, c₀, hc0, hcmap⟩ := exists_mu_split c hcne
  obtain ⟨e, emap⟩ := mu_split_mul h1 hc0 h10 hcmap
  have := mu_split_unique (h2.symm.trans (hc.trans e)) h20 emap
  omega


/-- #Z_p/(p^n) = p^n. -/
theorem card_quot_pow (n : ℕ) : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) = p ^ n := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hs : Function.Surjective (PadicInt.toZModPow (p := p) n) := fun k =>
    ⟨(k.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  rw [← PadicInt.ker_toZModPow n, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv,
    Nat.card_zmod]

/-- #Z_p/(x) = p^v_p(x) for x != 0. -/
theorem card_quot_span {x : ℤ_[p]} (hx : x ≠ 0) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {x}) = p ^ x.valuation := by
  have e : Ideal.span {x} = Ideal.span {(p : ℤ_[p]) ^ x.valuation} := by
    conv_lhs => rw [PadicInt.unitCoeff_spec hx]
    rw [mul_comm, Ideal.span_singleton_mul_right_unit (PadicInt.unitCoeff hx).isUnit]
  rw [e, card_quot_pow]

/-- evaluation at T = 0, taken mod g(0). -/
noncomputable def evalMod (g : PowerSeries ℤ_[p]) :
    PowerSeries ℤ_[p] →+* ℤ_[p] ⧸ Ideal.span {constantCoeff g} :=
  (Ideal.Quotient.mk _).comp constantCoeff

theorem ker_evalMod (g : PowerSeries ℤ_[p]) :
    RingHom.ker (evalMod g) = Ideal.span {g, (X : PowerSeries ℤ_[p])} := by
  ext φ
  rw [RingHom.mem_ker, evalMod, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton', Ideal.mem_span_pair]
  constructor
  · rintro ⟨c, hc⟩
    have hX : (X : PowerSeries ℤ_[p]) ∣ φ - C c * g := by
      rw [X_dvd_iff, map_sub, map_mul, constantCoeff_C, hc, sub_self]
    obtain ⟨ψ, hψ⟩ := hX
    exact ⟨C c, ψ, by rw [mul_comm ψ X, ← hψ]; ring⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨constantCoeff a, by simp⟩

/-- **the size of the Gamma-coinvariants is the value at T = 0**: #Lambda/(g, T) = p^v_p(g(0)). For a
Selmer group with characteristic power series g, this is the step of Mazur's Euler-characteristic
formula that turns v_p(L_p(E,0)) into the order of a finite group. -/
theorem card_coinvariants (g : PowerSeries ℤ_[p]) (h0 : constantCoeff g ≠ 0) :
    Nat.card (PowerSeries ℤ_[p] ⧸ Ideal.span {g, (X : PowerSeries ℤ_[p])}) =
      p ^ (constantCoeff g).valuation := by
  have hs : Function.Surjective (evalMod g) := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨C a, by simp [evalMod]⟩
  rw [← ker_evalMod, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv,
    card_quot_span h0]

/-- **divisibility orders the coinvariant sizes**: g1 | g2 with g2(0) != 0 gives
#Lambda/(g1, T) <= #Lambda/(g2, T) - Kato's direction as an inequality of orders of finite groups. -/
theorem card_coinvariants_le_of_dvd {g₁ g₂ : PowerSeries ℤ_[p]} (h : g₁ ∣ g₂) (h0 : constantCoeff g₂ ≠ 0) :
    Nat.card (PowerSeries ℤ_[p] ⧸ Ideal.span {g₁, (X : PowerSeries ℤ_[p])}) ≤
      Nat.card (PowerSeries ℤ_[p] ⧸ Ideal.span {g₂, (X : PowerSeries ℤ_[p])}) := by
  have h0' : constantCoeff g₁ ≠ 0 := fun hz => h0 (by
    obtain ⟨c, hc⟩ := map_dvd (constantCoeff (R := ℤ_[p])) h
    rw [hc, hz, zero_mul])
  rw [card_coinvariants g₁ h0', card_coinvariants g₂ h0]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (constCoeff_valuation_le_of_dvd h h0)


/-- **coinvariant sizes multiply**: #Lambda/(g1 g2, T) = #Lambda/(g1, T) * #Lambda/(g2, T). -/
theorem card_coinvariants_mul {g₁ g₂ : PowerSeries ℤ_[p]} (h0 : constantCoeff (g₁ * g₂) ≠ 0) :
    Nat.card (PowerSeries ℤ_[p] ⧸ Ideal.span {g₁ * g₂, (X : PowerSeries ℤ_[p])}) =
      Nat.card (PowerSeries ℤ_[p] ⧸ Ideal.span {g₁, (X : PowerSeries ℤ_[p])}) *
        Nat.card (PowerSeries ℤ_[p] ⧸ Ideal.span {g₂, (X : PowerSeries ℤ_[p])}) := by
  rw [map_mul] at h0
  have h1 : constantCoeff g₁ ≠ 0 := left_ne_zero_of_mul h0
  have h2 : constantCoeff g₂ ≠ 0 := right_ne_zero_of_mul h0
  rw [card_coinvariants _ (by rw [map_mul]; exact h0), card_coinvariants _ h1, card_coinvariants _ h2,
    map_mul, PadicInt.valuation_mul h1 h2, pow_add]

/-- **the elementary module**: for E = Lambda/(g1) x Lambda/(g2) (characteristic power series g1 g2),
the coinvariants E/TE have order #Lambda/(g1 g2, T) = p^v_p((g1 g2)(0)). -/
theorem card_coinvariants_prod {g₁ g₂ : PowerSeries ℤ_[p]} (h0 : constantCoeff (g₁ * g₂) ≠ 0) :
    Nat.card ((PowerSeries ℤ_[p] ⧸ Ideal.span {g₁, (X : PowerSeries ℤ_[p])}) ×
        (PowerSeries ℤ_[p] ⧸ Ideal.span {g₂, (X : PowerSeries ℤ_[p])})) =
      p ^ (constantCoeff (g₁ * g₂)).valuation := by
  rw [Nat.card_prod, ← card_coinvariants_mul h0, card_coinvariants _ h0]


/-- Lambda = Z_p[[T]] is a Noetherian local UFD (all from Mathlib instances). -/
theorem lambda_basic : IsDomain (PowerSeries ℤ_[p]) ∧ IsLocalRing (PowerSeries ℤ_[p]) ∧
    IsNoetherianRing (PowerSeries ℤ_[p]) ∧ UniqueFactorizationMonoid (PowerSeries ℤ_[p]) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem p_not_isUnit_lambda : ¬ IsUnit ((p : ℕ) : PowerSeries ℤ_[p]) := by
  rw [isUnit_iff_constantCoeff, map_natCast]
  exact fun h => (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h residue_p_eq_zero

theorem smul_eq_natCast_pow_mul (μ : ℕ) (g₀ : PowerSeries ℤ_[p]) :
    ((p : ℤ_[p]) ^ μ) • g₀ = ((p : ℕ) : PowerSeries ℤ_[p]) ^ μ * g₀ := by
  rw [smul_eq_C_mul, map_pow, map_natCast]

/-- **the prime elements of Lambda**: every irreducible element of Z_p[[T]] is associated to p or to a
distinguished polynomial (the generators of the height-one primes, the building blocks Lambda/(p^m),
Lambda/(f^k) of the structure theorem for torsion Lambda-modules). -/
theorem irreducible_lambda_classification {g : PowerSeries ℤ_[p]} (hg : Irreducible g) :
    Associated g ((p : ℕ) : PowerSeries ℤ_[p]) ∨
      ∃ f : Polynomial ℤ_[p], f.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
        Associated g (f : PowerSeries ℤ_[p]) := by
  obtain ⟨μ, g₀, hsplit, hmap⟩ := exists_mu_split g hg.ne_zero
  rw [smul_eq_natCast_pow_mul] at hsplit
  rcases Nat.eq_zero_or_pos μ with h0 | hpos
  · subst h0
    rw [pow_zero, one_mul] at hsplit
    obtain ⟨f, h, H⟩ := g₀.exists_isWeierstrassFactorization hmap
    refine Or.inr ⟨f, H.isDistinguishedAt, ?_⟩
    rw [hsplit, H.eq_mul]
    exact (associated_mul_unit_right _ _ H.isUnit).symm
  · left
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hpos
    have e : g = ((p : ℕ) : PowerSeries ℤ_[p]) * (((p : ℕ) : PowerSeries ℤ_[p]) ^ k * g₀) := by
      rw [hsplit, zero_add, pow_succ]; ring
    rcases hg.isUnit_or_isUnit e with hu | hu
    · exact absurd hu p_not_isUnit_lambda
    · rw [e]
      exact associated_mul_unit_left _ _ hu


/-- **the localization of a Noetherian domain at a nonzero principal prime is a DVR**. -/
theorem localization_principal_prime_dvr {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (π : R) (hπ : π ≠ 0) [(Ideal.span {π}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {π})) := by
  set P := Ideal.span {π}
  have hle := P.primeCompl_le_nonZeroDivisors
  haveI : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_localization hle
  haveI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime P)) :=
    IsLocalization.injective _ hle
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime P) =
      Ideal.span {algebraMap R (Localization.AtPrime P) π} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have hnf : ¬ IsField (Localization.AtPrime P) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact fun h => hπ (hinj (h.trans (map_zero _).symm))
  have hprinc : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrincipal := ⟨⟨_, hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P) hnf).out 1 5).mpr hprinc

/-- **Lambda at a height-one prime is a DVR**: for every prime element pi of Z_p[[T]] (p or an irreducible
distinguished polynomial, I77b), Lambda localized at (pi) is a discrete valuation ring - the local step of
the structure theorem for torsion Lambda-modules. -/
theorem lambda_localization_dvr {π : PowerSeries ℤ_[p]} (hπ : Prime π) :
    haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {π})) := by
  haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  exact localization_principal_prime_dvr π hπ.ne_zero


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


/-- **local structure**: for a f.g. torsion Lambda-module M and a prime element pi, the localization
M_(pi) over the DVR Lambda_(pi) is a finite direct sum of cyclic modules Lambda_(pi)/(q_i^e_i) (Mathlib's
PID structure theorem applied to the DVR of I78c). -/
theorem lambda_local_structure {M : Type} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] (ht : Module.IsTorsion (PowerSeries ℤ_[p]) M)
    {π : PowerSeries ℤ_[p]} (hπ : Prime π) :
    haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Localization.AtPrime (Ideal.span {π}))
      (_ : ∀ i, Irreducible (q i)) (e : ι → ℕ),
      Nonempty (LocalizedModule (Ideal.span {π}).primeCompl M ≃ₗ[Localization.AtPrime (Ideal.span {π})]
        DirectSum ι fun i => Localization.AtPrime (Ideal.span {π}) ⧸
          Submodule.span (Localization.AtPrime (Ideal.span {π})) {q i ^ e i}) := by
  haveI hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  haveI := lambda_localization_dvr hπ
  set P := Ideal.span {π}
  have hle := P.primeCompl_le_nonZeroDivisors
  haveI : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_localization hle
  haveI : Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
    Module.Finite.of_isLocalizedModule (S := P.primeCompl) (Rₚ := Localization.AtPrime P)
      (f := LocalizedModule.mkLinearMap P.primeCompl M)
  obtain ⟨a, ha, hka⟩ := exists_ne_zero_smul_eq_zero ht
  have hinj : Function.Injective (algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime P)) :=
    IsLocalization.injective _ hle
  have ha' : algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime P) a ∈
      nonZeroDivisors (Localization.AtPrime P) :=
    mem_nonZeroDivisors_of_ne_zero (fun h => ha (hinj (h.trans (map_zero _).symm)))
  have htL : Module.IsTorsion (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
    intro y
    refine ⟨⟨_, ha'⟩, ?_⟩
    induction y using LocalizedModule.induction_on with
    | h m s =>
      change algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime P) a • LocalizedModule.mk m s = 0
      rw [algebraMap_smul, LocalizedModule.smul'_mk, hka, LocalizedModule.zero_mk]
  exact Module.equiv_directSum_of_isTorsion htL


section
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem dvr_quot_simple {ϖ : R} (hϖ : Irreducible ϖ) : IsSimpleModule R (R ⧸ Ideal.span {ϖ}) := by
  rw [isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
  rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
  exact IsLocalRing.maximalIdeal.isMaximal R

/-- **length R/(pi^e) = e over a DVR.** -/
theorem dvr_length_quot_pow {ϖ : R} (hϖ : Irreducible ϖ) (e : ℕ) :
    Module.length R (R ⧸ Ideal.span {ϖ ^ e}) = e := by
  induction e with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one]
    haveI : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    simp [Module.length_eq_zero]
  | succ e ih =>
    have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
    let f : (R ⧸ Ideal.span {ϖ ^ e}) →ₗ[R] (R ⧸ Ideal.span {ϖ ^ (e + 1)}) :=
      (Ideal.span {ϖ ^ e}).mapQ (Ideal.span {ϖ ^ (e + 1)}) (LinearMap.mulLeft R ϖ) (by
        intro x hx
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        exact Ideal.mem_span_singleton'.mpr ⟨c, by simp [LinearMap.mulLeft_apply, pow_succ]; ring⟩)
    have hle : Ideal.span {ϖ ^ (e + 1)} ≤ Ideal.span {ϖ} :=
      Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self ϖ (Nat.succ_ne_zero e))
    let g : (R ⧸ Ideal.span {ϖ ^ (e + 1)}) →ₗ[R] (R ⧸ Ideal.span {ϖ}) := Submodule.factor hle
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      have h1 : ϖ * y ∈ Ideal.span {ϖ ^ (e + 1)} := (Submodule.Quotient.mk_eq_zero _).mp hx
      rw [Ideal.mem_span_singleton, pow_succ, mul_comm] at h1
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact (mul_dvd_mul_iff_left hϖ0).mp h1
    have hg : Function.Surjective g := Submodule.factor_surjective hle
    have H : Function.Exact f g := by
      intro y
      constructor
      · intro hz
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
        have hz' : z ∈ Ideal.span {ϖ} := (Submodule.Quotient.mk_eq_zero _).mp hz
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
        exact ⟨Submodule.Quotient.mk w, by
          change Submodule.Quotient.mk (ϖ * w) = _
          rw [mul_comm]; rfl⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
        change Submodule.Quotient.mk (ϖ * w) = (0 : R ⧸ Ideal.span {ϖ})
        rw [Submodule.Quotient.mk_eq_zero]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)
    haveI := dvr_quot_simple hϖ
    rw [Module.length_eq_add_of_exact f g hf hg H, ih, Module.length_eq_one]
    push_cast; rfl

end



/-- **length of a f.g. torsion module over a DVR is the sum of its elementary exponents.** -/
theorem dvr_torsion_length {R N : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (ht : Module.IsTorsion R N) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), Module.length R N = ((∑ i, e i : ℕ) : ℕ∞) := by
  classical
  obtain ⟨ι, hι, q, hq, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion ht
  refine ⟨ι, hι, e, ?_⟩
  rw [φ.length_eq, (DirectSum.linearEquivFunOnFintype R ι _).length_eq, Module.length_pi_of_fintype]
  push_cast
  exact Finset.sum_congr rfl fun i _ => dvr_length_quot_pow (hq i) (e i)

/-- **the characteristic exponent at a height-one prime is a finite natural number**: for a f.g. torsion
Lambda-module M and a prime element pi, the length of M_(pi) over the DVR Lambda_(pi) is sum_i e_i for
its elementary decomposition (I82, I88b). -/
theorem lambda_local_length {M : Type} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] (ht : Module.IsTorsion (PowerSeries ℤ_[p]) M)
    {π : PowerSeries ℤ_[p]} (hπ : Prime π) :
    haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      Module.length (Localization.AtPrime (Ideal.span {π}))
        (LocalizedModule (Ideal.span {π}).primeCompl M) = ((∑ i, e i : ℕ) : ℕ∞) := by
  haveI hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  haveI := lambda_localization_dvr hπ
  set P := Ideal.span {π}
  have hle := P.primeCompl_le_nonZeroDivisors
  haveI : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_localization hle
  haveI : Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
    Module.Finite.of_isLocalizedModule (S := P.primeCompl) (Rₚ := Localization.AtPrime P)
      (f := LocalizedModule.mkLinearMap P.primeCompl M)
  obtain ⟨a, ha, hka⟩ := exists_ne_zero_smul_eq_zero ht
  have hinj : Function.Injective (algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime P)) :=
    IsLocalization.injective _ hle
  have ha' : algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime P) a ∈
      nonZeroDivisors (Localization.AtPrime P) :=
    mem_nonZeroDivisors_of_ne_zero (fun h => ha (hinj (h.trans (map_zero _).symm)))
  have htL : Module.IsTorsion (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
    intro y
    refine ⟨⟨_, ha'⟩, ?_⟩
    induction y using LocalizedModule.induction_on with
    | h m s =>
      change algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime P) a • LocalizedModule.mk m s = 0
      rw [algebraMap_smul, LocalizedModule.smul'_mk, hka, LocalizedModule.zero_mk]
  exact dvr_torsion_length htL

#print axioms dvr_torsion_length
#print axioms lambda_local_length
