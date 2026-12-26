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


open Function LinearMap

section Count
variable {X₁ X₂ X₃ X₄ X₅ X₆ : Type*} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
  [AddCommGroup X₄] [AddCommGroup X₅] [AddCommGroup X₆]

theorem card_ker_mul_range' {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]
    (f : A →ₗ[ℤ] B) : Nat.card A = Nat.card (ker f) * Nat.card (range f) := by
  rw [Submodule.card_eq_card_quotient_mul_card (ker f), Nat.card_congr f.quotKerEquivRange.toEquiv]

theorem six_term_card_lin (f₁ : X₁ →ₗ[ℤ] X₂) (f₂ : X₂ →ₗ[ℤ] X₃) (f₃ : X₃ →ₗ[ℤ] X₄)
    (f₄ : X₄ →ₗ[ℤ] X₅) (f₅ : X₅ →ₗ[ℤ] X₆)
    (h₁ : Injective f₁) (e₂ : Exact f₁ f₂) (e₃ : Exact f₂ f₃) (e₄ : Exact f₃ f₄) (e₅ : Exact f₄ f₅)
    (h₆ : Surjective f₅) [Finite X₂] [Finite X₃] [Finite X₄] [Finite X₅] :
    Nat.card X₁ * Nat.card X₃ * Nat.card X₅ = Nat.card X₂ * Nat.card X₄ * Nat.card X₆ := by
  have c1 : Nat.card X₁ = Nat.card (range f₁) :=
    Nat.card_congr (LinearEquiv.ofInjective f₁ h₁).toEquiv
  have c2 := card_ker_mul_range' f₂
  have c3 := card_ker_mul_range' f₃
  have c4 := card_ker_mul_range' f₄
  have c5 := card_ker_mul_range' f₅
  have c6 : Nat.card X₆ = Nat.card (range f₅) := by
    rw [LinearMap.range_eq_top.mpr h₆]
    exact (Nat.card_congr (Submodule.topEquiv).toEquiv).symm
  rw [LinearMap.exact_iff.mp e₂] at c2
  rw [LinearMap.exact_iff.mp e₃] at c3
  rw [LinearMap.exact_iff.mp e₄] at c4
  rw [LinearMap.exact_iff.mp e₅] at c5
  rw [c1, c2, c3, c4, c5, c6]
  ring

theorem coker_card_eq_ker_card' {C : Type*} [AddCommGroup C] [Finite C] (t : C →ₗ[ℤ] C) :
    Nat.card (C ⧸ range t) = Nat.card (ker t) := by
  have h1 := Submodule.card_eq_card_quotient_mul_card (range t)
  have h2 := Submodule.card_eq_card_quotient_mul_card (ker t)
  rw [Nat.card_congr t.quotKerEquivRange.toEquiv] at h2
  have hpos : 0 < Nat.card (range t) := Nat.card_pos
  have e : Nat.card (C ⧸ range t) * Nat.card (range t) = Nat.card (ker t) * Nat.card (range t) := by
    rw [mul_comm, ← h1, h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos e

end Count

section Euler
variable {M N C : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup C]

theorem euler_char_invariance (i : M →ₗ[ℤ] N) (π : N →ₗ[ℤ] C) (hex : Exact i π) (hi : Injective i)
    (hπ : Surjective π) (tM : M →ₗ[ℤ] M) (tN : N →ₗ[ℤ] N) (tC : C →ₗ[ℤ] C)
    (h₁ : i ∘ₗ tM = tN ∘ₗ i) (h₂ : π ∘ₗ tN = tC ∘ₗ π) [Finite C]
    [Finite (ker tN)] [Finite (M ⧸ range tM)] [Finite (N ⧸ range tN)] :
    Nat.card (ker tM) * Nat.card (N ⧸ range tN) = Nat.card (ker tN) * Nat.card (M ⧸ range tM) := by
  have H₁ : ∀ m, i (tM m) = tN (i m) := fun m => LinearMap.congr_fun h₁ m
  have H₂ : ∀ n, π (tN n) = tC (π n) := fun n => LinearMap.congr_fun h₂ n
  let k₁ : ker tM →ₗ[ℤ] ker tN := i.restrict (fun x hx => by
    rw [mem_ker] at hx ⊢; rw [← H₁, hx, map_zero])
  let k₂ : ker tN →ₗ[ℤ] ker tC := π.restrict (fun x hx => by
    rw [mem_ker] at hx ⊢; rw [← H₂, hx, map_zero])
  let q₁ : (M ⧸ range tM) →ₗ[ℤ] (N ⧸ range tN) := (range tM).mapQ (range tN) i (by
    rintro _ ⟨m, rfl⟩; exact ⟨i m, (H₁ m).symm⟩)
  let q₂ : (N ⧸ range tN) →ₗ[ℤ] (C ⧸ range tC) := (range tN).mapQ (range tC) π (by
    rintro _ ⟨n, rfl⟩; exact ⟨π n, (H₂ n).symm⟩)
  let δ := SnakeLemma.δ' (i₁ := tM) (i₂ := tN) (i₃ := tC) (f₁ := i) (f₂ := π) (hf := hex)
    (g₁ := i) (g₂ := π) (hg := hex) (h₁ := h₁) (h₂ := h₂) (ι₃ := (ker tC).subtype)
    (hι₃ := LinearMap.exact_subtype_ker_map tC) (π₁ := (range tM).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range tM) hπ hi
  have eδr : Exact k₂ δ := SnakeLemma.exact_δ'_right (i₁ := tM) (i₂ := tN) (i₃ := tC) (f₁ := i)
    (f₂ := π) (hf := hex) (g₁ := i) (g₂ := π) (hg := hex) (h₁ := h₁) (h₂ := h₂)
    (ι₂ := (ker tN).subtype) (hι₂ := LinearMap.exact_subtype_ker_map tN) (ι₃ := (ker tC).subtype)
    (hι₃ := LinearMap.exact_subtype_ker_map tC) (π₁ := (range tM).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range tM) hπ hi k₂ (LinearMap.ext fun _ => rfl)
    (Submodule.injective_subtype _)
  have eδl : Exact δ q₁ := SnakeLemma.exact_δ'_left (i₁ := tM) (i₂ := tN) (i₃ := tC) (f₁ := i)
    (f₂ := π) (hf := hex) (g₁ := i) (g₂ := π) (hg := hex) (h₁ := h₁) (h₂ := h₂)
    (ι₃ := (ker tC).subtype) (hι₃ := LinearMap.exact_subtype_ker_map tC) (π₁ := (range tM).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range tM) (π₂ := (range tN).mkQ)
    (hπ₂ := LinearMap.exact_map_mkQ_range tN) hπ hi q₁ (LinearMap.ext fun _ => rfl)
    (Submodule.mkQ_surjective _)
  have ik₁ : Injective k₁ := fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
  have e₁₂ : Exact k₁ k₂ := by
    intro y
    constructor
    · intro h
      have hy : π y.1 = 0 := congrArg Subtype.val h
      obtain ⟨m, hm⟩ := (hex y.1).mp hy
      have hm0 : tM m = 0 := by
        apply hi
        rw [H₁, hm, map_zero]
        exact y.2
      exact ⟨⟨m, hm0⟩, Subtype.ext hm⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext ((hex _).mpr ⟨x.1, rfl⟩)
  have e₄₅ : Exact q₁ q₂ := by
    intro y
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ y
    constructor
    · intro h
      have h' : π n ∈ range tC := (Submodule.Quotient.mk_eq_zero _).mp h
      obtain ⟨c, hc⟩ := h'
      obtain ⟨n', rfl⟩ := hπ c
      have hz : π (n - tN n') = 0 := by rw [map_sub, H₂, hc, sub_self]
      obtain ⟨m, hm⟩ := (hex _).mp hz
      refine ⟨Submodule.Quotient.mk m, ?_⟩
      change Submodule.Quotient.mk (i m) = Submodule.Quotient.mk n
      rw [Submodule.Quotient.eq, hm]
      exact ⟨-n', by rw [map_neg]; abel⟩
    · rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← hx]
      change Submodule.Quotient.mk (π (i m)) = 0
      rw [(hex _).mpr ⟨m, rfl⟩]
      rfl
  have sq₂ : Surjective q₂ := by
    intro y
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨n, rfl⟩ := hπ c
    exact ⟨Submodule.Quotient.mk n, rfl⟩
  have key := six_term_card_lin k₁ k₂ δ q₁ q₂ ik₁ e₁₂ eδr eδl e₄₅ sq₂
  rw [coker_card_eq_ker_card' tC] at key
  have hpos : 0 < Nat.card (ker tC) := Nat.card_pos
  have e : Nat.card (ker tM) * Nat.card (N ⧸ range tN) * Nat.card (ker tC) =
      Nat.card (ker tN) * Nat.card (M ⧸ range tM) * Nat.card (ker tC) := by
    rw [mul_right_comm, key]
  exact Nat.eq_of_mul_eq_mul_right hpos e

end Euler


section EulerFormula
variable {p : ℕ} [Fact p.Prime]

/-- multiplication by T on R = Lambda/(g). -/
noncomputable def mulT (g : PowerSeries ℤ_[p]) :
    (PowerSeries ℤ_[p] ⧸ Ideal.span {g}) →ₗ[ℤ] (PowerSeries ℤ_[p] ⧸ Ideal.span {g}) :=
  LinearMap.mulLeft ℤ (Ideal.Quotient.mk (Ideal.span {g}) PowerSeries.X)

/-- **T is injective on Lambda/(g) when g(0) != 0** (no Gamma-invariants). -/
theorem mulT_injective {g : PowerSeries ℤ_[p]} (h0 : PowerSeries.constantCoeff g ≠ 0) :
    Function.Injective (mulT g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hm : PowerSeries.X * φ ∈ Ideal.span {g} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hr
  obtain ⟨ψ, hψ⟩ := Ideal.mem_span_singleton'.mp hm
  have hc : PowerSeries.constantCoeff ψ = 0 := by
    have := congrArg PowerSeries.constantCoeff hψ
    rw [map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_right h0
  obtain ⟨ψ', rfl⟩ := PowerSeries.X_dvd_iff.mpr hc
  have hφ : φ = ψ' * g := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ_[p]))
    rw [← hψ]; ring
  rw [Ideal.Quotient.eq_zero_iff_mem, hφ]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)

/-- evaluation at 0 mod g(0), descended to Lambda/(g). -/
noncomputable def evalModQ (g : PowerSeries ℤ_[p]) :
    (PowerSeries ℤ_[p] ⧸ Ideal.span {g}) →+* ℤ_[p] ⧸ Ideal.span {PowerSeries.constantCoeff g} :=
  Ideal.Quotient.lift (Ideal.span {g}) (evalMod g) (fun a ha => by
    rw [← RingHom.mem_ker, ker_evalMod]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) ha)

theorem range_mulT_eq_ker (g : PowerSeries ℤ_[p]) :
    LinearMap.range (mulT g) = LinearMap.ker (evalModQ g).toAddMonoidHom.toIntLinearMap := by
  ext r
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  change _ ↔ evalMod g φ = 0
  rw [← RingHom.mem_ker, ker_evalMod, Ideal.mem_span_pair]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨ψ, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hm : PowerSeries.X * ψ - φ ∈ Ideal.span {g} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      change Ideal.Quotient.mk _ PowerSeries.X * Ideal.Quotient.mk _ ψ - _ = 0 at *
      exact sub_eq_zero.mpr hs
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
    exact ⟨-c, ψ, by rw [neg_mul, hc]; ring⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨Ideal.Quotient.mk _ b, ?_⟩
    change Ideal.Quotient.mk _ PowerSeries.X * Ideal.Quotient.mk _ b = Ideal.Quotient.mk _ (a * g + b * PowerSeries.X)
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨-a, by ring⟩

/-- **#coker(T on Lambda/(g)) = p^v_p(g(0))**. -/
theorem card_coker_mulT {g : PowerSeries ℤ_[p]} (h0 : PowerSeries.constantCoeff g ≠ 0) :
    Nat.card ((PowerSeries ℤ_[p] ⧸ Ideal.span {g}) ⧸ LinearMap.range (mulT g)) =
      p ^ (PowerSeries.constantCoeff g).valuation := by
  have hs : Function.Surjective (evalModQ g) := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ (PowerSeries.C a), by simp [evalModQ, evalMod]⟩
  rw [range_mulT_eq_ker, Nat.card_congr
    (LinearMap.quotKerEquivOfSurjective ((evalModQ g).toAddMonoidHom.toIntLinearMap) hs).toEquiv,
    card_quot_span h0]

/-- **Mazur's Euler-characteristic formula** for a module M embedded in Lambda/(g) with finite cokernel
(compatible with T): #coker T_M = #ker T_M * p^v_p(g(0)), i.e. #M_Gamma / #M^Gamma = p^v_p(g(0)). -/
theorem euler_formula {M : Type*} [AddCommGroup M] {g : PowerSeries ℤ_[p]}
    (h0 : PowerSeries.constantCoeff g ≠ 0) (i : M →ₗ[ℤ] (PowerSeries ℤ_[p] ⧸ Ideal.span {g}))
    (hi : Function.Injective i) (tM : M →ₗ[ℤ] M) (h₁ : i ∘ₗ tM = mulT g ∘ₗ i)
    [Finite ((PowerSeries ℤ_[p] ⧸ Ideal.span {g}) ⧸ LinearMap.range i)] [Finite (M ⧸ LinearMap.range tM)] :
    Nat.card (M ⧸ LinearMap.range tM) =
      Nat.card (LinearMap.ker tM) * p ^ (PowerSeries.constantCoeff g).valuation := by
  set R := PowerSeries ℤ_[p] ⧸ Ideal.span {g}
  let π := (LinearMap.range i).mkQ
  let tC := (LinearMap.range i).mapQ (LinearMap.range i) (mulT g) (by
    rintro _ ⟨m, rfl⟩; exact ⟨tM m, (LinearMap.congr_fun h₁ m)⟩)
  have hker : LinearMap.ker (mulT g) = ⊥ := LinearMap.ker_eq_bot.mpr (mulT_injective h0)
  haveI : Finite (LinearMap.ker (mulT g)) := by rw [hker]; infer_instance
  haveI : Finite (R ⧸ LinearMap.range (mulT g)) := by
    have := card_coker_mulT h0
    exact Nat.finite_of_card_ne_zero (by rw [this]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have key := euler_char_invariance i π (LinearMap.exact_map_mkQ_range i) hi
    (Submodule.mkQ_surjective _) tM (mulT g) tC h₁ (LinearMap.ext fun _ => rfl)
  rw [card_coker_mulT h0, hker] at key
  rw [key]
  simp


/-- T on the elementary module prod_i Lambda/(g_i). -/
noncomputable def mulTPi {ι : Type*} (g : ι → PowerSeries ℤ_[p]) :
    (∀ i, PowerSeries ℤ_[p] ⧸ Ideal.span {g i}) →ₗ[ℤ] (∀ i, PowerSeries ℤ_[p] ⧸ Ideal.span {g i}) :=
  LinearMap.pi fun i => mulT (g i) ∘ₗ LinearMap.proj i

theorem mulTPi_injective {ι : Type*} {g : ι → PowerSeries ℤ_[p]}
    (h0 : ∀ i, PowerSeries.constantCoeff (g i) ≠ 0) : Function.Injective (mulTPi g) := by
  intro x y hxy
  funext i
  exact mulT_injective (h0 i) (congrFun hxy i)

theorem range_mulTPi {ι : Type*} (g : ι → PowerSeries ℤ_[p]) :
    LinearMap.range (mulTPi g) = Submodule.pi Set.univ fun i => LinearMap.range (mulT (g i)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ i _
    exact ⟨y i, rfl⟩
  · intro hx
    choose y hy using fun i => hx i (Set.mem_univ i)
    exact ⟨y, funext fun i => hy i⟩

/-- **#coker(T on prod_i Lambda/(g_i)) = prod_i p^v_p(g_i(0))**. -/
theorem card_coker_mulTPi {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → PowerSeries ℤ_[p]}
    (h0 : ∀ i, PowerSeries.constantCoeff (g i) ≠ 0) :
    Nat.card ((∀ i, PowerSeries ℤ_[p] ⧸ Ideal.span {g i}) ⧸ LinearMap.range (mulTPi g)) =
      ∏ i, p ^ (PowerSeries.constantCoeff (g i)).valuation := by
  rw [range_mulTPi, Nat.card_congr (Submodule.quotientPi fun i => LinearMap.range (mulT (g i))).toEquiv,
    Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_coker_mulT (h0 i)

/-- **Mazur's Euler-characteristic formula for elementary modules**: if M embeds T-compatibly into
E = prod_i Lambda/(g_i) with finite cokernel, then #coker T_M = #ker T_M * prod_i p^v_p(g_i(0)), i.e.
#M_Gamma / #M^Gamma = p^v_p(char(0)) with char = prod_i g_i. -/
theorem euler_formula_elementary {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommGroup M]
    {g : ι → PowerSeries ℤ_[p]} (h0 : ∀ i, PowerSeries.constantCoeff (g i) ≠ 0)
    (i : M →ₗ[ℤ] (∀ j, PowerSeries ℤ_[p] ⧸ Ideal.span {g j})) (hi : Function.Injective i)
    (tM : M →ₗ[ℤ] M) (h₁ : i ∘ₗ tM = mulTPi g ∘ₗ i)
    [Finite ((∀ j, PowerSeries ℤ_[p] ⧸ Ideal.span {g j}) ⧸ LinearMap.range i)]
    [Finite (M ⧸ LinearMap.range tM)] :
    Nat.card (M ⧸ LinearMap.range tM) =
      Nat.card (LinearMap.ker tM) * ∏ j, p ^ (PowerSeries.constantCoeff (g j)).valuation := by
  set E := ∀ j, PowerSeries ℤ_[p] ⧸ Ideal.span {g j}
  let π := (LinearMap.range i).mkQ
  let tC := (LinearMap.range i).mapQ (LinearMap.range i) (mulTPi g) (by
    rintro _ ⟨m, rfl⟩; exact ⟨tM m, (LinearMap.congr_fun h₁ m)⟩)
  have hker : LinearMap.ker (mulTPi g) = ⊥ := LinearMap.ker_eq_bot.mpr (mulTPi_injective h0)
  haveI : Finite (LinearMap.ker (mulTPi g)) := by rw [hker]; infer_instance
  haveI : Finite (E ⧸ LinearMap.range (mulTPi g)) := by
    have := card_coker_mulTPi h0
    have hne : ∀ j ∈ (Finset.univ : Finset ι), p ^ (PowerSeries.constantCoeff (g j)).valuation ≠ 0 :=
      fun j _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    exact Nat.finite_of_card_ne_zero (by rw [this]; exact Finset.prod_ne_zero_iff.mpr hne)
  have key := euler_char_invariance i π (LinearMap.exact_map_mkQ_range i) hi
    (Submodule.mkQ_surjective _) tM (mulTPi g) tC h₁ (LinearMap.ext fun _ => rfl)
  rw [card_coker_mulTPi h0, hker] at key
  rw [key]
  simp

end EulerFormula

#print axioms card_coker_mulTPi
#print axioms euler_formula_elementary
