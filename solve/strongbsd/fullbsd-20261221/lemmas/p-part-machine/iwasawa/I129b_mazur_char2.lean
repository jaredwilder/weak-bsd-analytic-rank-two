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


/-- a free module of finite rank r over a finite ring S has order #S^r. -/
theorem card_free_eq_pow {S N : Type*} [CommRing S] [Nontrivial S] [AddCommGroup N] [Module S N]
    [Module.Free S N] [Module.Finite S N] :
    Nat.card N = Nat.card S ^ Module.finrank S N := by
  let b := Module.Free.chooseBasis S N
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Module.finrank_eq_card_chooseBasisIndex,
    Nat.card_eq_fintype_card (α := Module.Free.ChooseBasisIndex S N)]

/-- **the finite building blocks**: for a Weierstrass factorization g0 = f h, the reduction of
Lambda/(g0) mod p^a is a finite group of order p^(a * lambda), lambda = deg f. -/
theorem card_quot_pow_smul {g₀ : PowerSeries ℤ_[p]} {f : Polynomial ℤ_[p]} {h : PowerSeries ℤ_[p]}
    (H : g₀.IsWeierstrassFactorization f h) {a : ℕ} (ha : 0 < a) :
    Nat.card ((PowerSeries ℤ_[p] ⧸ Ideal.span {g₀}) ⧸
        (Ideal.span {(p : ℤ_[p]) ^ a} • (⊤ : Submodule ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {g₀})))) =
      p ^ (a * f.natDegree) := by
  obtain ⟨hfree, hrank⟩ := lambda_is_rank H
  haveI := hfree
  set N := PowerSeries ℤ_[p] ⧸ Ideal.span {g₀}
  set I := Ideal.span {(p : ℤ_[p]) ^ a}
  haveI : Module.Finite ℤ_[p] N := by
    let pb := AdjoinRoot.powerBasis' H.isDistinguishedAt.monic
    let e : AdjoinRoot f ≃ₗ[ℤ_[p]] N := H.algEquivQuotient.toLinearEquiv
    haveI : Module.Finite ℤ_[p] (AdjoinRoot f) := Module.Finite.of_basis pb.basis
    exact Module.Finite.equiv e
  haveI : Nontrivial (ℤ_[p] ⧸ I) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (isUnit_pow_iff ha.ne' |>.mp hu) residue_p_eq_zero
  rw [← Nat.card_congr (TensorProduct.quotTensorEquivQuotSMul N I).toEquiv, card_free_eq_pow (S := ℤ_[p] ⧸ I),
    Module.finrank_baseChange, hrank, card_quot_pow, ← pow_mul]


/-- **an injective endomorphism of a free Z_p-module of finite rank has finite cokernel**: its determinant
d is nonzero and d kills the cokernel (adjugate), and N/dN is finite. -/
theorem finite_coker_of_injective {N : Type*} [AddCommGroup N] [Module ℤ_[p] N] [Module.Free ℤ_[p] N]
    [Module.Finite ℤ_[p] N] (φ : N →ₗ[ℤ_[p]] N) (hφ : Function.Injective φ) :
    Finite (N ⧸ LinearMap.range φ) := by
  classical
  let b := Module.Free.chooseBasis ℤ_[p] N
  let A := LinearMap.toMatrix b b φ
  have hrepr : ∀ x, A.mulVec (b.equivFun x) = b.equivFun (φ x) := fun x => by
    simpa using LinearMap.toMatrix_mulVec_repr b b φ x
  have hd : A.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply hv0
    have hx : φ (b.equivFun.symm v) = 0 := by
      apply b.equivFun.injective
      rw [← hrepr, LinearEquiv.apply_symm_apply, hAv, map_zero]
    have h0 := hφ (hx.trans (map_zero φ).symm)
    exact b.equivFun.symm.injective (h0.trans (map_zero _).symm)
  have hmem : ∀ y : N, A.det • y ∈ LinearMap.range φ := by
    intro y
    refine ⟨b.equivFun.symm (A.adjugate.mulVec (b.equivFun y)), ?_⟩
    apply b.equivFun.injective
    rw [← hrepr, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]
  set I := Ideal.span {A.det}
  have hle : I • (⊤ : Submodule ℤ_[p] N) ≤ LinearMap.range φ := by
    rw [Submodule.smul_le]
    intro r hr n _
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    rw [mul_smul]
    exact Submodule.smul_mem _ _ (hmem n)
  haveI : Finite (ℤ_[p] ⧸ I) := by
    have := card_quot_span hd
    exact Nat.finite_of_card_ne_zero (by rw [this]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  haveI : Finite (TensorProduct ℤ_[p] (ℤ_[p] ⧸ I) N) := Module.finite_of_finite (ℤ_[p] ⧸ I)
  haveI : Finite (N ⧸ I • (⊤ : Submodule ℤ_[p] N)) :=
    Finite.of_equiv _ (TensorProduct.quotTensorEquivQuotSMul N I).toEquiv
  exact Finite.of_surjective _ (Submodule.factor_surjective hle)

/-- **Lambda/(g, h) is finite for g, h without common prime factor** (g with mu = 0, i.e. a Weierstrass
factorization g = f u): the pseudo-null quotients of the structure theorem are finite. -/
theorem lambda_quotient_pair_finite {g h u : PowerSeries ℤ_[p]} {f : Polynomial ℤ_[p]}
    (H : g.IsWeierstrassFactorization f u) (hrel : IsRelPrime g h) :
    Finite (PowerSeries ℤ_[p] ⧸ Ideal.span {g, h}) := by
  obtain ⟨hfree, _⟩ := lambda_is_rank H
  haveI := hfree
  set N := PowerSeries ℤ_[p] ⧸ Ideal.span {g}
  haveI : Module.Finite ℤ_[p] N := by
    let pb := AdjoinRoot.powerBasis' H.isDistinguishedAt.monic
    let e : AdjoinRoot f ≃ₗ[ℤ_[p]] N := H.algEquivQuotient.toLinearEquiv
    haveI : Module.Finite ℤ_[p] (AdjoinRoot f) := Module.Finite.of_basis pb.basis
    exact Module.Finite.equiv e
  let φ : N →ₗ[ℤ_[p]] N := LinearMap.mulLeft ℤ_[p] (Ideal.Quotient.mk (Ideal.span {g}) h)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hm : h * y ∈ Ideal.span {g} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hrel.dvd_of_dvd_mul_left (Ideal.mem_span_singleton.mp hm)
  haveI := finite_coker_of_injective φ hφ
  have hle : Ideal.span {g} ≤ Ideal.span {g, h} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  let ψ : N →ₗ[ℤ_[p]] PowerSeries ℤ_[p] ⧸ Ideal.span {g, h} :=
    (Ideal.Quotient.factorₐ ℤ_[p] hle).toLinearMap
  have hker : LinearMap.range φ ≤ LinearMap.ker ψ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk _ (h * y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  refine Finite.of_surjective ((LinearMap.range φ).liftQ ψ hker) ?_
  intro z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Submodule.Quotient.mk (Ideal.Quotient.mk _ w), rfl⟩


/-- **a f.g. Lambda-module killed by a relatively prime pair is finite** (one of them with mu = 0): it is
a quotient of (Lambda/(g, h))^n, finite by lambda_quotient_pair_finite. Such modules are the pseudo-null
modules of the structure theorem. -/
theorem finite_of_killed_by_pair {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] {g h u : PowerSeries ℤ_[p]} {f : Polynomial ℤ_[p]}
    (H : g.IsWeierstrassFactorization f u) (hrel : IsRelPrime g h)
    (hg : ∀ x : M, g • x = 0) (hh : ∀ x : M, h • x = 0) : Finite M := by
  classical
  haveI := lambda_quotient_pair_finite H hrel
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := PowerSeries ℤ_[p]) (M := M)
  set J := Ideal.span {g, h}
  have hJ : ∀ c ∈ J, ∀ x : M, c • x = 0 := by
    intro c hc x
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hc
    rw [add_smul, mul_smul, mul_smul, hg, hh, smul_zero, smul_zero, add_zero]
  let F : (s → PowerSeries ℤ_[p] ⧸ J) → M := fun v => ∑ a : s, (Quotient.out (v a)) • a.1
  refine Finite.of_surjective F ?_
  intro m
  have hm : m ∈ Submodule.span (PowerSeries ℤ_[p]) (s : Set M) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.mp hm
  refine ⟨fun a => Ideal.Quotient.mk J (c a), ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hmem : Quotient.out (Ideal.Quotient.mk J (c a)) - c a ∈ J :=
    Ideal.Quotient.eq.mp (QuotientAddGroup.out_eq' _)
  rw [← sub_eq_zero, ← sub_smul]
  exact hJ _ hmem _


theorem p_not_isUnit_lambda' : ¬ IsUnit ((p : ℕ) : PowerSeries ℤ_[p]) := by
  rw [isUnit_iff_constantCoeff, map_natCast]
  exact fun h => (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr h residue_p_eq_zero

/-- a nonzero element not divisible by p has mu = 0, hence a Weierstrass factorization. -/
theorem weierstrass_of_not_dvd_p {g : PowerSeries ℤ_[p]} (hg : g ≠ 0)
    (hp : ¬ ((p : ℕ) : PowerSeries ℤ_[p]) ∣ g) :
    ∃ f u, g.IsWeierstrassFactorization f u := by
  obtain ⟨μ, g₀, hs, hmap⟩ := exists_mu_split g hg
  rw [smul_eq_C_mul, map_pow, map_natCast] at hs
  rcases Nat.eq_zero_or_pos μ with h0 | hpos
  · subst h0
    rw [pow_zero, one_mul] at hs
    rw [hs]
    exact g₀.exists_isWeierstrassFactorization hmap
  · exfalso
    apply hp
    rw [hs]
    exact Dvd.dvd.mul_right (dvd_pow_self _ hpos.ne') _

/-- one nonzero element kills a f.g. torsion module (I79). -/
theorem exists_ne_zero_smul_eq_zero' {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (ht : Module.IsTorsion R M) :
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


/-- prime avoidance for one element: if for every pi in a finite set S of pairwise non-associated primes
some w pi with pi not dividing it kills x, then one element E, divisible by no pi in S, kills x. -/
theorem avoid_all {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    (S : Finset R) (hprime : ∀ π ∈ S, Prime π) (hpair : ∀ π ∈ S, ∀ π' ∈ S, Associated π π' → π = π')
    (x : M) (w : R → R) (hw : ∀ π ∈ S, ¬ π ∣ w π ∧ w π • x = 0) :
    ∃ E : R, (∀ π ∈ S, ¬ π ∣ E) ∧ E • x = 0 := by
  classical
  refine ⟨∑ π ∈ S, w π * ∏ π' ∈ S.erase π, π', ?_, ?_⟩
  · intro π hπ hd
    have hsplit := Finset.add_sum_erase S (fun q => w q * ∏ π' ∈ S.erase q, π') hπ
    have hothers : π ∣ ∑ q ∈ S.erase π, w q * ∏ π' ∈ S.erase q, π' := by
      apply Finset.dvd_sum
      intro q hq
      apply Dvd.dvd.mul_left
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hq).1 h.symm, hπ⟩)
    have hown : π ∣ w π * ∏ π' ∈ S.erase π, π' := by
      rw [← hsplit] at hd
      exact (dvd_add_left hothers).mp hd
    rcases (hprime π hπ).dvd_or_dvd hown with h1 | h2
    · exact (hw π hπ).1 h1
    · obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff (hprime π hπ) _).mp h2
      have hq' := Finset.mem_erase.mp hq
      exact hq'.1 (hpair π hπ q hq'.2 ((hprime π hπ).associated_of_dvd (hprime q hq'.2) hdq)).symm
  · rw [Finset.sum_smul]
    apply Finset.sum_eq_zero
    intro π hπ
    rw [mul_comm, mul_smul, (hw π hπ).2, smul_zero]

/-- **the kernel of the comparison map is finite**: for a f.g. torsion Lambda-module M there is a finite
set S of pairwise non-associated primes (representatives of the prime divisors of an annihilator) such
that every submodule N whose elements are, at each pi in S, killed by some s with pi not dividing s (by
I84: the elements dying in every M_(pi)) is finite. -/
theorem comparison_kernel_finite {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] (ht : Module.IsTorsion (PowerSeries ℤ_[p]) M) :
    ∃ S : Finset (PowerSeries ℤ_[p]), (∀ π ∈ S, Prime π) ∧
      ∀ N : Submodule (PowerSeries ℤ_[p]) M,
        (∀ m ∈ N, ∀ π ∈ S, ∃ s, ¬ π ∣ s ∧ s • m = 0) → Finite N := by
  classical
  obtain ⟨a, ha, hka⟩ := exists_ne_zero_smul_eq_zero' ht
  let A : Finset (Associates (PowerSeries ℤ_[p])) :=
    (UniqueFactorizationMonoid.factors a).toFinset.image Associates.mk
  let S : Finset (PowerSeries ℤ_[p]) := A.image Quot.out
  have hmemS : ∀ π ∈ S, ∃ q ∈ UniqueFactorizationMonoid.factors a, Associated π q := by
    intro π hπ
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hπ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨q, Multiset.mem_toFinset.mp hq, ?_⟩
    exact Associates.mk_eq_mk_iff_associated.mp (Quot.out_eq (Associates.mk q))
  have hprime : ∀ π ∈ S, Prime π := by
    intro π hπ
    obtain ⟨q, hq, hassoc⟩ := hmemS π hπ
    exact hassoc.symm.prime (UniqueFactorizationMonoid.prime_of_factor q hq)
  have hpair : ∀ π ∈ S, ∀ π' ∈ S, Associated π π' → π = π' := by
    intro π hπ π' hπ' hassoc
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hπ
    obtain ⟨B', -, rfl⟩ := Finset.mem_image.mp hπ'
    have : B = B' := by
      rw [← Quot.out_eq B, ← Quot.out_eq B']
      exact Associates.mk_eq_mk_iff_associated.mpr hassoc
    rw [this]
  have hcover : ∀ q : PowerSeries ℤ_[p], Irreducible q → q ∣ a → ∃ π ∈ S, Associated q π := by
    intro q hq hd
    obtain ⟨q₀, hq₀, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd ha hq hd
    refine ⟨Quot.out (Associates.mk q₀), Finset.mem_image.mpr ⟨Associates.mk q₀,
      Finset.mem_image.mpr ⟨q₀, Multiset.mem_toFinset.mpr hq₀, rfl⟩, rfl⟩, ?_⟩
    exact hassoc.trans (Associates.mk_eq_mk_iff_associated.mp (Quot.out_eq (Associates.mk q₀))).symm
  refine ⟨S, hprime, fun N hN => ?_⟩
  haveI : Module.Finite (PowerSeries ℤ_[p]) N := Module.IsNoetherian.finite _ _
  by_cases hSe : S = ∅
  · have hau : IsUnit a := by
      by_contra hu
      obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
      obtain ⟨π, hπ, _⟩ := hcover q hq hqd
      rw [hSe] at hπ
      exact Finset.notMem_empty _ hπ
    have h1 : ∀ z : M, z = 0 := fun z => by
      obtain ⟨b, hb⟩ := hau.exists_left_inv
      rw [← one_smul (PowerSeries ℤ_[p]) z, ← hb, mul_smul, hka, smul_zero]
    haveI : Subsingleton N := ⟨fun x y => Subtype.ext (by rw [h1 x.1, h1 y.1])⟩
    infer_instance
  obtain ⟨t, htop⟩ := Module.Finite.fg_top (R := PowerSeries ℤ_[p]) (M := N)
  have hE : ∀ x : N, ∃ E : PowerSeries ℤ_[p], (∀ π ∈ S, ¬ π ∣ E) ∧ E • x = 0 := by
    intro x
    choose w hw using fun π (hπ : π ∈ S) => hN x.1 x.2 π hπ
    obtain ⟨E, hE1, hE2⟩ := avoid_all S hprime hpair x.1 (fun π => if h : π ∈ S then w π h else 1)
      (fun π hπ => by simp only [dif_pos hπ]; exact hw π hπ)
    exact ⟨E, hE1, Subtype.ext (by simpa using hE2)⟩
  choose E hE1 hE2 using hE
  let s : PowerSeries ℤ_[p] := ∏ x ∈ t, E x
  have hsnot : ∀ π ∈ S, ¬ π ∣ s := by
    intro π hπ hd
    obtain ⟨x, _, hx⟩ := (Prime.dvd_finsetProd_iff (hprime π hπ) _).mp hd
    exact hE1 x π hπ hx
  have hsN : ∀ y : N, s • y = 0 := by
    intro y
    have hy : y ∈ Submodule.span (PowerSeries ℤ_[p]) (t : Set N) := by rw [htop]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      show (∏ y ∈ t, E y) • x = 0
      rw [← Finset.prod_erase_mul _ _ hx, mul_smul, hE2 x, smul_zero]
    | zero => exact smul_zero _
    | add x z _ _ hx hz => rw [smul_add, hx, hz, add_zero]
    | smul r x _ hx => rw [smul_comm, hx, smul_zero]
  have haN : ∀ y : N, a • y = 0 := fun y => Subtype.ext (by simpa using hka y.1)
  have hs0 : s ≠ 0 := by
    obtain ⟨π₀, hπ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
    intro h; exact hsnot π₀ hπ₀ (h ▸ dvd_zero _)
  have hrel : IsRelPrime a s := by
    intro d hda hds
    by_contra hu
    have hd0 : d ≠ 0 := fun h => ha (zero_dvd_iff.mp (h ▸ hda))
    obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
    obtain ⟨π, hπ, hassoc⟩ := hcover q hq (hqd.trans hda)
    exact hsnot π hπ (hassoc.symm.dvd.trans (hqd.trans hds))
  by_cases hpa : ((p : ℕ) : PowerSeries ℤ_[p]) ∣ a
  · have hps : ¬ ((p : ℕ) : PowerSeries ℤ_[p]) ∣ s := fun h => p_not_isUnit_lambda' (hrel hpa h)
    obtain ⟨f, u, H⟩ := weierstrass_of_not_dvd_p hs0 hps
    exact finite_of_killed_by_pair H hrel.symm hsN haN
  · obtain ⟨f, u, H⟩ := weierstrass_of_not_dvd_p ha hpa
    exact finite_of_killed_by_pair H hrel haN hsN


/-- **Lambda/(a, b) is finite for any relatively prime nonzero a, b**: p cannot divide both, so one of
them has mu = 0 and lambda_quotient_pair_finite applies. -/
theorem lambda_pair_finite {a b : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (hrel : IsRelPrime a b) :
    Finite (PowerSeries ℤ_[p] ⧸ Ideal.span {a, b}) := by
  by_cases hpa : ((p : ℕ) : PowerSeries ℤ_[p]) ∣ a
  · have hpb : ¬ ((p : ℕ) : PowerSeries ℤ_[p]) ∣ b := fun h => p_not_isUnit_lambda' (hrel hpa h)
    obtain ⟨f, u, H⟩ := weierstrass_of_not_dvd_p hb hpb
    have := lambda_quotient_pair_finite H hrel.symm
    rwa [Set.pair_comm] at this
  · obtain ⟨f, u, H⟩ := weierstrass_of_not_dvd_p ha hpa
    exact lambda_quotient_pair_finite H hrel

/-- **finite modules killed by a relatively prime pair, symmetric form**. -/
theorem finite_of_killed_by_rel_prime {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] {a b : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hrel : IsRelPrime a b) (hka : ∀ x : M, a • x = 0) (hkb : ∀ x : M, b • x = 0) : Finite M := by
  by_cases hpa : ((p : ℕ) : PowerSeries ℤ_[p]) ∣ a
  · have hpb : ¬ ((p : ℕ) : PowerSeries ℤ_[p]) ∣ b := fun h => p_not_isUnit_lambda' (hrel hpa h)
    obtain ⟨f, u, H⟩ := weierstrass_of_not_dvd_p hb hpb
    exact finite_of_killed_by_pair H hrel.symm hkb hka
  · obtain ⟨f, u, H⟩ := weierstrass_of_not_dvd_p ha hpa
    exact finite_of_killed_by_pair H hrel hka hkb


/-- **a pi-primary module dying at (pi) is finite**: if pi^n kills a f.g. Lambda-module Q and every
element of Q is killed by some s with pi not dividing s (i.e. Q_(pi) = 0, I84), then Q is finite. The
cokernel of the comparison map E -> N of the structure theorem is of this kind. -/
theorem finite_of_primary_local_zero {Q : Type*} [AddCommGroup Q] [Module (PowerSeries ℤ_[p]) Q]
    [Module.Finite (PowerSeries ℤ_[p]) Q] {π : PowerSeries ℤ_[p]} (hπ : Prime π) (n : ℕ)
    (hkill : ∀ x : Q, π ^ n • x = 0) (hloc : ∀ x : Q, ∃ s, ¬ π ∣ s ∧ s • x = 0) : Finite Q := by
  classical
  obtain ⟨t, htop⟩ := Module.Finite.fg_top (R := PowerSeries ℤ_[p]) (M := Q)
  choose w hw using hloc
  let s : PowerSeries ℤ_[p] := ∏ x ∈ t, w x
  have hns : ¬ π ∣ s := by
    intro hd
    obtain ⟨x, _, hx⟩ := (Prime.dvd_finsetProd_iff hπ _).mp hd
    exact (hw x).1 hx
  have hs0 : s ≠ 0 := fun h => hns (h ▸ dvd_zero π)
  have hks : ∀ y : Q, s • y = 0 := by
    intro y
    have hy : y ∈ Submodule.span (PowerSeries ℤ_[p]) (t : Set Q) := by rw [htop]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      show (∏ z ∈ t, w z) • x = 0
      rw [← Finset.prod_erase_mul _ _ hx, mul_smul, (hw x).2, smul_zero]
    | zero => exact smul_zero _
    | add x z _ _ hx hz => rw [smul_add, hx, hz, add_zero]
    | smul r x _ hx => rw [smul_comm, hx, smul_zero]
  have hrel : IsRelPrime (π ^ n) s := by
    intro d hdπ hds
    by_contra hu
    have hd0 : d ≠ 0 := fun h => hs0 (zero_dvd_iff.mp (h ▸ hds))
    obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
    have hqπ : q ∣ π := hq.prime.dvd_of_dvd_pow (hqd.trans hdπ)
    have hassoc : Associated q π := hq.prime.associated_of_dvd hπ hqπ
    exact hns (hassoc.symm.dvd.trans (hqd.trans hds))
  exact finite_of_killed_by_rel_prime (pow_ne_zero n hπ.ne_zero) hs0 hrel hkill hks


theorem mem_ker_localize_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime] (m : M) :
    LocalizedModule.mk m (1 : P.primeCompl) = 0 ↔ ∃ s : R, s ∉ P ∧ s • m = 0 := by
  rw [← LocalizedModule.zero_mk (1 : P.primeCompl), LocalizedModule.mk_eq]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, u.2, ?_⟩
    simpa [Submonoid.smul_def] using hu
  · rintro ⟨s, hs, hsm⟩
    exact ⟨⟨s, hs⟩, by simp [Submonoid.smul_def, hsm]⟩

/-- the same for the canonical linear map. -/
theorem mem_ker_mkLinearMap_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime] (m : M) :
    m ∈ LinearMap.ker (LocalizedModule.mkLinearMap P.primeCompl M) ↔ ∃ s : R, s ∉ P ∧ s • m = 0 := by
  rw [LinearMap.mem_ker, LocalizedModule.mkLinearMap_apply]
  exact mem_ker_localize_iff P m


/-- **the localization map of a pi-primary module has finite kernel**: if pi^n kills the f.g. Lambda-module
M then ker(M -> M_(pi)) is finite (I84 + I96). -/
theorem primary_localize_ker_finite {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] {π : PowerSeries ℤ_[p]} (hπ : Prime π) (n : ℕ)
    (hkill : ∀ x : M, π ^ n • x = 0) :
    haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    Finite (LinearMap.ker (LocalizedModule.mkLinearMap (Ideal.span {π}).primeCompl M)) := by
  haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  haveI : Module.Finite (PowerSeries ℤ_[p])
      (LinearMap.ker (LocalizedModule.mkLinearMap (Ideal.span {π}).primeCompl M)) :=
    Module.IsNoetherian.finite _ _
  refine finite_of_primary_local_zero hπ n (fun x => Subtype.ext ?_) (fun x => ?_)
  · rw [Submodule.coe_smul, Submodule.coe_zero]; exact hkill x.1
  · obtain ⟨s, hs, hsx⟩ := (mem_ker_mkLinearMap_iff _ x.1).mp x.2
    refine ⟨s, fun h => hs (Ideal.mem_span_singleton.mpr h), Subtype.ext ?_⟩
    rw [Submodule.coe_smul, Submodule.coe_zero]; exact hsx


/-- **every element of a localization is a denominator away from the image**: t * (m/t) = m/1. -/
theorem localized_generated {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) (y : LocalizedModule S M) :
    ∃ s ∈ S, s • y ∈ LinearMap.range (LocalizedModule.mkLinearMap S M) := by
  induction y using LocalizedModule.induction_on with
  | h m t =>
    refine ⟨t, t.2, m, ?_⟩
    rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def]⟩

/-- **alpha(M) is cofinite in any pi-primary f.g. submodule of M_(pi) containing it**: if S' contains the
image of M and is killed by pi^N, then S'/alpha(M) is finite (it dies at (pi); I96). -/
theorem quotient_alpha_finite {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    {π : PowerSeries ℤ_[p]} (hπ : Prime π) (N : ℕ) :
    haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    ∀ (S' : Submodule (PowerSeries ℤ_[p]) (LocalizedModule (Ideal.span {π}).primeCompl M)),
      Module.Finite (PowerSeries ℤ_[p]) S' → (∀ y ∈ S', π ^ N • y = 0) →
      LinearMap.range (LocalizedModule.mkLinearMap (Ideal.span {π}).primeCompl M) ≤ S' →
      Finite (S' ⧸ (LinearMap.range (LocalizedModule.mkLinearMap (Ideal.span {π}).primeCompl M)).comap
        S'.subtype) := by
  haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  intro S' hfin hkill _
  refine finite_of_primary_local_zero hπ N (fun x => ?_) (fun x => ?_)
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : π ^ N • y = 0 := Subtype.ext (by rw [Submodule.coe_smul, Submodule.coe_zero]; exact hkill y.1 y.2)
    rw [this]; exact Submodule.zero_mem _
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨s, hs, hsy⟩ := localized_generated _ y.1
    refine ⟨s, fun h => hs (Ideal.mem_span_singleton.mpr h), ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.coe_smul]
    exact hsy


theorem rel_prime_pow_X {π : PowerSeries ℤ_[p]} (hπ : Prime π) (hX : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π)
    (N : ℕ) : IsRelPrime (π ^ N) PowerSeries.X := by
  intro d hdπ hdX
  by_contra hu
  have hXp : Prime (PowerSeries.X : PowerSeries ℤ_[p]) := PowerSeries.X_prime
  have hd0 : d ≠ 0 := fun h => hXp.ne_zero (zero_dvd_iff.mp (h ▸ hdX))
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  have hqX : Associated q PowerSeries.X := hq.prime.associated_of_dvd hXp (hqd.trans hdX)
  have hqπ : q ∣ π := hq.prime.dvd_of_dvd_pow (hqd.trans hdπ)
  exact hX (hqX.symm.dvd.trans hqπ)

/-- **T has finite kernel and cokernel on a pi-primary module** (pi not associated to T): both are killed
by T and pi^N, a relatively prime pair, hence finite (I92). -/
theorem finite_ker_coker_X {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] {π : PowerSeries ℤ_[p]} (hπ : Prime π)
    (hX : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π) (N : ℕ) (hkill : ∀ x : M, π ^ N • x = 0) :
    Finite (LinearMap.ker (LinearMap.lsmul (PowerSeries ℤ_[p]) M PowerSeries.X)) ∧
      Finite (M ⧸ LinearMap.range (LinearMap.lsmul (PowerSeries ℤ_[p]) M PowerSeries.X)) := by
  have hrel := rel_prime_pow_X hπ hX N
  have hπ0 : π ^ N ≠ 0 := pow_ne_zero N hπ.ne_zero
  have hX0 : (PowerSeries.X : PowerSeries ℤ_[p]) ≠ 0 := PowerSeries.X_ne_zero
  constructor
  · haveI : Module.Finite (PowerSeries ℤ_[p])
        (LinearMap.ker (LinearMap.lsmul (PowerSeries ℤ_[p]) M PowerSeries.X)) :=
      Module.IsNoetherian.finite _ _
    refine finite_of_killed_by_rel_prime hπ0 hX0 hrel (fun x => Subtype.ext ?_) (fun x => Subtype.ext ?_)
    · rw [Submodule.coe_smul, Submodule.coe_zero]; exact hkill x.1
    · rw [Submodule.coe_smul, Submodule.coe_zero]
      exact LinearMap.mem_ker.mp x.2
  · refine finite_of_killed_by_rel_prime hπ0 hX0 hrel (fun x => ?_) (fun x => ?_)
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, hkill, map_zero]
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, rfl⟩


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


open Function LinearMap

section EulerSnake
variable {M N C : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup C]

theorem snake_six (i : M →ₗ[ℤ] N) (π : N →ₗ[ℤ] C) (hex : Exact i π) (hi : Injective i)
    (hπ : Surjective π) (tM : M →ₗ[ℤ] M) (tN : N →ₗ[ℤ] N) (tC : C →ₗ[ℤ] C)
    (h₁ : i ∘ₗ tM = tN ∘ₗ i) (h₂ : π ∘ₗ tN = tC ∘ₗ π)
    [Finite (ker tN)] [Finite (ker tC)] [Finite (M ⧸ range tM)] [Finite (N ⧸ range tN)] :
    Nat.card (ker tM) * Nat.card (ker tC) * Nat.card (N ⧸ range tN) =
      Nat.card (ker tN) * Nat.card (M ⧸ range tM) * Nat.card (C ⧸ range tC) := by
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
  exact six_term_card_lin k₁ k₂ δ q₁ q₂ ik₁ e₁₂ eδr eδl e₄₅ sq₂

end EulerSnake


section Euler2
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- **invariance under a surjection with finite kernel**: for 0 -> A -> M -> N -> 0 with A finite and
compatible T, #ker T_M * #coker T_N = #ker T_N * #coker T_M. -/
theorem euler_char_invariance_quot {A : Type*} [AddCommGroup A] (i : A →ₗ[ℤ] M) (π : M →ₗ[ℤ] N)
    (hex : Exact i π) (hi : Injective i) (hπ : Surjective π) (tA : A →ₗ[ℤ] A) (tM : M →ₗ[ℤ] M)
    (tN : N →ₗ[ℤ] N) (h₁ : i ∘ₗ tA = tM ∘ₗ i) (h₂ : π ∘ₗ tM = tN ∘ₗ π) [Finite A]
    [Finite (ker tM)] [Finite (ker tN)] [Finite (M ⧸ range tM)] [Finite (N ⧸ range tN)] :
    Nat.card (ker tM) * Nat.card (N ⧸ range tN) = Nat.card (ker tN) * Nat.card (M ⧸ range tM) := by
  haveI : Finite (A ⧸ range tA) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have key := snake_six i π hex hi hπ tA tM tN h₁ h₂
  rw [← coker_card_eq_ker_card' tA] at key
  have hpos : 0 < Nat.card (A ⧸ range tA) := Nat.card_pos
  have e : Nat.card (ker tM) * Nat.card (N ⧸ range tN) * Nat.card (A ⧸ range tA) =
      Nat.card (ker tN) * Nat.card (M ⧸ range tM) * Nat.card (A ⧸ range tA) := by
    linarith [key]
  exact Nat.eq_of_mul_eq_mul_right hpos e


/-- **invariance under an injection with finite cokernel** (from snake_six). -/
theorem euler_char_invariance_sub {C : Type*} [AddCommGroup C] (i : M →ₗ[ℤ] N) (π : N →ₗ[ℤ] C)
    (hex : Exact i π) (hi : Injective i) (hπ : Surjective π) (tM : M →ₗ[ℤ] M) (tN : N →ₗ[ℤ] N)
    (tC : C →ₗ[ℤ] C) (h₁ : i ∘ₗ tM = tN ∘ₗ i) (h₂ : π ∘ₗ tN = tC ∘ₗ π) [Finite C]
    [Finite (ker tN)] [Finite (M ⧸ range tM)] [Finite (N ⧸ range tN)] :
    Nat.card (ker tM) * Nat.card (N ⧸ range tN) = Nat.card (ker tN) * Nat.card (M ⧸ range tM) := by
  have key := snake_six i π hex hi hπ tM tN tC h₁ h₂
  rw [coker_card_eq_ker_card' tC] at key
  have hpos : 0 < Nat.card (ker tC) := Nat.card_pos
  have e : Nat.card (ker tM) * Nat.card (N ⧸ range tN) * Nat.card (ker tC) =
      Nat.card (ker tN) * Nat.card (M ⧸ range tM) * Nat.card (ker tC) := by linarith [key]
  exact Nat.eq_of_mul_eq_mul_right hpos e

end Euler2

section Chain
variable {M N S E : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup S] [AddCommGroup E]

/-- **the Euler chain**: M ->> N (finite kernel) >-> S <-< E (finite cokernels), T compatible, T injective
on E with #coker T_E = c: then #coker T_M = #ker T_M * c. -/
theorem euler_chain (tM : M →ₗ[ℤ] M) (tN : N →ₗ[ℤ] N) (tS : S →ₗ[ℤ] S) (tE : E →ₗ[ℤ] E)
    (f : M →ₗ[ℤ] N) (hf : Surjective f) (hfT : f ∘ₗ tM = tN ∘ₗ f) [Finite (ker f)]
    (g : N →ₗ[ℤ] S) (hg : Injective g) (hgT : g ∘ₗ tN = tS ∘ₗ g) [Finite (S ⧸ range g)]
    (h : E →ₗ[ℤ] S) (hh : Injective h) (hhT : h ∘ₗ tE = tS ∘ₗ h) [Finite (S ⧸ range h)]
    [Finite (ker tM)] [Finite (ker tN)] [Finite (ker tS)]
    [Finite (M ⧸ range tM)] [Finite (N ⧸ range tN)] [Finite (S ⧸ range tS)] [Finite (E ⧸ range tE)]
    (hE0 : ker tE = ⊥) (c : ℕ) (hEc : Nat.card (E ⧸ range tE) = c) :
    Nat.card (M ⧸ range tM) = Nat.card (ker tM) * c := by
  haveI : Finite (ker tE) := by rw [hE0]; infer_instance
  have hkE : Nat.card (ker tE) = 1 := by rw [hE0]; simp
  -- (3) E into S
  let tCE := (range h).mapQ (range h) tS (by rintro _ ⟨x, rfl⟩; exact ⟨tE x, LinearMap.congr_fun hhT x⟩)
  have e3 := euler_char_invariance_sub h (range h).mkQ (LinearMap.exact_map_mkQ_range h) hh
    (Submodule.mkQ_surjective _) tE tS tCE hhT (LinearMap.ext fun _ => rfl)
  rw [hkE, one_mul, hEc] at e3
  -- (2) N into S
  let tCN := (range g).mapQ (range g) tS (by rintro _ ⟨x, rfl⟩; exact ⟨tN x, LinearMap.congr_fun hgT x⟩)
  have e2 := euler_char_invariance_sub g (range g).mkQ (LinearMap.exact_map_mkQ_range g) hg
    (Submodule.mkQ_surjective _) tN tS tCN hgT (LinearMap.ext fun _ => rfl)
  have hkS : 0 < Nat.card (ker tS) := Nat.card_pos
  have hN : Nat.card (N ⧸ range tN) = Nat.card (ker tN) * c := by
    rw [e3] at e2
    have : Nat.card (N ⧸ range tN) * Nat.card (ker tS) = Nat.card (ker tN) * c * Nat.card (ker tS) := by
      linarith [e2]
    exact Nat.eq_of_mul_eq_mul_right hkS this
  -- (1) M onto N
  let tA : ker f →ₗ[ℤ] ker f := tM.restrict (fun x hx => by
    rw [mem_ker] at hx ⊢
    have := LinearMap.congr_fun hfT x
    simp only [LinearMap.comp_apply] at this
    rw [this, hx, map_zero])
  have e1 := euler_char_invariance_quot (ker f).subtype f (LinearMap.exact_subtype_ker_map f)
    (Submodule.injective_subtype _) hf tA tM tN (LinearMap.ext fun _ => rfl) hfT
  have hkN : 0 < Nat.card (ker tN) := Nat.card_pos
  rw [hN] at e1
  have : Nat.card (M ⧸ range tM) * Nat.card (ker tN) = Nat.card (ker tM) * c * Nat.card (ker tN) := by
    linarith [e1]
  exact Nat.eq_of_mul_eq_mul_right hkN this

end Chain


theorem dvd_of_algebraMap_mem_span {R L : Type*} [CommRing R] [IsDomain R] [CommRing L] [Algebra R L]
    {π : R} (hπ : Prime π) [(Ideal.span {π}).IsPrime]
    [IsLocalization.AtPrime L (Ideal.span {π})] (e : ℕ) (c : R)
    (hc : algebraMap R L c ∈ Ideal.span {algebraMap R L (π ^ e)}) : π ^ e ∣ c := by
  have hmap : Ideal.span {algebraMap R L (π ^ e)} = Ideal.map (algebraMap R L) (Ideal.span {π ^ e}) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmap, IsLocalization.mem_map_algebraMap_iff (Ideal.span {π}).primeCompl] at hc
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, h⟩ := hc
  simp only at h
  rw [← map_mul] at h
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists (Ideal.span {π}).primeCompl L).mp h
  have hdvd : π ^ e ∣ (u : R) * (c * s) := by
    rw [hu]; exact Dvd.dvd.mul_left (Ideal.mem_span_singleton.mp ha) _
  have hnu : ¬ π ∣ (u : R) := fun h => u.2 (Ideal.mem_span_singleton.mpr h)
  have hns : ¬ π ∣ s := fun h => hs (Ideal.mem_span_singleton.mpr h)
  have h1 := hπ.pow_dvd_of_dvd_mul_left e hnu hdvd
  exact hπ.pow_dvd_of_dvd_mul_right e hns h1


section Psi
variable {R L V : Type*} [CommRing R] [IsDomain R] [CommRing L] [Algebra R L]
  {π : R} [(Ideal.span {π}).IsPrime] [IsLocalization.AtPrime L (Ideal.span {π})]
  [AddCommGroup V] [Module L V] [Module R V] [IsScalarTower R L V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)
  (φ : V ≃ₗ[L] (∀ i, L ⧸ Ideal.span {algebraMap R L (π ^ e i)}))

/-- the generator w_i = phi^-1 (unit vector i). -/
noncomputable def psiGen (i : ι) : V := φ.symm (Pi.single i 1)

theorem phi_smul_R (r : R) (v : V) : φ (r • v) = r • φ v := by
  rw [← algebraMap_smul L r v, map_smul, algebraMap_smul]

theorem psiGen_killed (i : ι) : (π ^ e i) • psiGen e φ i = 0 := by
  apply φ.injective
  rw [phi_smul_R, psiGen, LinearEquiv.apply_symm_apply, map_zero]
  ext j
  by_cases hij : j = i
  · subst hij
    rw [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, ← algebraMap_smul L, Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hij, smul_zero, Pi.zero_apply]

/-- the i-th component R/(pi^e_i) -> V, c |-> c w_i. -/
noncomputable def psiComp (i : ι) : (R ⧸ Ideal.span {π ^ e i}) →ₗ[R] V :=
  (Ideal.span {π ^ e i}).liftQ (LinearMap.toSpanSingleton R V (psiGen e φ i)) (by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_smul, psiGen_killed, smul_zero])

theorem psiComp_mk (i : ι) (c : R) : psiComp e φ i (Ideal.Quotient.mk _ c) = c • psiGen e φ i := rfl

/-- the comparison map Psi : prod_i R/(pi^e_i) -> V, c |-> sum_i c_i w_i. -/
noncomputable def psiMap : (∀ i, R ⧸ Ideal.span {π ^ e i}) →ₗ[R] V :=
  ∑ i, psiComp e φ i ∘ₗ LinearMap.proj i

theorem psiMap_mk (c : ∀ i, R) :
    psiMap e φ (fun i => Ideal.Quotient.mk _ (c i)) = ∑ i, c i • psiGen e φ i := by
  rw [psiMap, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => psiComp_mk e φ i (c i)

theorem phi_smul_gen_apply (i j : ι) (c : R) :
    φ (c • psiGen e φ i) j = if i = j then Ideal.Quotient.mk _ (algebraMap R L c) else 0 := by
  rw [phi_smul_R, psiGen, LinearEquiv.apply_symm_apply, Pi.smul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, if_pos rfl, ← algebraMap_smul L, Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq]
  · rw [Pi.single_eq_of_ne (Ne.symm hij), smul_zero, if_neg hij]

theorem phi_psiMap_apply (c : ∀ i, R) (j : ι) :
    φ (psiMap e φ (fun i => Ideal.Quotient.mk _ (c i))) j =
      Ideal.Quotient.mk _ (algebraMap R L (c j)) := by
  rw [psiMap_mk, map_sum, Finset.sum_apply, Finset.sum_congr rfl (fun i _ => phi_smul_gen_apply e φ i j (c i)),
    Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

/-- **Psi is injective**. -/
theorem psiMap_injective (hπ : Prime π) : Function.Injective (psiMap e φ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  choose c hc using fun i => Ideal.Quotient.mk_surjective (x i)
  have hx' : x = fun i => Ideal.Quotient.mk _ (c i) := funext fun i => (hc i).symm
  rw [hx'] at hx ⊢
  funext j
  have h := congrFun (congrArg φ hx) j
  rw [phi_psiMap_apply, map_zero, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at h
  rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_of_algebraMap_mem_span hπ (e j) (c j) h

/-- **Psi(E) generates V up to (pi)-units**: every y has t outside (pi) with t y in the range of Psi. -/
theorem psiMap_generates (y : V) :
    ∃ t : R, t ∉ Ideal.span {π} ∧ t • y ∈ LinearMap.range (psiMap e φ) := by
  classical
  choose ℓ hℓ using fun j => Ideal.Quotient.mk_surjective (φ y j)
  choose x hs using fun j => IsLocalization.mk'_surjective (S := L) (Ideal.span {π}).primeCompl (ℓ j)
  let a : ι → R := fun j => (x j).1
  let s : ι → (Ideal.span {π}).primeCompl := fun j => (x j).2
  have hs' : ∀ j, IsLocalization.mk' L (a j) (s j) = ℓ j := fun j => hs j
  let t : R := ∏ j, (s j : R)
  have ht : t ∈ (Ideal.span {π}).primeCompl := Submonoid.prod_mem _ fun j _ => (s j).2
  refine ⟨t, ht, fun i => Ideal.Quotient.mk _ (a i * ∏ k ∈ Finset.univ.erase i, (s k : R)), ?_⟩
  apply φ.injective
  funext j
  rw [phi_psiMap_apply, phi_smul_R, Pi.smul_apply, ← hℓ j, ← algebraMap_smul L, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul]
  congr 1
  have ht' : t = (s j : R) * ∏ k ∈ Finset.univ.erase j, (s k : R) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  rw [map_mul, ← hs' j, ht', map_mul]
  calc _ = algebraMap R L (∏ k ∈ Finset.univ.erase j, (s k : R)) *
        (IsLocalization.mk' L (a j) (s j) * algebraMap R L (s j : R)) := by
          rw [IsLocalization.mk'_spec]; ring
    _ = _ := by ring

end Psi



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


/-- **pi is a uniformizer of Lambda_(pi)**, and every irreducible q of Lambda_(pi) is associated to it;
so every cyclic summand Lambda_(pi)/(q^e) of the local decomposition (I82) is Lambda_(pi)/(pi^e). -/
theorem localization_uniformizer {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (π : R) (hπ : π ≠ 0) [(Ideal.span {π}).IsPrime] :
    haveI := localization_principal_prime_dvr π hπ
    Irreducible (algebraMap R (Localization.AtPrime (Ideal.span {π})) π) ∧
      ∀ q : Localization.AtPrime (Ideal.span {π}), Irreducible q →
        Associated q (algebraMap R (Localization.AtPrime (Ideal.span {π})) π) := by
  haveI := localization_principal_prime_dvr π hπ
  set P := Ideal.span {π}
  have hle := P.primeCompl_le_nonZeroDivisors
  haveI : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_localization hle
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime P) =
      Ideal.span {algebraMap R (Localization.AtPrime P) π} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have hirr : Irreducible (algebraMap R (Localization.AtPrime P) π) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax
  exact ⟨hirr, fun q hq => IsDiscreteValuationRing.associated_of_irreducible _ hq hirr⟩

/-- consequently L/(q^e) and L/(pi^e) are the same quotient. -/
theorem span_pow_eq_of_associated {L : Type*} [CommRing L] [IsDomain L] {q π : L} (h : Associated q π) (e : ℕ) :
    Ideal.span {q ^ e} = Ideal.span {π ^ e} :=
  Ideal.span_singleton_eq_span_singleton.mpr (h.pow_pow)



/-- **primary splitting up to finite error**: if b * c kills a f.g. Lambda-module M with b, c nonzero and
relatively prime, then M[b] and M[c] meet in a finite module and together span M up to a finite
quotient - M is pseudo-isomorphic to M[b] x M[c]. -/
theorem primary_split_finite {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] {b c : PowerSeries ℤ_[p]} (hb : b ≠ 0) (hc : c ≠ 0)
    (hrel : IsRelPrime b c) (hk : ∀ x : M, (b * c) • x = 0) :
    Finite ↥(Submodule.torsionBy (PowerSeries ℤ_[p]) M b ⊓ Submodule.torsionBy (PowerSeries ℤ_[p]) M c) ∧
      Finite (M ⧸ (Submodule.torsionBy (PowerSeries ℤ_[p]) M b ⊔
        Submodule.torsionBy (PowerSeries ℤ_[p]) M c)) := by
  constructor
  · haveI : Module.Finite (PowerSeries ℤ_[p])
        ↥(Submodule.torsionBy (PowerSeries ℤ_[p]) M b ⊓ Submodule.torsionBy (PowerSeries ℤ_[p]) M c) :=
      Module.IsNoetherian.finite _ _
    refine finite_of_killed_by_rel_prime hb hc hrel (fun x => ?_) (fun x => ?_)
    · apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_zero]
      exact (Submodule.mem_torsionBy_iff _ _).mp (Submodule.mem_inf.mp x.2).1
    · apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_zero]
      exact (Submodule.mem_torsionBy_iff _ _).mp (Submodule.mem_inf.mp x.2).2
  · refine finite_of_killed_by_rel_prime hb hc hrel (fun x => ?_) (fun x => ?_)
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      apply Submodule.mem_sup_right
      rw [Submodule.mem_torsionBy_iff, ← mul_smul, mul_comm]
      exact hk y
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      apply Submodule.mem_sup_left
      rw [Submodule.mem_torsionBy_iff, ← mul_smul]
      exact hk y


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




/-- **one decomposition, exponents and length together**: over a DVR R with uniformizer w, a f.g. torsion
module N is isomorphic to prod_i R/(w^e_i), and its length is sum_i e_i. -/
theorem dvr_decomp_pi {R N : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (ht : Module.IsTorsion R N) {w : R}
    (hw : Irreducible w) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      Nonempty (N ≃ₗ[R] ∀ i, R ⧸ Ideal.span {w ^ e i}) ∧
        Module.length R N = ((∑ i, e i : ℕ) : ℕ∞) := by
  classical
  obtain ⟨ι, hι, q, hq, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion ht
  have hspan : ∀ i, Submodule.span R {q i ^ e i} = Ideal.span {w ^ e i} := fun i =>
    Ideal.span_singleton_eq_span_singleton.mpr
      ((IsDiscreteValuationRing.associated_of_irreducible R (hq i) hw).pow_pow)
  let ψ : N ≃ₗ[R] ∀ i, R ⧸ Ideal.span {w ^ e i} :=
    (φ.trans (DirectSum.linearEquivFunOnFintype R ι _)).trans
      (LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _ (hspan i))
  refine ⟨ι, hι, e, ⟨ψ⟩, ?_⟩
  rw [ψ.length_eq, Module.length_pi_of_fintype]
  push_cast
  exact Finset.sum_congr rfl fun i _ => dvr_length_quot_pow hw (e i)


/-- generic: an R-linear equivalence of S^-1 R-modules preserves S^-1 R-length. -/
theorem length_eq_of_R_equiv {R L V W : Type*} [CommRing R] (S : Submonoid R) [CommRing L] [Algebra R L]
    [IsLocalization S L] [AddCommGroup V] [Module R V] [Module L V] [IsScalarTower R L V]
    [AddCommGroup W] [Module R W] [Module L W] [IsScalarTower R L W] (f : V ≃ₗ[R] W) :
    Module.length L V = Module.length L W :=
  (f.extendScalarsOfIsLocalization S L).length_eq

/-- the localized inclusion of N into M is bijective when some c in S maps M into N. -/
theorem localized_inclusion_bijective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) (N : Submodule R M) (c : R) (hc : c ∈ S) (hcN : ∀ x : M, c • x ∈ N) :
    Function.Bijective (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S N)
      (LocalizedModule.mkLinearMap S M) N.subtype) := by
  refine ⟨IsLocalizedModule.map_injective S _ _ _ (Submodule.injective_subtype N), ?_⟩
  intro y
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S (LocalizedModule.mkLinearMap S M) y
  refine ⟨IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S N) ⟨c • m, hcN m⟩ (⟨c, hc⟩ * s), ?_⟩
  rw [IsLocalizedModule.map_mk']
  exact IsLocalizedModule.mk'_cancel_left (LocalizedModule.mkLinearMap S M) m ⟨c, hc⟩ s

/-- **the localizations of N and M have the same length** over any localization L of R at S. -/
theorem length_localized_submodule {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) [CommRing L] [Algebra R L] [IsLocalization S L]
    [Module L (LocalizedModule S M)] [IsScalarTower R L (LocalizedModule S M)]
    (N : Submodule R M) [Module L (LocalizedModule S N)] [IsScalarTower R L (LocalizedModule S N)]
    (c : R) (hc : c ∈ S) (hcN : ∀ x : M, c • x ∈ N) :
    Module.length L (LocalizedModule S N) = Module.length L (LocalizedModule S M) :=
  length_eq_of_R_equiv S (LinearEquiv.ofBijective _ (localized_inclusion_bijective S N c hc hcN))

/-- concretely at a prime (Localization.AtPrime): ord_pi(M[b]) = ord_pi(M) when b c kills M, c not in P. -/
theorem length_torsionBy_localized {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime] {b c : R} (hc : c ∉ P) (hk : ∀ x : M, (b * c) • x = 0) :
    Module.length (Localization.AtPrime P)
        (LocalizedModule P.primeCompl (Submodule.torsionBy R M b)) =
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
  length_localized_submodule P.primeCompl (Submodule.torsionBy R M b) c hc (fun x => by
    rw [Submodule.mem_torsionBy_iff, ← mul_smul]; exact hk x)


/-- **ord vanishes off the support**: if y kills M and y is outside the prime P (so it is a unit at P), then
M_P = 0 and its length over R_P is 0. -/
theorem length_localized_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime] {y : R} (hy : y ∉ P) (hk : ∀ x : M, y • x = 0) :
    Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl M) = 0 := by
  haveI : Subsingleton (LocalizedModule P.primeCompl M) := ⟨fun u v => by
    have h0 : ∀ w : LocalizedModule P.primeCompl M, w = 0 := fun w => by
      induction w using LocalizedModule.induction_on with
      | h m s =>
        rw [← LocalizedModule.zero_mk (1 : P.primeCompl), LocalizedModule.mk_eq]
        exact ⟨⟨y, hy⟩, by simp [Submonoid.smul_def, hk, smul_comm y]⟩
    rw [h0 u, h0 v]⟩
  exact Module.length_eq_zero

/-- the same, phrased by divisibility for a prime element pi. -/
theorem ord_eq_zero_of_not_dvd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {π : R} [(Ideal.span {π}).IsPrime] {y : R} (hy : ¬ π ∣ y) (hk : ∀ x : M, y • x = 0) :
    Module.length (Localization.AtPrime (Ideal.span {π}))
      (LocalizedModule (Ideal.span {π}).primeCompl M) = 0 :=
  length_localized_eq_zero _ (fun h => hy (Ideal.mem_span_singleton.mp h)) hk


section PrimaryEuler
variable {p : ℕ} [Fact p.Prime]

/-- multiplication by T on a Lambda-module, as a Z-linear map. -/
noncomputable def tZ (Y : Type*) [AddCommGroup Y] [Module (PowerSeries ℤ_[p]) Y] : Y →ₗ[ℤ] Y :=
  (LinearMap.lsmul (PowerSeries ℤ_[p]) Y PowerSeries.X).restrictScalars ℤ

theorem finZ_ker {Y Z : Type*} [AddCommGroup Y] [Module (PowerSeries ℤ_[p]) Y] [AddCommGroup Z]
    [Module (PowerSeries ℤ_[p]) Z] (F : Y →ₗ[PowerSeries ℤ_[p]] Z) [hF : Finite (LinearMap.ker F)] :
    Finite (LinearMap.ker (F.restrictScalars ℤ)) :=
  Finite.of_injective (fun x : LinearMap.ker (F.restrictScalars ℤ) =>
      (⟨x.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩ : LinearMap.ker F))
    (fun a b h => Subtype.ext (congrArg Subtype.val h))

theorem finZ_coker {Y Z : Type*} [AddCommGroup Y] [Module (PowerSeries ℤ_[p]) Y] [AddCommGroup Z]
    [Module (PowerSeries ℤ_[p]) Z] (F : Y →ₗ[PowerSeries ℤ_[p]] Z) [hF : Finite (Z ⧸ LinearMap.range F)] :
    Finite (Z ⧸ LinearMap.range (F.restrictScalars ℤ)) := by
  rw [LinearMap.range_restrictScalars]
  exact Finite.of_equiv _ (Submodule.Quotient.restrictScalarsEquiv ℤ (LinearMap.range F)).toEquiv.symm

theorem tZ_comm {Y Z : Type*} [AddCommGroup Y] [Module (PowerSeries ℤ_[p]) Y] [AddCommGroup Z]
    [Module (PowerSeries ℤ_[p]) Z] (F : Y →ₗ[PowerSeries ℤ_[p]] Z) :
    F.restrictScalars ℤ ∘ₗ tZ (p := p) Y = tZ (p := p) Z ∘ₗ F.restrictScalars ℤ :=
  LinearMap.ext fun x => F.map_smul PowerSeries.X x

theorem tZ_eq_lsmul (Y : Type*) [AddCommGroup Y] [Module (PowerSeries ℤ_[p]) Y] :
    tZ (p := p) Y = (LinearMap.lsmul (PowerSeries ℤ_[p]) Y PowerSeries.X).restrictScalars ℤ := rfl

/-- finiteness of ker/coker of T (Z-linear) on a pi-primary module. -/
theorem finite_tZ {Y : Type*} [AddCommGroup Y] [Module (PowerSeries ℤ_[p]) Y]
    [Module.Finite (PowerSeries ℤ_[p]) Y] {π : PowerSeries ℤ_[p]} (hπ : Prime π)
    (hX : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π) (N : ℕ) (hkill : ∀ x : Y, π ^ N • x = 0) :
    Finite (LinearMap.ker (tZ (p := p) Y)) ∧ Finite (Y ⧸ LinearMap.range (tZ (p := p) Y)) := by
  obtain ⟨h1, h2⟩ := finite_ker_coker_X hπ hX N hkill
  exact ⟨finZ_ker _, finZ_coker _⟩


/-- **Mazur's Euler-characteristic formula for a pi-primary module**: for a f.g. Lambda-module M killed by
pi^n (pi prime, not associated to T) there are exponents e_i with
#coker(T on M) = #ker(T on M) * prod_i p^v_p((pi^e_i)(0)). -/
theorem primary_euler {M : Type} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] {π : PowerSeries ℤ_[p]} (hπ : Prime π)
    (hX : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π) (n : ℕ) (hkill : ∀ x : M, π ^ n • x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) =
        Nat.card (LinearMap.ker (tZ (p := p) M)) *
          ∏ i, p ^ (PowerSeries.constantCoeff (π ^ e i)).valuation := by
  classical
  haveI hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  haveI : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {π})) :=
    localization_principal_prime_dvr π hπ.ne_zero
  have hle := (Ideal.span {π}).primeCompl_le_nonZeroDivisors
  haveI : IsDomain (Localization.AtPrime (Ideal.span {π})) := IsLocalization.isDomain_localization hle
  haveI : Module.Finite (Localization.AtPrime (Ideal.span {π}))
      (LocalizedModule (Ideal.span {π}).primeCompl M) :=
    Module.Finite.of_isLocalizedModule (S := (Ideal.span {π}).primeCompl)
      (Rₚ := Localization.AtPrime (Ideal.span {π}))
      (f := LocalizedModule.mkLinearMap (Ideal.span {π}).primeCompl M)
  have hinj : Function.Injective (algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime (Ideal.span {π}))) :=
    IsLocalization.injective _ hle
  have ha' : algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime (Ideal.span {π})) (π ^ n) ∈
      nonZeroDivisors (Localization.AtPrime (Ideal.span {π})) :=
    mem_nonZeroDivisors_of_ne_zero (fun h => (pow_ne_zero n hπ.ne_zero) (hinj (h.trans (map_zero _).symm)))
  have htL : Module.IsTorsion (Localization.AtPrime (Ideal.span {π}))
      (LocalizedModule (Ideal.span {π}).primeCompl M) := by
    intro y
    refine ⟨⟨_, ha'⟩, ?_⟩
    induction y using LocalizedModule.induction_on with
    | h m s =>
      change algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime (Ideal.span {π})) (π ^ n) •
        LocalizedModule.mk m s = 0
      rw [algebraMap_smul, LocalizedModule.smul'_mk, hkill, LocalizedModule.zero_mk]
  obtain ⟨ι, hι, q, hq, e, ⟨φ0⟩⟩ := Module.equiv_directSum_of_isTorsion htL
  obtain ⟨_, hassoc⟩ := localization_uniformizer π hπ.ne_zero
  have hspan : ∀ i, Submodule.span (Localization.AtPrime (Ideal.span {π})) {q i ^ e i} =
      Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime (Ideal.span {π})) (π ^ e i)} := by
    intro i
    rw [map_pow]
    exact span_pow_eq_of_associated (hassoc (q i) (hq i)) (e i)
  let φ := (φ0.trans (DirectSum.linearEquivFunOnFintype (Localization.AtPrime (Ideal.span {π})) ι _)).trans
    (LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _ (hspan i))
  refine ⟨ι, hι, e, ?_⟩
  let α := LocalizedModule.mkLinearMap (Ideal.span {π}).primeCompl M
  let Ψ := psiMap (R := PowerSeries ℤ_[p]) (L := Localization.AtPrime (Ideal.span {π})) (π := π) e φ
  let S := LinearMap.range α ⊔ LinearMap.range Ψ
  have hkillE : ∀ c : (∀ i, PowerSeries ℤ_[p] ⧸ Ideal.span {π ^ e i}), π ^ (∑ i, e i) • c = 0 := by
    intro c
    funext i
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (c i)
    rw [Pi.smul_apply, ← hy, Pi.zero_apply, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_right (pow_dvd_pow π (Finset.single_le_sum (fun j _ => Nat.zero_le (e j))
      (Finset.mem_univ i))) y
  have hkillS : ∀ y ∈ S, π ^ (n + ∑ i, e i) • y = 0 := by
    intro y hy
    obtain ⟨a, ⟨m, rfl⟩, b, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    have h1 : π ^ (n + ∑ i, e i) • α m = 0 := by
      rw [← map_smul, pow_add, mul_comm, mul_smul, hkill, smul_zero, map_zero]
    have h2 : π ^ (n + ∑ i, e i) • Ψ c = 0 := by
      rw [← map_smul, pow_add, mul_smul, hkillE, smul_zero, map_zero]
    rw [smul_add, h1, h2, add_zero]
  have hfa : (LinearMap.range α).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map α
  have hfΨ : (LinearMap.range Ψ).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map Ψ
  haveI hSfin : Module.Finite (PowerSeries ℤ_[p]) S := Module.Finite.iff_fg.mpr (hfa.sup hfΨ)
  haveI : Module.Finite (PowerSeries ℤ_[p]) (LinearMap.range α) := Module.Finite.iff_fg.mpr hfa
  -- leg f : M ->> alpha(M)
  let f := α.rangeRestrict
  have hf : Function.Surjective f := LinearMap.surjective_rangeRestrict α
  haveI : Finite (LinearMap.ker f) := by
    rw [LinearMap.ker_rangeRestrict]; exact primary_localize_ker_finite hπ n hkill
  -- leg g : alpha(M) >-> S
  let g := Submodule.inclusion (le_sup_left : LinearMap.range α ≤ S)
  have hg : Function.Injective g := Submodule.inclusion_injective _
  haveI : Finite (S ⧸ LinearMap.range g) := by
    rw [Submodule.range_inclusion]
    exact quotient_alpha_finite hπ (n + ∑ i, e i) S hSfin hkillS le_sup_left
  -- leg h : E >-> S
  have hΨ : Function.Injective Ψ := psiMap_injective e φ hπ
  let h := Ψ.codRestrict S (fun c => Submodule.mem_sup_right (LinearMap.mem_range_self Ψ c))
  have hh : Function.Injective h := fun a b hab => hΨ (congrArg Subtype.val hab)
  haveI : Finite (S ⧸ LinearMap.range h) := by
    refine finite_of_primary_local_zero hπ (n + ∑ i, e i) (fun x => ?_) (fun x => ?_)
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul]
      have : π ^ (n + ∑ i, e i) • y = 0 := Subtype.ext (by
        rw [Submodule.coe_smul, Submodule.coe_zero]; exact hkillS y.1 y.2)
      rw [this, map_zero]
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨t, ht, ⟨c, hc⟩⟩ := psiMap_generates e φ y.1
      refine ⟨t, fun hd => ht (Ideal.mem_span_singleton.mpr hd), ?_⟩
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨c, Subtype.ext hc⟩
  -- T on E
  have h0 : ∀ i, PowerSeries.constantCoeff (π ^ e i) ≠ 0 := fun i => by
    rw [map_pow]; exact pow_ne_zero _ (fun hz => hX (PowerSeries.X_dvd_iff.mpr hz))
  have hE0 : LinearMap.ker (mulTPi fun i => π ^ e i) = ⊥ := LinearMap.ker_eq_bot.mpr (mulTPi_injective h0)
  have hEc := card_coker_mulTPi h0
  haveI : Finite ((∀ i, PowerSeries ℤ_[p] ⧸ Ideal.span {π ^ e i}) ⧸
      LinearMap.range (mulTPi fun i => π ^ e i)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hEc]; exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hhT : (h.restrictScalars ℤ) ∘ₗ (mulTPi fun i => π ^ e i) = tZ (p := p) S ∘ₗ (h.restrictScalars ℤ) := by
    refine LinearMap.ext fun c => ?_
    have hc : (mulTPi fun i => π ^ e i) c = (PowerSeries.X : PowerSeries ℤ_[p]) • c := by
      funext i
      change Ideal.Quotient.mk _ (PowerSeries.X : PowerSeries ℤ_[p]) * c i =
        (PowerSeries.X : PowerSeries ℤ_[p]) • c i
      generalize c i = z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_mul, ← Ideal.Quotient.mk_eq_mk, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
        smul_eq_mul]
    change h ((mulTPi fun i => π ^ e i) c) = (PowerSeries.X : PowerSeries ℤ_[p]) • h c
    rw [hc, map_smul]
  -- finiteness of T on M, alpha(M), S
  obtain ⟨kM, cM⟩ := finite_tZ (Y := M) hπ hX n hkill
  obtain ⟨kN, cN⟩ := finite_tZ (Y := LinearMap.range α) hπ hX n (fun x => Subtype.ext (by
    obtain ⟨m, hm⟩ := x.2
    rw [Submodule.coe_smul, Submodule.coe_zero, ← hm, ← map_smul, hkill, map_zero]))
  obtain ⟨kS, cS⟩ := finite_tZ (Y := S) hπ hX (n + ∑ i, e i) (fun x => Subtype.ext (by
    rw [Submodule.coe_smul, Submodule.coe_zero]; exact hkillS x.1 x.2))
  haveI := finZ_ker f
  haveI := finZ_coker g
  haveI := finZ_coker h
  exact euler_chain (tZ (p := p) M) (tZ (p := p) (LinearMap.range α)) (tZ (p := p) S)
    (mulTPi fun i => π ^ e i) (f.restrictScalars ℤ) hf (tZ_comm f) (g.restrictScalars ℤ) hg (tZ_comm g)
    (h.restrictScalars ℤ) hh hhT hE0 _ hEc


theorem rel_prime_X_of_not_dvd {a : PowerSeries ℤ_[p]} (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a) :
    IsRelPrime a PowerSeries.X := by
  intro d hda hdX
  by_contra hu
  have hXp : Prime (PowerSeries.X : PowerSeries ℤ_[p]) := PowerSeries.X_prime
  have hd0 : d ≠ 0 := fun h => hXp.ne_zero (zero_dvd_iff.mp (h ▸ hdX))
  obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  have hqX : Associated q PowerSeries.X := hq.prime.associated_of_dvd hXp (hqd.trans hdX)
  exact hXa (hqX.symm.dvd.trans (hqd.trans hda))

/-- **T has finite Z-kernel and Z-cokernel on any f.g. module killed by some a with T not dividing a.** -/
theorem finite_tZ_of_kill {Y : Type*} [AddCommGroup Y] [Module (PowerSeries ℤ_[p]) Y]
    [Module.Finite (PowerSeries ℤ_[p]) Y] {a : PowerSeries ℤ_[p]} (ha : a ≠ 0)
    (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a) (hkill : ∀ x : Y, a • x = 0) :
    Finite (LinearMap.ker (tZ (p := p) Y)) ∧ Finite (Y ⧸ LinearMap.range (tZ (p := p) Y)) := by
  have hrel := rel_prime_X_of_not_dvd hXa
  have hX0 : (PowerSeries.X : PowerSeries ℤ_[p]) ≠ 0 := PowerSeries.X_ne_zero
  have h1 : Finite (LinearMap.ker (LinearMap.lsmul (PowerSeries ℤ_[p]) Y PowerSeries.X)) := by
    haveI : Module.Finite (PowerSeries ℤ_[p])
        (LinearMap.ker (LinearMap.lsmul (PowerSeries ℤ_[p]) Y PowerSeries.X)) :=
      Module.IsNoetherian.finite _ _
    refine finite_of_killed_by_rel_prime ha hX0 hrel (fun x => Subtype.ext ?_) (fun x => Subtype.ext ?_)
    · rw [Submodule.coe_smul, Submodule.coe_zero]; exact hkill x.1
    · rw [Submodule.coe_smul, Submodule.coe_zero]; exact LinearMap.mem_ker.mp x.2
  have h2 : Finite (Y ⧸ LinearMap.range (LinearMap.lsmul (PowerSeries ℤ_[p]) Y PowerSeries.X)) := by
    refine finite_of_killed_by_rel_prime ha hX0 hrel (fun x => ?_) (fun x => ?_)
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, hkill, map_zero]
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, rfl⟩
  exact ⟨finZ_ker _, finZ_coker _⟩


/-- **chi is multiplicative on a product**: for A x B (Lambda-modules) with T-finite pieces,
if #coker T_A = #ker T_A * c1 and #coker T_B = #ker T_B * c2 then #coker T_(AxB) = #ker T_(AxB) * c1 c2. -/
theorem euler_prod {A B : Type*} [AddCommGroup A] [Module (PowerSeries ℤ_[p]) A] [AddCommGroup B]
    [Module (PowerSeries ℤ_[p]) B]
    [Finite (LinearMap.ker (tZ (p := p) A))] [Finite (A ⧸ LinearMap.range (tZ (p := p) A))]
    [Finite (LinearMap.ker (tZ (p := p) B))] [Finite (B ⧸ LinearMap.range (tZ (p := p) B))]
    [Finite (LinearMap.ker (tZ (p := p) (A × B)))] [Finite ((A × B) ⧸ LinearMap.range (tZ (p := p) (A × B)))]
    {c₁ c₂ : ℕ} (hA : Nat.card (A ⧸ LinearMap.range (tZ (p := p) A)) = Nat.card (LinearMap.ker (tZ (p := p) A)) * c₁)
    (hB : Nat.card (B ⧸ LinearMap.range (tZ (p := p) B)) = Nat.card (LinearMap.ker (tZ (p := p) B)) * c₂) :
    Nat.card ((A × B) ⧸ LinearMap.range (tZ (p := p) (A × B))) =
      Nat.card (LinearMap.ker (tZ (p := p) (A × B))) * (c₁ * c₂) := by
  have key := snake_six ((LinearMap.inl (PowerSeries ℤ_[p]) A B).restrictScalars ℤ)
    ((LinearMap.snd (PowerSeries ℤ_[p]) A B).restrictScalars ℤ)
    (fun y => ⟨fun h => ⟨y.1, Prod.ext rfl h.symm⟩, by rintro ⟨x, rfl⟩; rfl⟩)
    (fun a b h => congrArg Prod.fst h) (fun b => ⟨(0, b), rfl⟩) (tZ (p := p) A) (tZ (p := p) (A × B))
    (tZ (p := p) B) (tZ_comm _) (tZ_comm _)
  rw [hA, hB] at key
  have hkA : 0 < Nat.card (LinearMap.ker (tZ (p := p) A)) := Nat.card_pos
  have hkB : 0 < Nat.card (LinearMap.ker (tZ (p := p) B)) := Nat.card_pos
  have e : Nat.card ((A × B) ⧸ LinearMap.range (tZ (p := p) (A × B))) *
      (Nat.card (LinearMap.ker (tZ (p := p) A)) * Nat.card (LinearMap.ker (tZ (p := p) B))) =
      Nat.card (LinearMap.ker (tZ (p := p) (A × B))) * (c₁ * c₂) *
      (Nat.card (LinearMap.ker (tZ (p := p) A)) * Nat.card (LinearMap.ker (tZ (p := p) B))) := by
    linarith [key]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hkA hkB) e


/-- **gluing**: if b c kills M with b, c relatively prime and T dividing neither, and the Euler formula holds
on M[b] (constant c1) and M[c] (constant c2), then it holds on M with constant c1 c2. -/
theorem euler_split {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] {b c : PowerSeries ℤ_[p]} (hb : b ≠ 0) (hc : c ≠ 0)
    (hrel : IsRelPrime b c) (hXb : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ b)
    (hXc : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ c) (hk : ∀ x : M, (b * c) • x = 0) {c₁ c₂ : ℕ}
    (h1 : Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M b ⧸
        LinearMap.range (tZ (p := p) (Submodule.torsionBy (PowerSeries ℤ_[p]) M b))) =
      Nat.card (LinearMap.ker (tZ (p := p) (Submodule.torsionBy (PowerSeries ℤ_[p]) M b))) * c₁)
    (h2 : Nat.card (Submodule.torsionBy (PowerSeries ℤ_[p]) M c ⧸
        LinearMap.range (tZ (p := p) (Submodule.torsionBy (PowerSeries ℤ_[p]) M c))) =
      Nat.card (LinearMap.ker (tZ (p := p) (Submodule.torsionBy (PowerSeries ℤ_[p]) M c))) * c₂) :
    Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) = Nat.card (LinearMap.ker (tZ (p := p) M)) * (c₁ * c₂) := by
  set A := Submodule.torsionBy (PowerSeries ℤ_[p]) M b
  set B := Submodule.torsionBy (PowerSeries ℤ_[p]) M c
  have hXbc : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ b * c := fun h =>
    (PowerSeries.X_prime.dvd_or_dvd h).elim hXb hXc
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  haveI : Module.Finite (PowerSeries ℤ_[p]) A := Module.IsNoetherian.finite _ _
  haveI : Module.Finite (PowerSeries ℤ_[p]) B := Module.IsNoetherian.finite _ _
  have kA : ∀ x : A, b • x = 0 := fun x => Subtype.ext (by
    rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp x.2)
  have kB : ∀ x : B, c • x = 0 := fun x => Subtype.ext (by
    rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp x.2)
  have kP : ∀ x : A × B, (b * c) • x = 0 := fun x => Prod.ext
    (by rw [Prod.smul_fst, mul_comm, mul_smul, kA, smul_zero]; rfl)
    (by rw [Prod.smul_snd, mul_smul, kB, smul_zero]; rfl)
  obtain ⟨fkA, fcA⟩ := finite_tZ_of_kill (Y := A) hb hXb kA
  obtain ⟨fkB, fcB⟩ := finite_tZ_of_kill (Y := B) hc hXc kB
  obtain ⟨fkP, fcP⟩ := finite_tZ_of_kill (Y := A × B) hbc hXbc kP
  obtain ⟨fkM, fcM⟩ := finite_tZ_of_kill (Y := M) hbc hXbc hk
  have hP := euler_prod h1 h2
  -- the sum map
  let σ := A.subtype.coprod B.subtype
  let N := LinearMap.range σ
  haveI : Module.Finite (PowerSeries ℤ_[p]) N := Module.IsNoetherian.finite _ _
  obtain ⟨fkN, fcN⟩ := finite_tZ_of_kill (Y := N) hbc hXbc (fun x => Subtype.ext (by
    rw [Submodule.coe_smul, Submodule.coe_zero]; exact hk x.1))
  obtain ⟨hfin1, hfin2⟩ := primary_split_finite hb hc hrel hk
  let f := σ.rangeRestrict
  have hf : Function.Surjective f := LinearMap.surjective_rangeRestrict σ
  haveI hkf : Finite (LinearMap.ker f) := by
    rw [LinearMap.ker_rangeRestrict]
    refine Finite.of_injective (fun x : LinearMap.ker σ => (⟨x.1.1.1, Submodule.mem_inf.mpr ⟨x.1.1.2, ?_⟩⟩ :
      ↥(A ⊓ B))) ?_
    · have h0 : x.1.1.1 + x.1.2.1 = 0 := LinearMap.mem_ker.mp x.2
      rw [eq_neg_of_add_eq_zero_left h0]
      exact B.neg_mem x.1.2.2
    · intro x y hxy
      have hx0 : x.1.1.1 + x.1.2.1 = 0 := LinearMap.mem_ker.mp x.2
      have hy0 : y.1.1.1 + y.1.2.1 = 0 := LinearMap.mem_ker.mp y.2
      have e1 : x.1.1.1 = y.1.1.1 := by have := congrArg Subtype.val hxy; simpa using this
      apply Subtype.ext
      apply Prod.ext (Subtype.ext e1)
      apply Subtype.ext
      rw [eq_neg_of_add_eq_zero_right hx0, eq_neg_of_add_eq_zero_right hy0, e1]
  let g := N.subtype
  have hg : Function.Injective g := Submodule.injective_subtype _
  haveI : Finite (M ⧸ LinearMap.range g) := by
    rw [Submodule.range_subtype]
    show Finite (M ⧸ LinearMap.range (A.subtype.coprod B.subtype))
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
    exact hfin2
  haveI := finZ_ker f
  haveI := finZ_coker g
  -- invariance along f (finite kernel)
  let tK : LinearMap.ker (f.restrictScalars ℤ) →ₗ[ℤ] LinearMap.ker (f.restrictScalars ℤ) :=
    (tZ (p := p) (A × B)).restrict (fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      have := LinearMap.congr_fun (tZ_comm (p := p) f) x
      simp only [LinearMap.comp_apply] at this
      rw [this, hx, map_zero])
  have e1 := euler_char_invariance_quot (LinearMap.ker (f.restrictScalars ℤ)).subtype (f.restrictScalars ℤ)
    (LinearMap.exact_subtype_ker_map _) (Submodule.injective_subtype _) hf tK (tZ (p := p) (A × B))
    (tZ (p := p) N) (LinearMap.ext fun _ => rfl) (tZ_comm f)
  -- invariance along g (finite cokernel)
  let tC := (LinearMap.range (g.restrictScalars ℤ)).mapQ (LinearMap.range (g.restrictScalars ℤ))
    (tZ (p := p) M) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨tZ (p := p) N x, LinearMap.congr_fun (tZ_comm (p := p) g) x⟩)
  have e2 := euler_char_invariance_sub (g.restrictScalars ℤ) (LinearMap.range (g.restrictScalars ℤ)).mkQ
    (LinearMap.exact_map_mkQ_range _) hg (Submodule.mkQ_surjective _) (tZ (p := p) N) (tZ (p := p) M) tC
    (tZ_comm g) (LinearMap.ext fun _ => rfl)
  have hkP : 0 < Nat.card (LinearMap.ker (tZ (p := p) (A × B))) := Nat.card_pos
  have hkN : 0 < Nat.card (LinearMap.ker (tZ (p := p) N)) := Nat.card_pos
  rw [hP] at e1
  have hN : Nat.card (N ⧸ LinearMap.range (tZ (p := p) N)) =
      Nat.card (LinearMap.ker (tZ (p := p) N)) * (c₁ * c₂) := by
    have : Nat.card (N ⧸ LinearMap.range (tZ (p := p) N)) * Nat.card (LinearMap.ker (tZ (p := p) (A × B))) =
        Nat.card (LinearMap.ker (tZ (p := p) N)) * (c₁ * c₂) * Nat.card (LinearMap.ker (tZ (p := p) (A × B))) := by
      linarith [e1]
    exact Nat.eq_of_mul_eq_mul_right hkP this
  rw [hN] at e2
  have : Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) * Nat.card (LinearMap.ker (tZ (p := p) N)) =
      Nat.card (LinearMap.ker (tZ (p := p) M)) * (c₁ * c₂) * Nat.card (LinearMap.ker (tZ (p := p) N)) := by
    linarith [e2]
  exact Nat.eq_of_mul_eq_mul_right hkN this


/-- **Mazur's Euler-characteristic formula for every f.g. torsion Lambda-module with char(0) != 0**: if a
nonzero a with T not dividing a kills the f.g. Lambda-module M, then #coker(T on M) = #ker(T on M) * p^k
for some k (k = v_p(char(M)(0))), i.e. #M_Gamma / #M^Gamma is a power of p. -/
theorem mazur_euler_formula (a : PowerSeries ℤ_[p]) :
    a ≠ 0 → ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a →
    ∀ (M : Type) [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M],
      (∀ x : M, a • x = 0) →
      ∃ k : ℕ, Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) =
        Nat.card (LinearMap.ker (tZ (p := p) M)) * p ^ k := by
  induction a using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => intro h; exact absurd rfl h
  | h1 hu =>
    intro _ _ M _ _ _ hk
    refine ⟨0, ?_⟩
    haveI : Subsingleton M := ⟨fun x y => by
      obtain ⟨b, hb⟩ := hu.exists_left_inv
      have hx : x = 0 := by rw [← one_smul (PowerSeries ℤ_[p]) x, ← hb, mul_smul, hk, smul_zero]
      have hy : y = 0 := by rw [← one_smul (PowerSeries ℤ_[p]) y, ← hb, mul_smul, hk, smul_zero]
      rw [hx, hy]⟩
    haveI : Subsingleton (M ⧸ LinearMap.range (tZ (p := p) M)) :=
      (Submodule.mkQ_surjective _).subsingleton
    rw [pow_zero, mul_one, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
  | @hpr q i hπ =>
    intro hne hXa M _ _ _ hk
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      refine ⟨0, ?_⟩
      have hk' : ∀ x : M, x = 0 := fun x => by rw [← one_smul (PowerSeries ℤ_[p]) x, ← pow_zero q, hk]
      haveI : Subsingleton M := ⟨fun x y => by rw [hk' x, hk' y]⟩
      haveI : Subsingleton (M ⧸ LinearMap.range (tZ (p := p) M)) :=
        (Submodule.mkQ_surjective _).subsingleton
      rw [pow_zero, mul_one, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
    · have hX : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ q := fun h => hXa (h.trans (dvd_pow_self q hpos.ne'))
      obtain ⟨ι, hι, e, he⟩ := primary_euler hπ hX i hk
      refine ⟨∑ j, (PowerSeries.constantCoeff (q ^ e j)).valuation, ?_⟩
      rw [he, Finset.prod_pow_eq_pow_sum]
  | @hcp x y hrel hx hy =>
    intro hne hXa M _ _ _ hk
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hne
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hne
    have hXx : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ x := fun h => hXa (h.mul_right y)
    have hXy : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ y := fun h => hXa (h.mul_left x)
    haveI : Module.Finite (PowerSeries ℤ_[p]) (Submodule.torsionBy (PowerSeries ℤ_[p]) M x) :=
      Module.IsNoetherian.finite _ _
    haveI : Module.Finite (PowerSeries ℤ_[p]) (Submodule.torsionBy (PowerSeries ℤ_[p]) M y) :=
      Module.IsNoetherian.finite _ _
    obtain ⟨k₁, hk₁⟩ := hx hx0 hXx (Submodule.torsionBy (PowerSeries ℤ_[p]) M x) (fun z => Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp z.2))
    obtain ⟨k₂, hk₂⟩ := hy hy0 hXy (Submodule.torsionBy (PowerSeries ℤ_[p]) M y) (fun z => Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp z.2))
    refine ⟨k₁ + k₂, ?_⟩
    rw [pow_add]
    exact euler_split hx0 hy0 hrel hXx hXy hk hk₁ hk₂


/-- **Mazur's formula with an explicit characteristic element**: for a f.g. Lambda-module M killed by a != 0
with T not dividing a, there is g != 0 with T not dividing g and g | a^N for some N, such that
#coker(T on M) = #ker(T on M) * p^v_p(g(0)). -/
theorem mazur_euler_explicit (a : PowerSeries ℤ_[p]) :
    a ≠ 0 → ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a →
    ∀ (M : Type) [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M],
      (∀ x : M, a • x = 0) →
      ∃ g : PowerSeries ℤ_[p], g ≠ 0 ∧ ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ g ∧ (∃ N, g ∣ a ^ N) ∧
        Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) =
          Nat.card (LinearMap.ker (tZ (p := p) M)) * p ^ (PowerSeries.constantCoeff g).valuation := by
  induction a using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => intro h; exact absurd rfl h
  | h1 hu =>
    intro _ hXa M _ _ _ hk
    refine ⟨1, one_ne_zero, fun h => hXa (h.trans (one_dvd _)), ⟨0, by simp⟩, ?_⟩
    haveI : Subsingleton M := ⟨fun x y => by
      obtain ⟨b, hb⟩ := hu.exists_left_inv
      have hx : x = 0 := by rw [← one_smul (PowerSeries ℤ_[p]) x, ← hb, mul_smul, hk, smul_zero]
      have hy : y = 0 := by rw [← one_smul (PowerSeries ℤ_[p]) y, ← hb, mul_smul, hk, smul_zero]
      rw [hx, hy]⟩
    haveI : Subsingleton (M ⧸ LinearMap.range (tZ (p := p) M)) :=
      (Submodule.mkQ_surjective _).subsingleton
    rw [map_one, PadicInt.valuation_one, pow_zero, mul_one,
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
  | @hpr q i hπ =>
    intro hne hXa M _ _ _ hk
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      refine ⟨1, one_ne_zero, fun h => hXa (h.trans (one_dvd _)), ⟨0, by simp⟩, ?_⟩
      have hk' : ∀ x : M, x = 0 := fun x => by rw [← one_smul (PowerSeries ℤ_[p]) x, ← pow_zero q, hk]
      haveI : Subsingleton M := ⟨fun x y => by rw [hk' x, hk' y]⟩
      haveI : Subsingleton (M ⧸ LinearMap.range (tZ (p := p) M)) :=
        (Submodule.mkQ_surjective _).subsingleton
      rw [map_one, PadicInt.valuation_one, pow_zero, mul_one,
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
    · have hX : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ q := fun h => hXa (h.trans (dvd_pow_self q hpos.ne'))
      obtain ⟨ι, hι, e, he⟩ := primary_euler hπ hX i hk
      have hq0 : PowerSeries.constantCoeff q ≠ 0 := fun hz => hX (PowerSeries.X_dvd_iff.mpr hz)
      refine ⟨q ^ (∑ j, e j), pow_ne_zero _ hπ.ne_zero,
        fun h => hX (PowerSeries.X_prime.dvd_of_dvd_pow h),
        ⟨∑ j, e j, by rw [← pow_mul]; exact pow_dvd_pow q (Nat.le_mul_of_pos_left _ hpos)⟩, ?_⟩
      · rw [he, Finset.prod_pow_eq_pow_sum, map_pow, PadicInt.valuation_pow]
        congr 2
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [map_pow, PadicInt.valuation_pow]
  | @hcp x y hrel hx hy =>
    intro hne hXa M _ _ _ hk
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hne
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hne
    have hXx : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ x := fun h => hXa (h.mul_right y)
    have hXy : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ y := fun h => hXa (h.mul_left x)
    haveI : Module.Finite (PowerSeries ℤ_[p]) (Submodule.torsionBy (PowerSeries ℤ_[p]) M x) :=
      Module.IsNoetherian.finite _ _
    haveI : Module.Finite (PowerSeries ℤ_[p]) (Submodule.torsionBy (PowerSeries ℤ_[p]) M y) :=
      Module.IsNoetherian.finite _ _
    obtain ⟨g₁, hg₁, hXg₁, ⟨N₁, hN₁⟩, hk₁⟩ := hx hx0 hXx (Submodule.torsionBy (PowerSeries ℤ_[p]) M x)
      (fun z => Subtype.ext (by
        rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp z.2))
    obtain ⟨g₂, hg₂, hXg₂, ⟨N₂, hN₂⟩, hk₂⟩ := hy hy0 hXy (Submodule.torsionBy (PowerSeries ℤ_[p]) M y)
      (fun z => Subtype.ext (by
        rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp z.2))
    have hc₁ : PowerSeries.constantCoeff g₁ ≠ 0 := fun hz => hXg₁ (PowerSeries.X_dvd_iff.mpr hz)
    have hc₂ : PowerSeries.constantCoeff g₂ ≠ 0 := fun hz => hXg₂ (PowerSeries.X_dvd_iff.mpr hz)
    refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun h => (PowerSeries.X_prime.dvd_or_dvd h).elim hXg₁ hXg₂,
      ⟨N₁ + N₂, ?_⟩, ?_⟩
    · rw [mul_pow]
      exact mul_dvd_mul (hN₁.trans (pow_dvd_pow x (Nat.le_add_right _ _)))
        (hN₂.trans (pow_dvd_pow y (Nat.le_add_left _ _)))
    · rw [map_mul, PadicInt.valuation_mul hc₁ hc₂, pow_add]
      exact euler_split hx0 hy0 hrel hXx hXy hk hk₁ hk₂

/-- **Mazur's Euler-characteristic formula for a pi-primary module**: for a f.g. Lambda-module M killed by
pi^n (pi prime, not associated to T) there are exponents e_i with
#coker(T on M) = #ker(T on M) * prod_i p^v_p((pi^e_i)(0)). -/
theorem primary_euler_len {M : Type} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] {π : PowerSeries ℤ_[p]} (hπ : Prime π)
    (hX : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π) (n : ℕ) (hkill : ∀ x : M, π ^ n • x = 0) :
    haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      Module.length (Localization.AtPrime (Ideal.span {π}))
          (LocalizedModule (Ideal.span {π}).primeCompl M) = ((∑ i, e i : ℕ) : ℕ∞) ∧
      Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) =
        Nat.card (LinearMap.ker (tZ (p := p) M)) *
          ∏ i, p ^ (PowerSeries.constantCoeff (π ^ e i)).valuation := by
  classical
  haveI hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  haveI : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {π})) :=
    localization_principal_prime_dvr π hπ.ne_zero
  have hle := (Ideal.span {π}).primeCompl_le_nonZeroDivisors
  haveI : IsDomain (Localization.AtPrime (Ideal.span {π})) := IsLocalization.isDomain_localization hle
  haveI : Module.Finite (Localization.AtPrime (Ideal.span {π}))
      (LocalizedModule (Ideal.span {π}).primeCompl M) :=
    Module.Finite.of_isLocalizedModule (S := (Ideal.span {π}).primeCompl)
      (Rₚ := Localization.AtPrime (Ideal.span {π}))
      (f := LocalizedModule.mkLinearMap (Ideal.span {π}).primeCompl M)
  have hinj : Function.Injective (algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime (Ideal.span {π}))) :=
    IsLocalization.injective _ hle
  have ha' : algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime (Ideal.span {π})) (π ^ n) ∈
      nonZeroDivisors (Localization.AtPrime (Ideal.span {π})) :=
    mem_nonZeroDivisors_of_ne_zero (fun h => (pow_ne_zero n hπ.ne_zero) (hinj (h.trans (map_zero _).symm)))
  have htL : Module.IsTorsion (Localization.AtPrime (Ideal.span {π}))
      (LocalizedModule (Ideal.span {π}).primeCompl M) := by
    intro y
    refine ⟨⟨_, ha'⟩, ?_⟩
    induction y using LocalizedModule.induction_on with
    | h m s =>
      change algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime (Ideal.span {π})) (π ^ n) •
        LocalizedModule.mk m s = 0
      rw [algebraMap_smul, LocalizedModule.smul'_mk, hkill, LocalizedModule.zero_mk]
  obtain ⟨hirr, _⟩ := localization_uniformizer π hπ.ne_zero
  obtain ⟨ι, hι, e, ⟨φ1⟩, hlen⟩ := dvr_decomp_pi htL hirr
  have hspan : ∀ i, Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime (Ideal.span {π})) π ^ e i} =
      Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization.AtPrime (Ideal.span {π})) (π ^ e i)} := by
    intro i; rw [map_pow]
  let φ := φ1.trans (LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _ (hspan i))
  refine ⟨ι, hι, e, hlen, ?_⟩
  let α := LocalizedModule.mkLinearMap (Ideal.span {π}).primeCompl M
  let Ψ := psiMap (R := PowerSeries ℤ_[p]) (L := Localization.AtPrime (Ideal.span {π})) (π := π) e φ
  let S := LinearMap.range α ⊔ LinearMap.range Ψ
  have hkillE : ∀ c : (∀ i, PowerSeries ℤ_[p] ⧸ Ideal.span {π ^ e i}), π ^ (∑ i, e i) • c = 0 := by
    intro c
    funext i
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (c i)
    rw [Pi.smul_apply, ← hy, Pi.zero_apply, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_right (pow_dvd_pow π (Finset.single_le_sum (fun j _ => Nat.zero_le (e j))
      (Finset.mem_univ i))) y
  have hkillS : ∀ y ∈ S, π ^ (n + ∑ i, e i) • y = 0 := by
    intro y hy
    obtain ⟨a, ⟨m, rfl⟩, b, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    have h1 : π ^ (n + ∑ i, e i) • α m = 0 := by
      rw [← map_smul, pow_add, mul_comm, mul_smul, hkill, smul_zero, map_zero]
    have h2 : π ^ (n + ∑ i, e i) • Ψ c = 0 := by
      rw [← map_smul, pow_add, mul_smul, hkillE, smul_zero, map_zero]
    rw [smul_add, h1, h2, add_zero]
  have hfa : (LinearMap.range α).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map α
  have hfΨ : (LinearMap.range Ψ).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map Ψ
  haveI hSfin : Module.Finite (PowerSeries ℤ_[p]) S := Module.Finite.iff_fg.mpr (hfa.sup hfΨ)
  haveI : Module.Finite (PowerSeries ℤ_[p]) (LinearMap.range α) := Module.Finite.iff_fg.mpr hfa
  -- leg f : M ->> alpha(M)
  let f := α.rangeRestrict
  have hf : Function.Surjective f := LinearMap.surjective_rangeRestrict α
  haveI : Finite (LinearMap.ker f) := by
    rw [LinearMap.ker_rangeRestrict]; exact primary_localize_ker_finite hπ n hkill
  -- leg g : alpha(M) >-> S
  let g := Submodule.inclusion (le_sup_left : LinearMap.range α ≤ S)
  have hg : Function.Injective g := Submodule.inclusion_injective _
  haveI : Finite (S ⧸ LinearMap.range g) := by
    rw [Submodule.range_inclusion]
    exact quotient_alpha_finite hπ (n + ∑ i, e i) S hSfin hkillS le_sup_left
  -- leg h : E >-> S
  have hΨ : Function.Injective Ψ := psiMap_injective e φ hπ
  let h := Ψ.codRestrict S (fun c => Submodule.mem_sup_right (LinearMap.mem_range_self Ψ c))
  have hh : Function.Injective h := fun a b hab => hΨ (congrArg Subtype.val hab)
  haveI : Finite (S ⧸ LinearMap.range h) := by
    refine finite_of_primary_local_zero hπ (n + ∑ i, e i) (fun x => ?_) (fun x => ?_)
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul]
      have : π ^ (n + ∑ i, e i) • y = 0 := Subtype.ext (by
        rw [Submodule.coe_smul, Submodule.coe_zero]; exact hkillS y.1 y.2)
      rw [this, map_zero]
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨t, ht, ⟨c, hc⟩⟩ := psiMap_generates e φ y.1
      refine ⟨t, fun hd => ht (Ideal.mem_span_singleton.mpr hd), ?_⟩
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨c, Subtype.ext hc⟩
  -- T on E
  have h0 : ∀ i, PowerSeries.constantCoeff (π ^ e i) ≠ 0 := fun i => by
    rw [map_pow]; exact pow_ne_zero _ (fun hz => hX (PowerSeries.X_dvd_iff.mpr hz))
  have hE0 : LinearMap.ker (mulTPi fun i => π ^ e i) = ⊥ := LinearMap.ker_eq_bot.mpr (mulTPi_injective h0)
  have hEc := card_coker_mulTPi h0
  haveI : Finite ((∀ i, PowerSeries ℤ_[p] ⧸ Ideal.span {π ^ e i}) ⧸
      LinearMap.range (mulTPi fun i => π ^ e i)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hEc]; exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hhT : (h.restrictScalars ℤ) ∘ₗ (mulTPi fun i => π ^ e i) = tZ (p := p) S ∘ₗ (h.restrictScalars ℤ) := by
    refine LinearMap.ext fun c => ?_
    have hc : (mulTPi fun i => π ^ e i) c = (PowerSeries.X : PowerSeries ℤ_[p]) • c := by
      funext i
      change Ideal.Quotient.mk _ (PowerSeries.X : PowerSeries ℤ_[p]) * c i =
        (PowerSeries.X : PowerSeries ℤ_[p]) • c i
      generalize c i = z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_mul, ← Ideal.Quotient.mk_eq_mk, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
        smul_eq_mul]
    change h ((mulTPi fun i => π ^ e i) c) = (PowerSeries.X : PowerSeries ℤ_[p]) • h c
    rw [hc, map_smul]
  -- finiteness of T on M, alpha(M), S
  obtain ⟨kM, cM⟩ := finite_tZ (Y := M) hπ hX n hkill
  obtain ⟨kN, cN⟩ := finite_tZ (Y := LinearMap.range α) hπ hX n (fun x => Subtype.ext (by
    obtain ⟨m, hm⟩ := x.2
    rw [Submodule.coe_smul, Submodule.coe_zero, ← hm, ← map_smul, hkill, map_zero]))
  obtain ⟨kS, cS⟩ := finite_tZ (Y := S) hπ hX (n + ∑ i, e i) (fun x => Subtype.ext (by
    rw [Submodule.coe_smul, Submodule.coe_zero]; exact hkillS x.1 x.2))
  haveI := finZ_ker f
  haveI := finZ_coker g
  haveI := finZ_coker h
  exact euler_chain (tZ (p := p) M) (tZ (p := p) (LinearMap.range α)) (tZ (p := p) S)
    (mulTPi fun i => π ^ e i) (f.restrictScalars ℤ) hf (tZ_comm f) (g.restrictScalars ℤ) hg (tZ_comm g)
    (h.restrictScalars ℤ) hh hhT hE0 _ hEc



/-- the characteristic exponent of M at a prime element pi: the length of M_(pi) over Lambda_(pi). -/
noncomputable def ordPi (π : PowerSeries ℤ_[p]) (hπ : Prime π) (M : Type) [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] : ℕ :=
  haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  (Module.length (Localization.AtPrime (Ideal.span {π}))
    (LocalizedModule (Ideal.span {π}).primeCompl M)).toNat

/-- **Mazur's formula with the characteristic element controlled by the characteristic exponents**:
there is g with #coker T = #ker T * p^v_p(g(0)) such that g divides every L that every pi^ord_pi(M)
divides (pi prime, T not dividing pi). -/
theorem mazur_euler_char (a : PowerSeries ℤ_[p]) :
    a ≠ 0 → ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a →
    ∀ (M : Type) [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M],
      (∀ x : M, a • x = 0) →
      ∃ g : PowerSeries ℤ_[p], g ≠ 0 ∧ ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ g ∧ (∃ N, g ∣ a ^ N) ∧
        (∀ L : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π),
            ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π → π ^ ordPi π hπ M ∣ L) → g ∣ L) ∧
        Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) =
          Nat.card (LinearMap.ker (tZ (p := p) M)) * p ^ (PowerSeries.constantCoeff g).valuation := by
  induction a using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => intro h; exact absurd rfl h
  | h1 hu =>
    intro _ hXa M _ _ _ hk
    refine ⟨1, one_ne_zero, fun h => hXa (h.trans (one_dvd _)), ⟨0, by simp⟩, fun L _ => one_dvd L, ?_⟩
    haveI : Subsingleton M := ⟨fun x y => by
      obtain ⟨b, hb⟩ := hu.exists_left_inv
      have hx : x = 0 := by rw [← one_smul (PowerSeries ℤ_[p]) x, ← hb, mul_smul, hk, smul_zero]
      have hy : y = 0 := by rw [← one_smul (PowerSeries ℤ_[p]) y, ← hb, mul_smul, hk, smul_zero]
      rw [hx, hy]⟩
    haveI : Subsingleton (M ⧸ LinearMap.range (tZ (p := p) M)) :=
      (Submodule.mkQ_surjective _).subsingleton
    rw [map_one, PadicInt.valuation_one, pow_zero, mul_one,
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
  | @hpr q i hπ =>
    intro hne hXa M _ _ _ hk
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      refine ⟨1, one_ne_zero, fun h => hXa (h.trans (one_dvd _)), ⟨0, by simp⟩, fun L _ => one_dvd L, ?_⟩
      have hk' : ∀ x : M, x = 0 := fun x => by rw [← one_smul (PowerSeries ℤ_[p]) x, ← pow_zero q, hk]
      haveI : Subsingleton M := ⟨fun x y => by rw [hk' x, hk' y]⟩
      haveI : Subsingleton (M ⧸ LinearMap.range (tZ (p := p) M)) :=
        (Submodule.mkQ_surjective _).subsingleton
      rw [map_one, PadicInt.valuation_one, pow_zero, mul_one,
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
    · have hX : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ q := fun h => hXa (h.trans (dvd_pow_self q hpos.ne'))
      obtain ⟨ι, hι, e, hlen, he⟩ := primary_euler_len hπ hX i hk
      have hord : ordPi q hπ M = ∑ j, e j := by
        show (Module.length _ _).toNat = _
        rw [hlen, ENat.toNat_coe]
      refine ⟨q ^ (∑ j, e j), pow_ne_zero _ hπ.ne_zero,
        fun h => hX (PowerSeries.X_prime.dvd_of_dvd_pow h),
        ⟨∑ j, e j, by rw [← pow_mul]; exact pow_dvd_pow q (Nat.le_mul_of_pos_left _ hpos)⟩,
        fun L hL => hord ▸ hL q hπ hX, ?_⟩
      rw [he, Finset.prod_pow_eq_pow_sum, map_pow, PadicInt.valuation_pow]
      congr 2
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [map_pow, PadicInt.valuation_pow]
  | @hcp x y hrel hx hy =>
    intro hne hXa M _ _ _ hk
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hne
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hne
    have hXx : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ x := fun h => hXa (h.mul_right y)
    have hXy : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ y := fun h => hXa (h.mul_left x)
    haveI : Module.Finite (PowerSeries ℤ_[p]) (Submodule.torsionBy (PowerSeries ℤ_[p]) M x) :=
      Module.IsNoetherian.finite _ _
    haveI : Module.Finite (PowerSeries ℤ_[p]) (Submodule.torsionBy (PowerSeries ℤ_[p]) M y) :=
      Module.IsNoetherian.finite _ _
    have kx : ∀ z : Submodule.torsionBy (PowerSeries ℤ_[p]) M x, x • z = 0 := fun z => Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp z.2)
    have ky : ∀ z : Submodule.torsionBy (PowerSeries ℤ_[p]) M y, y • z = 0 := fun z => Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp z.2)
    obtain ⟨g₁, hg₁, hXg₁, ⟨N₁, hN₁⟩, hL₁, hk₁⟩ := hx hx0 hXx (Submodule.torsionBy (PowerSeries ℤ_[p]) M x) kx
    obtain ⟨g₂, hg₂, hXg₂, ⟨N₂, hN₂⟩, hL₂, hk₂⟩ := hy hy0 hXy (Submodule.torsionBy (PowerSeries ℤ_[p]) M y) ky
    have hc₁ : PowerSeries.constantCoeff g₁ ≠ 0 := fun hz => hXg₁ (PowerSeries.X_dvd_iff.mpr hz)
    have hc₂ : PowerSeries.constantCoeff g₂ ≠ 0 := fun hz => hXg₂ (PowerSeries.X_dvd_iff.mpr hz)
    have hk' : ∀ z : M, (y * x) • z = 0 := fun z => by rw [mul_comm]; exact hk z
    -- ord transfer to the two parts
    have hordx : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ π ∣ y →
        ordPi π hπ (Submodule.torsionBy (PowerSeries ℤ_[p]) M x) = ordPi π hπ M := by
      intro π hπ hπy
      haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
      show (Module.length _ _).toNat = (Module.length _ _).toNat
      rw [length_torsionBy_localized (Ideal.span {π}) (c := y)
        (fun h => hπy (Ideal.mem_span_singleton.mp h)) hk]
    have hordy : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ π ∣ x →
        ordPi π hπ (Submodule.torsionBy (PowerSeries ℤ_[p]) M y) = ordPi π hπ M := by
      intro π hπ hπx
      haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
      show (Module.length _ _).toNat = (Module.length _ _).toNat
      rw [length_torsionBy_localized (Ideal.span {π}) (c := x)
        (fun h => hπx (Ideal.mem_span_singleton.mp h)) hk']
    have hord0x : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ π ∣ x →
        ordPi π hπ (Submodule.torsionBy (PowerSeries ℤ_[p]) M x) = 0 := by
      intro π hπ hπx
      haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
      show (Module.length _ _).toNat = 0
      rw [ord_eq_zero_of_not_dvd hπx kx]; rfl
    have hord0y : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ π ∣ y →
        ordPi π hπ (Submodule.torsionBy (PowerSeries ℤ_[p]) M y) = 0 := by
      intro π hπ hπy
      haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
      show (Module.length _ _).toNat = 0
      rw [ord_eq_zero_of_not_dvd hπy ky]; rfl
    have hrelg : IsRelPrime g₁ g₂ :=
      ((hrel.pow (m := N₁) (n := N₂)).of_dvd_left hN₁).of_dvd_right hN₂
    refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun h => (PowerSeries.X_prime.dvd_or_dvd h).elim hXg₁ hXg₂,
      ⟨N₁ + N₂, ?_⟩, ?_, ?_⟩
    · rw [mul_pow]
      exact mul_dvd_mul (hN₁.trans (pow_dvd_pow x (Nat.le_add_right _ _)))
        (hN₂.trans (pow_dvd_pow y (Nat.le_add_left _ _)))
    · intro L hL
      have h1 : g₁ ∣ L := hL₁ L fun π hπ hXπ => by
        by_cases hπy : π ∣ y
        · have hπx : ¬ π ∣ x := fun h => hπ.not_unit (hrel h hπy)
          rw [hord0x π hπ hπx, pow_zero]; exact one_dvd L
        · rw [hordx π hπ hπy]; exact hL π hπ hXπ
      have h2 : g₂ ∣ L := hL₂ L fun π hπ hXπ => by
        by_cases hπx : π ∣ x
        · have hπy : ¬ π ∣ y := fun h => hπ.not_unit (hrel hπx h)
          rw [hord0y π hπ hπy, pow_zero]; exact one_dvd L
        · rw [hordy π hπ hπx]; exact hL π hπ hXπ
      exact hrelg.mul_dvd h1 h2
    · rw [map_mul, PadicInt.valuation_mul hc₁ hc₂, pow_add]
      exact euler_split hx0 hy0 hrel hXx hXy hk hk₁ hk₂

/-- **the conditional upper bound (Kato direction)**: if every characteristic exponent pi^ord_pi(M)
divides L and L(0) != 0, then #coker(T on M) <= #ker(T on M) * p^v_p(L(0)). -/
theorem euler_bound_of_char_dvd (a : PowerSeries ℤ_[p]) (ha : a ≠ 0)
    (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a) (M : Type) [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M] (hk : ∀ x : M, a • x = 0)
    (L : PowerSeries ℤ_[p]) (hL0 : PowerSeries.constantCoeff L ≠ 0)
    (hL : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π →
      π ^ ordPi π hπ M ∣ L) :
    Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) ≤
      Nat.card (LinearMap.ker (tZ (p := p) M)) * p ^ (PowerSeries.constantCoeff L).valuation := by
  obtain ⟨g, _, _, _, hgL, hcard⟩ := mazur_euler_char a ha hXa M hk
  rw [hcard]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (valuation_le_of_dvd (map_dvd PowerSeries.constantCoeff (hgL L hL)) hL0)


theorem ordPi_congr {π q : PowerSeries ℤ_[p]} (hπ : Prime π) (hq : Prime q) (h : Associated π q)
    (M : Type) [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] : ordPi π hπ M = ordPi q hq M := by
  have hspan : Ideal.span {π} = Ideal.span {q} := Ideal.span_singleton_eq_span_singleton.mpr h
  unfold ordPi
  have key : ∀ (P Q : Ideal (PowerSeries ℤ_[p])) [P.IsPrime] [Q.IsPrime], P = Q →
      (Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl M)).toNat =
        (Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl M)).toNat := by
    intro P Q _ _ hPQ; subst hPQ; rfl
  haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  haveI : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  exact key _ _ hspan

theorem ordPi_eq_zero {π : PowerSeries ℤ_[p]} (hπ : Prime π) {M : Type} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] {y : PowerSeries ℤ_[p]} (hy : ¬ π ∣ y) (hk : ∀ x : M, y • x = 0) :
    ordPi π hπ M = 0 := by
  haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  show (Module.length _ _).toNat = 0
  rw [ord_eq_zero_of_not_dvd hy hk]; rfl

theorem ordPi_torsionBy {π : PowerSeries ℤ_[p]} (hπ : Prime π) {M : Type} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] {b c : PowerSeries ℤ_[p]} (hc : ¬ π ∣ c) (hk : ∀ x : M, (b * c) • x = 0) :
    ordPi π hπ (Submodule.torsionBy (PowerSeries ℤ_[p]) M b) = ordPi π hπ M := by
  haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  show (Module.length _ _).toNat = (Module.length _ _).toNat
  rw [length_torsionBy_localized (Ideal.span {π}) (c := c) (fun h => hc (Ideal.mem_span_singleton.mp h)) hk]

/-- **every characteristic exponent divides the characteristic element**: for the g of mazur_euler_char,
pi^ord_pi(M) | g for every prime pi. -/
theorem mazur_char_dvd (a : PowerSeries ℤ_[p]) :
    a ≠ 0 → ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a →
    ∀ (M : Type) [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M],
      (∀ x : M, a • x = 0) →
      ∃ g : PowerSeries ℤ_[p], g ≠ 0 ∧ ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ g ∧ (∃ N, g ∣ a ^ N) ∧
        (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), π ^ ordPi π hπ M ∣ g) ∧
        Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) =
          Nat.card (LinearMap.ker (tZ (p := p) M)) * p ^ (PowerSeries.constantCoeff g).valuation := by
  induction a using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => intro h; exact absurd rfl h
  | h1 hu =>
    intro _ hXa M _ _ _ hk
    refine ⟨1, one_ne_zero, fun h => hXa (h.trans (one_dvd _)), ⟨0, by simp⟩, fun π hπ => ?_, ?_⟩
    · rw [ordPi_eq_zero hπ (fun h => hπ.not_unit (isUnit_of_dvd_unit h hu)) hk, pow_zero]
    · haveI : Subsingleton M := ⟨fun x y => by
        obtain ⟨b, hb⟩ := hu.exists_left_inv
        have hx : x = 0 := by rw [← one_smul (PowerSeries ℤ_[p]) x, ← hb, mul_smul, hk, smul_zero]
        have hy : y = 0 := by rw [← one_smul (PowerSeries ℤ_[p]) y, ← hb, mul_smul, hk, smul_zero]
        rw [hx, hy]⟩
      haveI : Subsingleton (M ⧸ LinearMap.range (tZ (p := p) M)) :=
        (Submodule.mkQ_surjective _).subsingleton
      rw [map_one, PadicInt.valuation_one, pow_zero, mul_one,
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
        Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
  | @hpr q i hq =>
    intro hne hXa M _ _ _ hk
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have hu : IsUnit (q ^ 0) := by rw [pow_zero]; exact isUnit_one
      refine ⟨1, one_ne_zero, fun h => hXa (h.trans (one_dvd _)), ⟨0, by simp⟩, fun π hπ => ?_, ?_⟩
      · rw [ordPi_eq_zero hπ (fun h => hπ.not_unit (isUnit_of_dvd_unit h hu)) hk, pow_zero]
      · have hk' : ∀ x : M, x = 0 := fun x => by rw [← one_smul (PowerSeries ℤ_[p]) x, ← pow_zero q, hk]
        haveI : Subsingleton M := ⟨fun x y => by rw [hk' x, hk' y]⟩
        haveI : Subsingleton (M ⧸ LinearMap.range (tZ (p := p) M)) :=
          (Submodule.mkQ_surjective _).subsingleton
        rw [map_one, PadicInt.valuation_one, pow_zero, mul_one,
          Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
          Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
    · have hX : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ q := fun h => hXa (h.trans (dvd_pow_self q hpos.ne'))
      obtain ⟨ι, hι, e, hlen, he⟩ := primary_euler_len hq hX i hk
      have hord : ordPi q hq M = ∑ j, e j := by
        show (Module.length _ _).toNat = _
        rw [hlen, ENat.toNat_coe]
      refine ⟨q ^ (∑ j, e j), pow_ne_zero _ hq.ne_zero,
        fun h => hX (PowerSeries.X_prime.dvd_of_dvd_pow h),
        ⟨∑ j, e j, by rw [← pow_mul]; exact pow_dvd_pow q (Nat.le_mul_of_pos_left _ hpos)⟩,
        fun π hπ => ?_, ?_⟩
      · by_cases hπq : π ∣ q
        · have hassoc := hπ.associated_of_dvd hq hπq
          rw [ordPi_congr hπ hq hassoc M, hord]
          exact pow_dvd_pow_of_dvd hπq _
        · have : ¬ π ∣ q ^ i := fun h => hπq (hπ.dvd_of_dvd_pow h)
          rw [ordPi_eq_zero hπ this hk, pow_zero]; exact one_dvd _
      · rw [he, Finset.prod_pow_eq_pow_sum, map_pow, PadicInt.valuation_pow]
        congr 2
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [map_pow, PadicInt.valuation_pow]
  | @hcp x y hrel hx hy =>
    intro hne hXa M _ _ _ hk
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hne
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hne
    have hXx : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ x := fun h => hXa (h.mul_right y)
    have hXy : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ y := fun h => hXa (h.mul_left x)
    haveI : Module.Finite (PowerSeries ℤ_[p]) (Submodule.torsionBy (PowerSeries ℤ_[p]) M x) :=
      Module.IsNoetherian.finite _ _
    haveI : Module.Finite (PowerSeries ℤ_[p]) (Submodule.torsionBy (PowerSeries ℤ_[p]) M y) :=
      Module.IsNoetherian.finite _ _
    have kx : ∀ z : Submodule.torsionBy (PowerSeries ℤ_[p]) M x, x • z = 0 := fun z => Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp z.2)
    have ky : ∀ z : Submodule.torsionBy (PowerSeries ℤ_[p]) M y, y • z = 0 := fun z => Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_zero]; exact (Submodule.mem_torsionBy_iff _ _).mp z.2)
    obtain ⟨g₁, hg₁, hXg₁, ⟨N₁, hN₁⟩, hD₁, hk₁⟩ := hx hx0 hXx (Submodule.torsionBy (PowerSeries ℤ_[p]) M x) kx
    obtain ⟨g₂, hg₂, hXg₂, ⟨N₂, hN₂⟩, hD₂, hk₂⟩ := hy hy0 hXy (Submodule.torsionBy (PowerSeries ℤ_[p]) M y) ky
    have hc₁ : PowerSeries.constantCoeff g₁ ≠ 0 := fun hz => hXg₁ (PowerSeries.X_dvd_iff.mpr hz)
    have hc₂ : PowerSeries.constantCoeff g₂ ≠ 0 := fun hz => hXg₂ (PowerSeries.X_dvd_iff.mpr hz)
    have hk' : ∀ z : M, (y * x) • z = 0 := fun z => by rw [mul_comm]; exact hk z
    refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun h => (PowerSeries.X_prime.dvd_or_dvd h).elim hXg₁ hXg₂,
      ⟨N₁ + N₂, ?_⟩, fun π hπ => ?_, ?_⟩
    · rw [mul_pow]
      exact mul_dvd_mul (hN₁.trans (pow_dvd_pow x (Nat.le_add_right _ _)))
        (hN₂.trans (pow_dvd_pow y (Nat.le_add_left _ _)))
    · by_cases hπy : π ∣ y
      · have hπx : ¬ π ∣ x := fun h => hπ.not_unit (hrel h hπy)
        rw [← ordPi_torsionBy hπ hπx hk']
        exact (hD₂ π hπ).trans (dvd_mul_left _ _)
      · rw [← ordPi_torsionBy hπ hπy hk]
        exact (hD₁ π hπ).trans (dvd_mul_right _ _)
    · rw [map_mul, PadicInt.valuation_mul hc₁ hc₂, pow_add]
      exact euler_split hx0 hy0 hrel hXx hXy hk hk₁ hk₂

/-- **the conditional lower bound (Skinner-Urban direction)**: if L divides every element that all the
pi^ord_pi(M) divide (L | char(M)) and the characteristic element's constant term is nonzero, then
#coker(T on M) >= #ker(T on M) * p^v_p(L(0)). -/
theorem euler_bound_of_dvd_char (a : PowerSeries ℤ_[p]) (ha : a ≠ 0)
    (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a) (M : Type) [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M] (hk : ∀ x : M, a • x = 0)
    (L : PowerSeries ℤ_[p])
    (hL : ∀ h : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), π ^ ordPi π hπ M ∣ h) → L ∣ h) :
    Nat.card (LinearMap.ker (tZ (p := p) M)) * p ^ (PowerSeries.constantCoeff L).valuation ≤
      Nat.card (M ⧸ LinearMap.range (tZ (p := p) M)) := by
  obtain ⟨g, _, hXg, _, hD, hcard⟩ := mazur_char_dvd a ha hXa M hk
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := fun hz => hXg (PowerSeries.X_dvd_iff.mpr hz)
  rw [hcard]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (valuation_le_of_dvd (map_dvd PowerSeries.constantCoeff (hL g hD)) hg0)

end PrimaryEuler

#print axioms mazur_char_dvd
#print axioms euler_bound_of_dvd_char
