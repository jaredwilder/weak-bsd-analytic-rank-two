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



open CharacterModule

section Dual
variable {A : Type*} [AddCommGroup A]

/-- the characters of A vanishing on t(A). -/
def killedChars (t : A →+ A) : AddSubgroup (A →+ AddCircle (1 : ℚ)) where
  carrier := {c | c.comp t = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [AddMonoidHom.add_comp, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [AddMonoidHom.neg_comp, ha, neg_zero]

/-- **ker(t^dual) = (coker t)^dual**: characters killed by composing with t are the characters of A/t(A). -/
noncomputable def killedCharsEquiv (t : A →+ A) :
    killedChars t ≃+ (A ⧸ t.range →+ AddCircle (1 : ℚ)) where
  toFun c := QuotientAddGroup.lift t.range c.1 (by
    rintro _ ⟨x, rfl⟩
    have := congrArg (fun f => f x) c.2
    simpa using this)
  invFun d := ⟨d.comp (QuotientAddGroup.mk' t.range), by
    show (d.comp (QuotientAddGroup.mk' t.range)).comp t = 0
    ext x
    show d (QuotientAddGroup.mk' t.range (t x)) = 0
    have h0 : QuotientAddGroup.mk' t.range (t x) = 0 :=
      (QuotientAddGroup.eq_zero_iff (t x)).mpr (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)
    rw [h0, map_zero]⟩
  left_inv c := by ext x; rfl
  right_inv d := by ext x; rfl
  map_add' c d := by ext x; rfl

theorem card_killedChars (t : A →+ A) :
    Nat.card (killedChars t) = Nat.card (A ⧸ t.range →+ AddCircle (1 : ℚ)) :=
  Nat.card_congr (killedCharsEquiv t).toEquiv

end Dual


section Dual2
variable {A : Type*} [AddCommGroup A] (t : A →+ A)

/-- t^dual : c |-> c . t. -/
def dualT : (A →+ AddCircle (1 : ℚ)) →+ (A →+ AddCircle (1 : ℚ)) where
  toFun c := c.comp t
  map_zero' := AddMonoidHom.zero_comp t
  map_add' a b := AddMonoidHom.add_comp a b t

/-- restriction of characters to ker t. -/
def restrictT : (A →+ AddCircle (1 : ℚ)) →+ (t.ker →+ AddCircle (1 : ℚ)) where
  toFun c := c.comp t.ker.subtype
  map_zero' := AddMonoidHom.zero_comp _
  map_add' a b := AddMonoidHom.add_comp a b _

theorem restrictT_surjective : Function.Surjective (restrictT t) := fun c =>
  dual_surjective_of_injective (R := ℤ) (t.ker.subtype.toIntLinearMap) Subtype.val_injective c

theorem range_dualT_eq_ker_restrictT : (dualT t).range = (restrictT t).ker := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext x
    show d (t x.1) = 0
    rw [(AddMonoidHom.mem_ker).mp x.2, map_zero]
  · intro hc
    have hck : t.ker ≤ c.ker := fun x hx => by
      have := congrArg (fun f : t.ker →+ AddCircle (1 : ℚ) => f ⟨x, hx⟩) ((AddMonoidHom.mem_ker).mp hc)
      exact this
    let c₀ : A ⧸ t.ker →+ AddCircle (1 : ℚ) := QuotientAddGroup.lift t.ker c hck
    let e := QuotientAddGroup.quotientKerEquivRange t
    let c₁ : t.range →+ AddCircle (1 : ℚ) := c₀.comp e.symm.toAddMonoidHom
    obtain ⟨d, hd⟩ := dual_surjective_of_injective (R := ℤ) (t.range.subtype.toIntLinearMap)
      Subtype.val_injective c₁
    refine ⟨d, ?_⟩
    ext x
    have h1 : d (t x) = c₁ ⟨t x, AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ :=
      congrArg (fun f : t.range →+ AddCircle (1 : ℚ) => f ⟨t x, AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩) hd
    have h2 : e.symm ⟨t x, AddMonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ = (x : A ⧸ t.ker) := by
      rw [AddEquiv.symm_apply_eq]; rfl
    show d (t x) = c x
    rw [h1]
    show c₀ (e.symm ⟨t x, _⟩) = c x
    rw [h2]
    rfl

/-- **coker(t^dual) = (ker t)^dual**. -/
noncomputable def cokerDualEquiv :
    ((A →+ AddCircle (1 : ℚ)) ⧸ (dualT t).range) ≃+ (t.ker →+ AddCircle (1 : ℚ)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (range_dualT_eq_ker_restrictT t)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (restrictT_surjective t))

end Dual2


/-- if the character group of A is finite then A is finite (A embeds in its double dual). -/
theorem finite_of_finite_dual (A : Type) [AddCommGroup A] [Finite (A →+ QZ)] : Finite A := by
  haveI := finite_chars (A →+ QZ)
  let ev : A → ((A →+ QZ) →+ QZ) := fun x =>
    { toFun := fun c => c x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine Finite.of_injective ev ?_
  intro x y h
  have hc : ∀ c : CharacterModule A, c (x - y) = 0 := fun c => by
    have := congrArg (fun f : (A →+ QZ) →+ QZ => f c) h
    change c x = c y at this
    rw [map_sub, this, sub_self]
  exact sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply hc)

/-- **the duality transfer of the Euler characteristic**: if on the dual X = Hom(V, Q/Z) the dual map of t
satisfies #coker = #ker * c (both finite), then on V itself ker t and coker t are finite and
#ker t = #coker t * c. -/
theorem dual_euler_transfer {V : Type} [AddCommGroup V] (t : V →+ V)
    [hk : Finite (dualT t).ker] [hc : Finite ((V →+ QZ) ⧸ (dualT t).range)] {c : ℕ}
    (h : Nat.card ((V →+ QZ) ⧸ (dualT t).range) = Nat.card (dualT t).ker * c) :
    Finite t.ker ∧ Finite (V ⧸ t.range) ∧ Nat.card t.ker = Nat.card (V ⧸ t.range) * c := by
  have ekill : (dualT t).ker = killedChars t := by
    ext d; simp only [AddMonoidHom.mem_ker]; rfl
  let e1 : (dualT t).ker ≃+ (V ⧸ t.range →+ QZ) :=
    (AddEquiv.addSubgroupCongr ekill).trans (killedCharsEquiv t)
  let e2 := cokerDualEquiv t
  haveI : Finite (V ⧸ t.range →+ QZ) := Finite.of_equiv _ e1.toEquiv
  haveI : Finite (t.ker →+ QZ) := Finite.of_equiv _ e2.toEquiv
  haveI hq : Finite (V ⧸ t.range) := finite_of_finite_dual _
  haveI hkr : Finite t.ker := finite_of_finite_dual _
  refine ⟨hkr, hq, ?_⟩
  have c1 : Nat.card (dualT t).ker = Nat.card (V ⧸ t.range) := by
    rw [Nat.card_congr e1.toEquiv, card_chars]
  have c2 : Nat.card ((V →+ QZ) ⧸ (dualT t).range) = Nat.card t.ker := by
    rw [Nat.card_congr e2.toEquiv, card_chars]
  rw [← c2, h, c1]



section SelKato
variable {p : ℕ} [Fact p.Prime]

/-- the duality card identities: #ker t = #coker(t^dual) and #coker t = #ker(t^dual). -/
theorem dual_cards {V : Type} [AddCommGroup V] (t : V →+ V)
    [Finite (dualT t).ker] [Finite ((V →+ QZ) ⧸ (dualT t).range)] :
    Nat.card t.ker = Nat.card ((V →+ QZ) ⧸ (dualT t).range) ∧
      Nat.card (V ⧸ t.range) = Nat.card (dualT t).ker := by
  have ekill : (dualT t).ker = killedChars t := by ext d; simp only [AddMonoidHom.mem_ker]; rfl
  let e1 : (dualT t).ker ≃+ (V ⧸ t.range →+ QZ) := (AddEquiv.addSubgroupCongr ekill).trans (killedCharsEquiv t)
  let e2 := cokerDualEquiv t
  haveI : Finite (V ⧸ t.range →+ QZ) := Finite.of_equiv _ e1.toEquiv
  haveI : Finite (t.ker →+ QZ) := Finite.of_equiv _ e2.toEquiv
  haveI : Finite (V ⧸ t.range) := finite_of_finite_dual _
  haveI : Finite t.ker := finite_of_finite_dual _
  exact ⟨by rw [Nat.card_congr e2.toEquiv, card_chars], by rw [Nat.card_congr e1.toEquiv, card_chars]⟩

/-- **the conditional Kato-direction bound on the Selmer side**: let V be a Lambda-module (Sel_{p^infty}
(E/Q_infty)) with every element killed by a power of m = (p, T) and V[m] finite; suppose its dual X is
killed by some a != 0 with T not dividing a (X torsion: Kato) and every pi^ord_pi(X) divides L with
L(0) != 0 (char(X) | L: Kato's divisibility). Then #ker(T on V) <= #coker(T on V) * p^v_p(L(0)), i.e.
#Sel^Gamma <= #Sel_Gamma * p^v_p(L_p(E,0)). -/
theorem sel_kato_bound {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0) (L : PowerSeries ℤ_[p])
    (hL0 : PowerSeries.constantCoeff L ≠ 0)
    (hL : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π →
      π ^ ordPi π hπ (CharacterModule V) ∣ L) :
    Nat.card (LinearMap.ker (tZ (p := p) V)) ≤
      Nat.card (V ⧸ LinearMap.range (tZ (p := p) V)) * p ^ (PowerSeries.constantCoeff L).valuation := by
  haveI := dual_finite_of_finite_socle hV
  have hX := euler_bound_of_char_dvd a ha hXa (CharacterModule V) hk L hL0 hL
  obtain ⟨fk, fc⟩ := finite_tZ_of_kill (Y := CharacterModule V) ha hXa hk
  let t : V →+ V := (tZ (p := p) V).toAddMonoidHom
  have hker : (dualT t).ker = (LinearMap.ker (tZ (p := p) (CharacterModule V))).toAddSubgroup := by
    ext c; rfl
  have hrange : (dualT t).range = (LinearMap.range (tZ (p := p) (CharacterModule V))).toAddSubgroup := by
    ext c; rfl
  haveI : Finite (dualT t).ker := by rw [hker]; exact fk
  haveI : Finite ((V →+ QZ) ⧸ (dualT t).range) := by rw [hrange]; exact fc
  obtain ⟨c1, c2⟩ := dual_cards t
  have e1 : Nat.card (LinearMap.ker (tZ (p := p) V)) = Nat.card ((V →+ QZ) ⧸ (dualT t).range) := c1
  have e2 : Nat.card (V ⧸ LinearMap.range (tZ (p := p) V)) = Nat.card (dualT t).ker := c2
  rw [e1, e2, hker, hrange]
  exact hX

end SelKato


section SelSU
variable {p : ℕ} [Fact p.Prime]

/-- **the conditional Skinner-Urban-direction bound on the Selmer side**: under the same hypotheses on V
and X as sel_kato_bound, if L divides char(X) (L divides every element that all pi^ord_pi(X) divide), then
#coker(T on V) * p^v_p(L(0)) <= #ker(T on V), i.e. #Sel_Gamma * p^v_p(L_p(E,0)) <= #Sel^Gamma. -/
theorem sel_su_bound {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0) (L : PowerSeries ℤ_[p])
    (hL : ∀ h : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π),
      π ^ ordPi π hπ (CharacterModule V) ∣ h) → L ∣ h) :
    Nat.card (V ⧸ LinearMap.range (tZ (p := p) V)) * p ^ (PowerSeries.constantCoeff L).valuation ≤
      Nat.card (LinearMap.ker (tZ (p := p) V)) := by
  haveI := dual_finite_of_finite_socle hV
  have hX := euler_bound_of_dvd_char a ha hXa (CharacterModule V) hk L hL
  obtain ⟨fk, fc⟩ := finite_tZ_of_kill (Y := CharacterModule V) ha hXa hk
  let t : V →+ V := (tZ (p := p) V).toAddMonoidHom
  have hker : (dualT t).ker = (LinearMap.ker (tZ (p := p) (CharacterModule V))).toAddSubgroup := by
    ext c; rfl
  have hrange : (dualT t).range = (LinearMap.range (tZ (p := p) (CharacterModule V))).toAddSubgroup := by
    ext c; rfl
  haveI : Finite (dualT t).ker := by rw [hker]; exact fk
  haveI : Finite ((V →+ QZ) ⧸ (dualT t).range) := by rw [hrange]; exact fc
  obtain ⟨c1, c2⟩ := dual_cards t
  have e1 : Nat.card (LinearMap.ker (tZ (p := p) V)) = Nat.card ((V →+ QZ) ⧸ (dualT t).range) := c1
  have e2 : Nat.card (V ⧸ LinearMap.range (tZ (p := p) V)) = Nat.card (dualT t).ker := c2
  rw [e1, e2, hker, hrange]
  exact hX

/-- **both divisibilities (the main conjecture) give the exact Euler characteristic on the Selmer side**:
#Sel^Gamma = #Sel_Gamma * p^v_p(L(0)). -/
theorem sel_main_conjecture_euler {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0) (L : PowerSeries ℤ_[p])
    (hL0 : PowerSeries.constantCoeff L ≠ 0)
    (hKato : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π →
      π ^ ordPi π hπ (CharacterModule V) ∣ L)
    (hSU : ∀ h : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π),
      π ^ ordPi π hπ (CharacterModule V) ∣ h) → L ∣ h) :
    Nat.card (LinearMap.ker (tZ (p := p) V)) =
      Nat.card (V ⧸ LinearMap.range (tZ (p := p) V)) * p ^ (PowerSeries.constantCoeff L).valuation :=
  le_antisymm (sel_kato_bound hV ha hXa hk L hL0 hKato) (sel_su_bound hV ha hXa hk L hSU)

end SelSU


section PPart
variable {p : ℕ} [Fact p.Prime]

/-- **the conditional p-part of the BSD formula at rank 0 (algebraic form)**: let A = Sel_{p^infty}(E/Q)
(= Sha(E/Q)[p^infty] at rank 0) map to Sel(E/Q_infty)^Gamma = ker(T on V) by the control map s, and suppose
Sel(E/Q_infty)_Gamma = 0. Under Kato's and Skinner-Urban's divisibilities (sel_main_conjecture_euler),
#A * #coker(s) = p^v_p(L_p(E,0)) * #ker(s). -/
theorem p_part_formula {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0) (L : PowerSeries ℤ_[p])
    (hL0 : PowerSeries.constantCoeff L ≠ 0)
    (hKato : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π →
      π ^ ordPi π hπ (CharacterModule V) ∣ L)
    (hSU : ∀ h : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π),
      π ^ ordPi π hπ (CharacterModule V) ∣ h) → L ∣ h)
    (hcoinv : Nat.card (V ⧸ LinearMap.range (tZ (p := p) V)) = 1)
    (A : Type) [AddCommGroup A] [Finite A] (s : A →+ LinearMap.ker (tZ (p := p) V)) :
    Nat.card A * Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range) =
      p ^ (PowerSeries.constantCoeff L).valuation * Nat.card s.ker := by
  have h := sel_main_conjecture_euler hV ha hXa hk L hL0 hKato hSU
  rw [hcoinv, one_mul] at h
  have h1 : Nat.card A = Nat.card s.ker * Nat.card s.range := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup s.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange s).toEquiv, mul_comm]
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup s.range
  calc Nat.card A * Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range)
      = Nat.card s.ker * (Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range) * Nat.card s.range) := by
        rw [h1]; ring
    _ = Nat.card s.ker * Nat.card (LinearMap.ker (tZ (p := p) V)) := by rw [h2]
    _ = p ^ (PowerSeries.constantCoeff L).valuation * Nat.card s.ker := by rw [h]; ring

end PPart


section Greenberg
variable {p : ℕ} [Fact p.Prime]

/-- **no finite submodule forces trivial coinvariants**: if X = V^dual has no nonzero finite Lambda-submodule
(Greenberg), then V_Gamma = coker(T on V) is trivial: it is dual to X[T], a finite Lambda-submodule. -/
theorem coinv_trivial_of_no_finite {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0)
    (hnofin : ∀ N : Submodule (PowerSeries ℤ_[p]) (CharacterModule V), Finite N → N = ⊥) :
    Nat.card (V ⧸ LinearMap.range (tZ (p := p) V)) = 1 := by
  haveI := dual_finite_of_finite_socle hV
  obtain ⟨fk, fc⟩ := finite_tZ_of_kill (Y := CharacterModule V) ha hXa hk
  let K : Submodule (PowerSeries ℤ_[p]) (CharacterModule V) :=
    LinearMap.ker (LinearMap.lsmul (PowerSeries ℤ_[p]) (CharacterModule V) PowerSeries.X)
  have toT : ∀ x : K, x.1 ∈ LinearMap.ker (tZ (p := p) (CharacterModule V)) := by
    intro x
    have := x.2
    rw [LinearMap.mem_ker] at this ⊢
    exact this
  have hK : Finite K :=
    Finite.of_injective (fun x : K => (⟨x.1, toT x⟩ : LinearMap.ker (tZ (p := p) (CharacterModule V))))
      fun x y h => Subtype.ext (congrArg Subtype.val h)
  have hK0 := hnofin K hK
  have hzero : ∀ y : LinearMap.ker (tZ (p := p) (CharacterModule V)), y = 0 := by
    intro y
    have hy : y.1 ∈ K := by
      have := y.2
      rw [LinearMap.mem_ker] at this ⊢
      exact this
    rw [hK0] at hy
    exact Subtype.ext ((Submodule.mem_bot _).mp hy)
  have hker1 : Nat.card (LinearMap.ker (tZ (p := p) (CharacterModule V))) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => by rw [hzero x, hzero y]⟩, ⟨0⟩⟩
  let t : V →+ V := (tZ (p := p) V).toAddMonoidHom
  have hker : (dualT t).ker = (LinearMap.ker (tZ (p := p) (CharacterModule V))).toAddSubgroup := by
    ext c; rfl
  have hrange : (dualT t).range = (LinearMap.range (tZ (p := p) (CharacterModule V))).toAddSubgroup := by
    ext c; rfl
  haveI : Finite (dualT t).ker := by rw [hker]; exact fk
  haveI : Finite ((V →+ QZ) ⧸ (dualT t).range) := by rw [hrange]; exact fc
  obtain ⟨_, c2⟩ := dual_cards t
  have e2 : Nat.card (V ⧸ LinearMap.range (tZ (p := p) V)) = Nat.card (dualT t).ker := c2
  rw [e2, hker]
  exact hker1

/-- **the conditional rank-0 p-part with Greenberg's hypothesis in place of V_Gamma = 0**. -/
theorem p_part_formula_greenberg {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0) (L : PowerSeries ℤ_[p])
    (hL0 : PowerSeries.constantCoeff L ≠ 0)
    (hKato : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π →
      π ^ ordPi π hπ (CharacterModule V) ∣ L)
    (hSU : ∀ h : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π),
      π ^ ordPi π hπ (CharacterModule V) ∣ h) → L ∣ h)
    (hnofin : ∀ N : Submodule (PowerSeries ℤ_[p]) (CharacterModule V), Finite N → N = ⊥)
    (A : Type) [AddCommGroup A] [Finite A] (s : A →+ LinearMap.ker (tZ (p := p) V)) :
    Nat.card A * Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range) =
      p ^ (PowerSeries.constantCoeff L).valuation * Nat.card s.ker :=
  p_part_formula hV ha hXa hk L hL0 hKato hSU (coinv_trivial_of_no_finite hV ha hXa hk hnofin) A s

end Greenberg



/-! H^1 of a cyclic (procyclic) group: a crossed homomorphism on the powers of a generator gamma is
determined by its value at gamma, and it is a coboundary there as soon as f gamma = gamma b - b. So
H^1(<gamma>, B) embeds in B/(gamma - 1)B - the computation Mazur's control theorem uses for
Gamma = Gal(K_infty/K) = Z_p. -/

section Cyclic
variable {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B]

theorem crossed_at_one (d : G → B) (hd : ∀ g h, d (g * h) = d g + g • d h) : d 1 = 0 := by
  simpa using hd 1 1

/-- a crossed homomorphism vanishing at gamma vanishes on every power of gamma. -/
theorem crossed_zpow_zero (d : G → B) (hd : ∀ g h, d (g * h) = d g + g • d h) (γ : G)
    (h0 : d γ = 0) (n : ℤ) : d (γ ^ n) = 0 := by
  have d1 := crossed_at_one d hd
  have dinv : d γ⁻¹ = 0 := by
    have h := hd γ γ⁻¹
    rw [mul_inv_cancel, d1, h0, zero_add] at h
    exact (smul_eq_zero_iff_eq γ).mp h.symm
  induction n using Int.induction_on with
  | zero => simpa using d1
  | succ k ih => rw [zpow_add_one, hd, ih, h0, smul_zero, add_zero]
  | pred k ih => rw [zpow_sub_one, hd, ih, dinv, smul_zero, add_zero]

/-- **two crossed homomorphisms agreeing at gamma agree on all powers of gamma.** -/
theorem crossed_eq_of_gen (f f' : G → B) (hf : ∀ g h, f (g * h) = f g + g • f h)
    (hf' : ∀ g h, f' (g * h) = f' g + g • f' h) (γ : G) (he : f γ = f' γ) (n : ℤ) :
    f (γ ^ n) = f' (γ ^ n) := by
  have hd : ∀ g h, (fun x => f x - f' x) (g * h) =
      (fun x => f x - f' x) g + g • (fun x => f x - f' x) h := by
    intro g h; simp only [hf, hf', smul_sub]; abel
  exact sub_eq_zero.mp (crossed_zpow_zero (fun x => f x - f' x) hd γ (sub_eq_zero.mpr he) n)

/-- **the coboundary criterion on a cyclic group**: if f gamma = gamma b - b then f is the coboundary
of b on every power of gamma; so H^1(<gamma>, B) injects into B/(gamma - 1)B via f |-> f gamma. -/
theorem crossed_coboundary_of_gen (f : G → B) (hf : ∀ g h, f (g * h) = f g + g • f h) (γ : G) (b : B)
    (hb : f γ = γ • b - b) (n : ℤ) : f (γ ^ n) = γ ^ n • b - b := by
  have hc : ∀ g h, (fun x : G => x • b - b) (g * h) =
      (fun x : G => x • b - b) g + g • (fun x : G => x • b - b) h := by
    intro g h; simp only [mul_smul, smul_sub]; abel
  exact crossed_eq_of_gen f (fun x => x • b - b) hf hc γ hb n


/-- **procyclic H^1**: on a topological group with a topological generator gamma (its powers dense,
e.g. Gamma = Z_p), two continuous crossed homomorphisms into a Hausdorff module agreeing at gamma are
equal everywhere. -/
theorem crossed_eq_of_topgen [TopologicalSpace G] [TopologicalSpace B] [T2Space B]
    (f f' : G → B) (hf : ∀ g h, f (g * h) = f g + g • f h)
    (hf' : ∀ g h, f' (g * h) = f' g + g • f' h) (cf : Continuous f) (cf' : Continuous f') (γ : G)
    (hγ : Dense (Subgroup.zpowers γ : Set G)) (he : f γ = f' γ) : f = f' := by
  refine Continuous.ext_on hγ cf cf' ?_
  intro x hx
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact crossed_eq_of_gen f f' hf hf' γ he n

/-- **the procyclic coboundary criterion**: a continuous crossed hom on Gamma with f gamma = gamma b - b
is the coboundary of b on all of Gamma; so H^1_cont(Gamma, B) injects into B/(gamma - 1)B. -/
theorem crossed_coboundary_of_topgen [TopologicalSpace G] [TopologicalSpace B] [T2Space B]
    (f : G → B) (hf : ∀ g h, f (g * h) = f g + g • f h) (cf : Continuous f) (γ : G)
    (hγ : Dense (Subgroup.zpowers γ : Set G)) (b : B) (hcb : Continuous fun x : G => x • b - b)
    (hb : f γ = γ • b - b) : ∀ x, f x = x • b - b := by
  have hc : ∀ g h, (fun x : G => x • b - b) (g * h) =
      (fun x : G => x • b - b) g + g • (fun x : G => x • b - b) h := by
    intro g h; simp only [mul_smul, smul_sub]; abel
  intro x
  exact congrFun (crossed_eq_of_topgen f (fun x => x • b - b) hf hc cf hcb γ hγ hb) x

end Cyclic




/-! For an endomorphism of a finite abelian group, the cokernel and kernel have the same size. With
phi = gamma - 1 on a finite Gamma-module B: #B/(gamma-1)B = #B^gamma, so with the procyclic injection
(I62) #H^1_cont(Gamma, B) <= #B^Gamma - the size bound in Mazur's control theorem. -/

theorem coker_card_eq_ker_card {B : Type*} [AddCommGroup B] [Finite B] (φ : B →+ B) :
    Nat.card (B ⧸ φ.range) = Nat.card φ.ker := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have h3 : Nat.card (B ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  rw [h3] at h2
  have e : Nat.card (B ⧸ φ.range) * Nat.card φ.range = Nat.card φ.ker * Nat.card φ.range := by
    rw [← h1, h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos e

/-- gamma - 1 as an additive endomorphism of a G-module. -/
def gammaMinusOne {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B] (γ : G) : B →+ B :=
  AddMonoidHom.mk' (fun b => γ • b - b) (by intro x y; simp only [smul_add]; abel)

theorem mem_ker_gammaMinusOne {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B]
    (γ : G) (b : B) : b ∈ (gammaMinusOne (B := B) γ).ker ↔ γ • b = b := by
  simp [gammaMinusOne, AddMonoidHom.mem_ker, sub_eq_zero]

/-- **#B/(gamma-1)B = #B^gamma for a finite module B.** -/
theorem coinvariants_card_eq_invariants {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B]
    [Finite B] (γ : G) :
    Nat.card (B ⧸ (gammaMinusOne (B := B) γ).range) = Nat.card {b : B // γ • b = b} := by
  rw [coker_card_eq_ker_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun b => mem_ker_gammaMinusOne γ b))



section ControlKer

/-- **#H^1_cont(Gamma, B) <= #B^Gamma for procyclic Gamma and finite B**: any family S of continuous crossed
homomorphisms, pairwise non-cohomologous, has at most #B^gamma members (f -> class of f(gamma) in
B/(gamma-1)B is injective by crossed_coboundary_of_topgen; #B/(gamma-1)B = #B^gamma). -/
theorem H1_card_le {G B : Type*} [Group G] [AddCommGroup B] [DistribMulAction G B] [Finite B]
    [TopologicalSpace G] [TopologicalSpace B] [T2Space B] [IsTopologicalAddGroup B]
    (γ : G) (hγ : Dense (Subgroup.zpowers γ : Set G))
    (hcb : ∀ b : B, Continuous fun x : G => x • b - b)
    (S : Set (G → B)) (hS : ∀ f ∈ S, (∀ g h, f (g * h) = f g + g • f h) ∧ Continuous f)
    (hdist : ∀ f ∈ S, ∀ f' ∈ S, (∃ b : B, ∀ x, f x - f' x = x • b - b) → f = f') :
    Nat.card S ≤ Nat.card {b : B // γ • b = b} := by
  rw [← coinvariants_card_eq_invariants (B := B) γ]
  refine Nat.card_le_card_of_injective
    (fun f : S => (QuotientAddGroup.mk (f.1 γ) : B ⧸ (gammaMinusOne (B := B) γ).range)) ?_
  rintro ⟨f, hf⟩ ⟨f', hf'⟩ h
  simp only at h
  rw [QuotientAddGroup.eq_iff_sub_mem] at h
  obtain ⟨b, hb⟩ := h
  have hb' : f γ - f' γ = γ • b - b := hb.symm
  obtain ⟨cf, kf⟩ := hS f hf
  obtain ⟨cf', kf'⟩ := hS f' hf'
  have hd : ∀ g h, (fun x => f x - f' x) (g * h) = (fun x => f x - f' x) g + g • (fun x => f x - f' x) h := by
    intro g h; simp only [cf, cf', smul_sub]; abel
  have := crossed_coboundary_of_topgen (fun x => f x - f' x) hd (kf.sub kf') γ hγ b (hcb b) hb'
  exact Subtype.ext (hdist f hf f' hf' ⟨b, this⟩)

end ControlKer

section ShaUpper
variable {p : ℕ} [Fact p.Prime]

/-- **the conditional rank-0 Sha upper bound (p-part)**: if the control kernel is at most #E(Q_infty)[p^infty]^Gamma
(H1_card_le via inflation-restriction), then #Sha[p^infty] * #coker(control) <= p^v_p(L_p(E,0)) * #E(Q)[p^infty]. -/
theorem sha_p_upper {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0) (L : PowerSeries ℤ_[p])
    (hL0 : PowerSeries.constantCoeff L ≠ 0)
    (hKato : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π →
      π ^ ordPi π hπ (CharacterModule V) ∣ L)
    (hSU : ∀ h : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π),
      π ^ ordPi π hπ (CharacterModule V) ∣ h) → L ∣ h)
    (hnofin : ∀ N : Submodule (PowerSeries ℤ_[p]) (CharacterModule V), Finite N → N = ⊥)
    (A : Type) [AddCommGroup A] [Finite A] (s : A →+ LinearMap.ker (tZ (p := p) V))
    (tors : ℕ) (hks : Nat.card s.ker ≤ tors) :
    Nat.card A * Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range) ≤
      p ^ (PowerSeries.constantCoeff L).valuation * tors := by
  rw [p_part_formula_greenberg hV ha hXa hk L hL0 hKato hSU hnofin A s]
  exact Nat.mul_le_mul_left _ hks

end ShaUpper


section ShaLower
variable {p : ℕ} [Fact p.Prime]

/-- **the conditional rank-0 Sha lower bound (p-part)**: with the control cokernel bounded by the local term C,
p^v_p(L_p(E,0)) <= #Sha[p^infty] * C (the control kernel has at least one element). -/
theorem sha_p_lower {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0) (L : PowerSeries ℤ_[p])
    (hL0 : PowerSeries.constantCoeff L ≠ 0)
    (hKato : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π →
      π ^ ordPi π hπ (CharacterModule V) ∣ L)
    (hSU : ∀ h : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π),
      π ^ ordPi π hπ (CharacterModule V) ∣ h) → L ∣ h)
    (hnofin : ∀ N : Submodule (PowerSeries ℤ_[p]) (CharacterModule V), Finite N → N = ⊥)
    (A : Type) [AddCommGroup A] [Finite A] (s : A →+ LinearMap.ker (tZ (p := p) V))
    (C : ℕ) (hC : Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range) ≤ C) :
    p ^ (PowerSeries.constantCoeff L).valuation ≤ Nat.card A * C := by
  have h := p_part_formula_greenberg hV ha hXa hk L hL0 hKato hSU hnofin A s
  have hk1 : 1 ≤ Nat.card s.ker := Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := s.ker)).ne'
  calc p ^ (PowerSeries.constantCoeff L).valuation
      ≤ p ^ (PowerSeries.constantCoeff L).valuation * Nat.card s.ker := Nat.le_mul_of_pos_right _ hk1
    _ = Nat.card A * Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range) := h.symm
    _ ≤ Nat.card A * C := Nat.mul_le_mul_left _ hC

end ShaLower


section PVal
variable {p : ℕ} [Fact p.Prime]

/-- **the conditional rank-0 p-part as a valuation identity**:
v_p(#Sha[p^infty]) + v_p(#coker control) = v_p(L_p(E,0)) + v_p(#ker control). -/
theorem p_part_valuation {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0) (L : PowerSeries ℤ_[p])
    (hL0 : PowerSeries.constantCoeff L ≠ 0)
    (hKato : ∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π →
      π ^ ordPi π hπ (CharacterModule V) ∣ L)
    (hSU : ∀ h : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π),
      π ^ ordPi π hπ (CharacterModule V) ∣ h) → L ∣ h)
    (hnofin : ∀ N : Submodule (PowerSeries ℤ_[p]) (CharacterModule V), Finite N → N = ⊥)
    (A : Type) [AddCommGroup A] [Finite A] (s : A →+ LinearMap.ker (tZ (p := p) V)) :
    padicValNat p (Nat.card A) + padicValNat p (Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range)) =
      (PowerSeries.constantCoeff L).valuation + padicValNat p (Nat.card s.ker) := by
  have h := p_part_formula_greenberg hV ha hXa hk L hL0 hKato hSU hnofin A s
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hks : Nat.card s.ker ≠ 0 := (Nat.card_pos (α := s.ker)).ne'
  have hA : Nat.card A ≠ 0 := (Nat.card_pos (α := A)).ne'
  have hrhs : p ^ (PowerSeries.constantCoeff L).valuation * Nat.card s.ker ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp0) hks
  have hQ : Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact hrhs h.symm
  have := congrArg (padicValNat p) h
  rw [padicValNat.mul hA hQ, padicValNat.mul (pow_ne_zero _ hp0) hks, padicValNat.prime_pow] at this
  exact this

end PVal

section Pack
variable {p : ℕ} [Fact p.Prime]
open PowerSeries
/-- omega_n = (1+T)^(p^n) - 1 in Lambda. -/
noncomputable def omegaN (n : ℕ) : PowerSeries ℤ_[p] :=
  (((Polynomial.X + 1) ^ (p ^ n) - 1 : Polynomial ℤ_[p]) : PowerSeries ℤ_[p])

/-- **omega_n lies in (p, T)^(n+1)** (Kummer: p^(n+1-k) divides C(p^n, k) for 1 <= k <= n). -/
theorem omegaN_mem (n : ℕ) : omegaN (p := p) n ∈ mLam p ^ (n + 1) := by
  have hp : p.Prime := Fact.out
  rw [mLam_pow_eq]
  intro k hk
  simp only [omegaN, Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_X_add_one_pow,
    Polynomial.coeff_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [if_neg hk0.ne', sub_zero]
    have hkp : k ≤ p ^ n := le_trans (Nat.le_of_lt_succ hk) (Nat.lt_pow_self hp.one_lt).le
    have he := hp.emultiplicity_choose_prime_pow hkp hk0.ne'
    have hm : multiplicity p k < k :=
      lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.le_of_dvd hk0 (pow_multiplicity_dvd p k))
    have natdiv : p ^ (n + 1 - k) ∣ (p ^ n).choose k := by
      apply pow_dvd_of_le_emultiplicity
      rw [he]
      exact_mod_cast (by omega : n + 1 - k ≤ n - multiplicity p k)
    have := Nat.cast_dvd_cast (α := ℤ_[p]) natdiv
    push_cast at this
    exact this

/-- **packing a compatible system into Lambda**: theta_(n+1) = theta_n mod omega_n gives L in Lambda with
L = theta_n mod (p,T)^n for every n (Lambda complete, I136). -/
theorem compatible_limit (θ : ℕ → PowerSeries ℤ_[p])
    (hθ : ∀ n, θ (n + 1) - θ n ∈ Ideal.span {omegaN (p := p) n}) :
    ∃ L : PowerSeries ℤ_[p], ∀ n, L - θ n ∈ mLam p ^ n := by
  have hstep : ∀ n, θ (n + 1) - θ n ∈ mLam p ^ (n + 1) := fun n =>
    (Ideal.span_singleton_le_iff_mem _).mpr (omegaN_mem n) (hθ n)
  have hcauchy : ∀ m n, m ≤ n → θ n - θ m ∈ mLam p ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have e : θ (n + 1) - θ m = (θ (n + 1) - θ n) + (θ n - θ m) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) (hstep n)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec lambda_isPrecomplete (f := θ) (fun {m n} hmn => by
    rw [SModEq.sub_mem]
    apply smul_top_of_ideal
    have h := (mLam p ^ m).neg_mem (hcauchy m n hmn)
    rwa [neg_sub] at h)
  refine ⟨L, fun n => ?_⟩
  have h1 := hL n
  rw [SModEq.sub_mem] at h1
  have h2 := ideal_of_smul_top h1
  first
    | exact h2
    | (have h3 := (mLam p ^ n).neg_mem h2; rwa [neg_sub] at h3)

/-- **the constant coefficient of the limit**: if every theta_n has constant coefficient c (the trivial
character value, I147 mtt_theta_trivial), so does L: L_p(0) = c. -/
theorem limit_constCoeff (θ : ℕ → PowerSeries ℤ_[p]) (c : ℤ_[p])
    (hc : ∀ n, constantCoeff (θ n) = c) (L : PowerSeries ℤ_[p]) (hL : ∀ n, L - θ n ∈ mLam p ^ n) :
    constantCoeff L = c := by
  refine sub_eq_zero.mp (padic_eq_zero_of_dvd_all fun m => ?_)
  have h := hL (m + 1)
  rw [mLam_pow_eq] at h
  have h0 := h 0 (Nat.succ_pos m)
  rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hc,
    Nat.sub_zero] at h0
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) h0

/-- **the p-adic L-function packed from its Mazur-Tate elements**: a compatible system with a common
trivial-character value c has a limit L in Lambda with L(0) = c. -/
theorem Lp_of_compatible (θ : ℕ → PowerSeries ℤ_[p])
    (hθ : ∀ n, θ (n + 1) - θ n ∈ Ideal.span {omegaN (p := p) n}) (c : ℤ_[p])
    (hc : ∀ n, constantCoeff (θ n) = c) :
    ∃ L : PowerSeries ℤ_[p], (∀ n, L - θ n ∈ mLam p ^ n) ∧ constantCoeff L = c := by
  obtain ⟨L, hL⟩ := compatible_limit θ hθ
  exact ⟨L, hL, limit_constCoeff θ c hc L hL⟩

end Pack

section EndToEnd
variable {p : ℕ} [Fact p.Prime]

/-- **end to end, rank 0, one prime**: let theta_n in Lambda be the Mazur-Tate elements, compatible mod omega_n,
with common trivial-character value c (= (1 - 1/alpha)^2 lam(0), I147). Then the p-adic L-function L_p in Lambda
exists with L_p(0) = c, and if Kato's and Skinner-Urban's divisibilities hold for it (with Greenberg's
condition), v_p(#Sha[p^infty]) + v_p(#coker control) = v_p(c) + v_p(#ker control). -/
theorem end_to_end_p_part {V : Type} [AddCommGroup V] [Module (PowerSeries ℤ_[p]) V]
    (hV : ∀ v : V, ∃ n : ℕ, ∀ a ∈ mLam p ^ n, a • v = 0)
    [Finite (Submodule.torsionBySet (PowerSeries ℤ_[p]) V (mLam p : Set (PowerSeries ℤ_[p])))]
    {a : PowerSeries ℤ_[p]} (ha : a ≠ 0) (hXa : ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ a)
    (hk : ∀ c : CharacterModule V, a • c = 0)
    (θ : ℕ → PowerSeries ℤ_[p]) (hθ : ∀ n, θ (n + 1) - θ n ∈ Ideal.span {omegaN (p := p) n})
    (c : ℤ_[p]) (hc0 : c ≠ 0) (hc : ∀ n, PowerSeries.constantCoeff (θ n) = c)
    (hMC : ∀ L : PowerSeries ℤ_[p], (∀ n, L - θ n ∈ mLam p ^ n) →
      (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π), ¬ (PowerSeries.X : PowerSeries ℤ_[p]) ∣ π →
        π ^ ordPi π hπ (CharacterModule V) ∣ L) ∧
      (∀ h : PowerSeries ℤ_[p], (∀ (π : PowerSeries ℤ_[p]) (hπ : Prime π),
        π ^ ordPi π hπ (CharacterModule V) ∣ h) → L ∣ h))
    (hnofin : ∀ N : Submodule (PowerSeries ℤ_[p]) (CharacterModule V), Finite N → N = ⊥)
    (A : Type) [AddCommGroup A] [Finite A] (s : A →+ LinearMap.ker (tZ (p := p) V)) :
    padicValNat p (Nat.card A) + padicValNat p (Nat.card (LinearMap.ker (tZ (p := p) V) ⧸ s.range)) =
      c.valuation + padicValNat p (Nat.card s.ker) := by
  obtain ⟨L, hL, hL0⟩ := Lp_of_compatible θ hθ c hc
  obtain ⟨hKato, hSU⟩ := hMC L hL
  have h := p_part_valuation hV ha hXa hk L (by rw [hL0]; exact hc0) hKato hSU hnofin A s
  rwa [hL0] at h

end EndToEnd

#print axioms Lp_of_compatible
#print axioms end_to_end_p_part
