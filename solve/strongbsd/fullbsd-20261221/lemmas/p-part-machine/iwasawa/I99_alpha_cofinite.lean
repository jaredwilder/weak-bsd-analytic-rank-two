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

#print axioms localized_generated
#print axioms quotient_alpha_finite
