import FormalConjectures.Millennium.BSD
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.MordellWeil

/-!
# The strong-BSD tower: every piece the 12-11 session closed, as its own theorem

Each declaration below is stated alone and proved with no named hole, so the kernel's
`#print axioms` line for it is the receipt. Proof text is lifted from FROZEN2_fullBSD_Q.lean
(fires fz66-fz82), where these steps sat inside the open whole proof.

Inventor: Jared Wilder. Mordell–Weil over number fields: Michael Stoll's formal port.
-/

open WeierstrassCurve HasseWeil

namespace FullBSDTower

/-! ## T1. A sorry-free strong-BSD target -/

instance mordellWeilProved {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)
    [E.IsElliptic] : Module.Finite ℤ E.Point :=
  Module.Finite.iff_addGroup_fg.mpr Affine.fg_point_of_numberField

namespace NumberField

variable {K : Type*} [Field K] [_root_.NumberField K] [DecidableEq K] (E : Affine K)

noncomputable def bsdQuotient [E.IsElliptic] : ℝ :=
  E.period * Affine.Point.regulator E * Nat.card E.tateShafarevich *
      E.toProjective.tamagawaProduct /
      (|(_root_.NumberField.discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

def StrongBSD [E.IsElliptic] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

end NumberField

/-! ## T2. The residue field of every p-adic completion of ℚ is finite of prime-power size -/

theorem residueField_finite (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    Finite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) := by
  have hhom : ∃ q : ℕ, ∃ _ : Fact q.Prime,
      Nonempty (Valued.integer (P.adicCompletion ℚ) ≃ₜ ℤ_[q]) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv P : ℕ), ⟨(Rat.HeightOneSpectrum.primesEquiv P).2⟩,
      ⟨(Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv P).toHomeomorph⟩⟩
  obtain ⟨q, hq, ⟨φ⟩⟩ := hhom
  have hcpt : CompactSpace (Valued.integer (P.adicCompletion ℚ)) := φ.symm.compactSpace
  exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mp
    hcpt).2.2

theorem residueField_card_isPrimePow
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    IsPrimePow (Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))) := by
  haveI := residueField_finite P
  haveI := Fintype.ofFinite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card _

/-! ## T3. Local Euler factors and the global L-function are multiplicative; a₁ = 1 -/

theorem localEulerFactor_isMultiplicative (W : WeierstrassCurve ℚ)
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    (W.baseChange (P.adicCompletion ℚ)).localEulerFactor (P.adicCompletionIntegers ℚ)
      |>.IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
  · exact residueField_card_isPrimePow P
  · unfold WeierstrassCurve.localPowerSeries
    rw [PowerSeries.constantCoeff_invOfUnit]
    simp

theorem LFunction_isMultiplicative (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ (localEulerFactor_isMultiplicative W)

theorem LFunction_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 :=
  (LFunction_isMultiplicative W).map_one

/-! ## T4. The twisted coefficients aₙ n⁻ᶻ form a multiplicative arithmetic function -/

theorem twisted_isMultiplicative (W : WeierstrassCurve ℚ) (z : ℂ) :
    ArithmeticFunction.IsMultiplicative
      (⟨fun n => LSeries.term ((↑) ∘ W.LFunction) z n, by simp⟩ : ArithmeticFunction ℂ) := by
  have ha := LFunction_isMultiplicative W
  have hmul : ((↑) ∘ W.LFunction : ℕ → ℂ) 1 = 1 := by simp [LFunction_one W]
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · show LSeries.term ((↑) ∘ W.LFunction) z 1 = 1
    rw [LSeries.term_of_ne_zero one_ne_zero, hmul]
    simp
  · show LSeries.term ((↑) ∘ W.LFunction) z (m * n) =
      LSeries.term ((↑) ∘ W.LFunction) z m * LSeries.term ((↑) ∘ W.LFunction) z n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero hm.ne' hn.ne'),
      LSeries.term_of_ne_zero hm.ne', LSeries.term_of_ne_zero hn.ne', div_mul_div_comm,
      ← Complex.natCast_mul_natCast_cpow]
    simp only [Function.comp_apply, ha.map_mul_of_coprime hmn, Int.cast_mul, Nat.cast_mul]

/-! ## T5. |aₚ| ≤ q for the local X-coefficient at every prime (q = residue field size)

Good reduction: aₚ = q + 1 - #Ẽ(𝔽_q) with 1 ≤ #Ẽ(𝔽_q) ≤ 2q + 1 (point at infinity, and at most
two y over each x since the equation is a monic quadratic in y). Bad reduction: aₚ ∈ {1, -1, 0}. -/

theorem coeff_one_inv (φ : PowerSeries ℤ) :
    PowerSeries.coeff 1 (PowerSeries.invOfUnit φ 1) = - PowerSeries.coeff 1 φ := by
  rw [PowerSeries.coeff_invOfUnit]
  simp [Finset.Nat.antidiagonal_succ, PowerSeries.constantCoeff_invOfUnit]

theorem abs_local_ap_le (W : WeierstrassCurve ℚ)
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    |((PowerSeries.coeff 1 ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
        (P.adicCompletionIntegers ℚ)) : ℤ) : ℝ)| ≤
      (Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) : ℝ) := by
  have hK : Finite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) := residueField_finite P
  have hq2 : 2 ≤ Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) :=
    (residueField_card_isPrimePow P).two_le
  unfold WeierstrassCurve.localPowerSeries
  rw [coeff_one_inv]
  unfold WeierstrassCurve.localPolynomial
  generalize hq : Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) = q at hq2 ⊢
  have hp2 : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  split_ifs with hgood hsplit hmult
  · have hX2 : PowerSeries.coeff 1 ((q : PowerSeries ℤ) * PowerSeries.X ^ 2) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
    have hX2' : PowerSeries.coeff 1 ((((q : ℕ) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 2) = 0 := by
      rw [← map_intCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
    simp [hX2, hX2']
    let W' := (((W.baseChange (P.adicCompletion ℚ)).minimal
      (P.adicCompletionIntegers ℚ)).reduction (P.adicCompletionIntegers ℚ)).toAffine
    have hfin : Finite W'.Point := by
      refine Finite.of_injective
        (β := Option (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) ×
          IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)))
        (fun Q => match Q with
          | .zero => none
          | .some (x := x) (y := y) _ => some (x, y)) ?_
      intro a b h
      cases a <;> cases b <;> simp_all
    have hpos : 1 ≤ Nat.card W'.Point :=
      Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨0⟩, hfin⟩)
    have hpos' : (1 : ℝ) ≤ (Nat.card W'.Point : ℝ) := by exact_mod_cast hpos
    simp only [PowerSeries.coeff_mul_X_pow', show ¬ (2 ≤ 1) by omega, if_false,
      Int.cast_zero, neg_zero, zero_add]
    rw [abs_le]
    constructor
    · have hle : Nat.card W'.Point ≤ 2 * q + 1 := by
        classical
        have hinj : Nat.card W'.Point ≤ 1 + Nat.card
            {xy : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) ×
              IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) //
              W'.Equation xy.1 xy.2} := by
          rw [add_comm, ← Finite.card_option]
          exact Nat.card_le_card_of_injective
            (fun Q => match Q with
              | .zero => none
              | .some (x := x) (y := y) h => some ⟨(x, y), h.1⟩)
            (by intro a b h; cases a <;> cases b <;> simp_all)
        have haff : Nat.card
            {xy : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) ×
              IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ) //
              W'.Equation xy.1 xy.2} ≤ 2 * q := by
          haveI := Fintype.ofFinite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))
          have hfib : ∀ x : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ),
              (Finset.univ.filter (fun y => W'.Equation x y)).card ≤ 2 := by
            intro x
            let f : Polynomial (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) :=
              Polynomial.X ^ 2 + Polynomial.C (W'.a₁ * x + W'.a₃) * Polynomial.X -
                Polynomial.C (x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆)
            have hc2 : f.coeff 2 = 1 := by
              simp only [f]
              rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
                Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
              norm_num
            have hf0 : f ≠ 0 := by
              intro h; rw [h, Polynomial.coeff_zero] at hc2; exact zero_ne_one hc2
            have hdeg : f.natDegree ≤ 2 := by
              simp only [f]; compute_degree
            calc (Finset.univ.filter (fun y => W'.Equation x y)).card
                ≤ f.roots.toFinset.card := by
                  apply Finset.card_le_card
                  intro y hy
                  rw [Finset.mem_filter] at hy
                  rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def]
                  have he := (WeierstrassCurve.Affine.equation_iff x y).mp hy.2
                  simp only [f, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
                    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
                  linear_combination he
              _ ≤ f.roots.card := Multiset.toFinset_card_le _
              _ ≤ f.natDegree := Polynomial.card_roots' f
              _ ≤ 2 := hdeg
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
            Fintype.sum_prod_type]
          calc ∑ x, ∑ y, (if W'.Equation x y then 1 else 0)
              ≤ ∑ _x : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ), 2 :=
                Finset.sum_le_sum fun x _ => by
                  rw [← Finset.card_filter]; exact hfib x
            _ = 2 * q := by
              rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hq,
                smul_eq_mul, mul_comm]
        omega
      have hle' : (Nat.card W'.Point : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast hle
      linarith
    · linarith
  · simp <;> first | linarith | omega
  · simp <;> first | linarith | omega
  · simp <;> first | linarith | omega

/-! ## T6. Prime-power growth: any sequence obeying the local three-term recurrence with
|a| ≤ p and ε ∈ {0, 1} satisfies |cⱼ| ≤ 2ʲ pʲ -/

theorem prime_power_growth (a : ℤ) (p : ℕ) (hp : 2 ≤ p) (ha : |(a : ℝ)| ≤ p) (c : ℕ → ℤ)
    (h0 : c 0 = 1) (h1 : c 1 = a)
    (hrec : ∀ j, ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ c (j + 2) = a * c (j + 1) - ε * p * c j) :
    ∀ j, |(c j : ℝ)| ≤ (2 : ℝ) ^ j * (p : ℝ) ^ j := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
    rcases j with _ | _ | j
    · simp [h0]
    · rw [h1]
      have : (2 : ℝ) ^ (0 + 1) * (p : ℝ) ^ (0 + 1) = 2 * p := by ring
      rw [this]; linarith
    · obtain ⟨ε, hε, hA⟩ := hrec j
      have hB := ihj (j + 1) (by omega)
      have hC := ihj j (by omega)
      rw [hA]
      push_cast
      have hε' : |(ε : ℝ)| ≤ 1 := by rcases hε with h | h <;> simp [h]
      set X : ℝ := (2 : ℝ) ^ j * (p : ℝ) ^ j with hX
      have hX0 : 0 ≤ X := by positivity
      have hB' : |(c (j + 1) : ℝ)| ≤ 2 * p * X := by
        calc _ ≤ (2 : ℝ) ^ (j + 1) * (p : ℝ) ^ (j + 1) := hB
          _ = 2 * p * X := by rw [hX]; ring
      calc |(a : ℝ) * (c (j + 1) : ℝ) - (ε : ℝ) * (p : ℝ) * (c j : ℝ)|
          ≤ |(a : ℝ)| * |(c (j + 1) : ℝ)| + |(ε : ℝ)| * p * |(c j : ℝ)| := by
            refine (abs_sub _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        _ ≤ p * (2 * p * X) + 1 * p * X := by gcongr
        _ ≤ 4 * p ^ 2 * X := by
            nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ p) hX0)
              (by linarith : (0:ℝ) ≤ 2 * p - 1)]
        _ = (2 : ℝ) ^ (j + 1 + 1) * (p : ℝ) ^ (j + 1 + 1) := by rw [hX]; ring

theorem two_pow_mul_le_sq (p k : ℕ) (hp : 2 ≤ p) :
    (2 : ℝ) ^ k * (p : ℝ) ^ k ≤ ((p : ℝ) ^ k) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h2p : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := by gcongr
  nlinarith [pow_pos (show (0:ℝ) < p by linarith) k]

/-! ## T7. Rational torsion is finite -/

theorem torsion_finite (E : Affine ℚ) [E.IsElliptic] : Finite (AddCommGroup.torsion E.Point) := by
  haveI : IsNoetherian ℤ E.Point := isNoetherian_of_isNoetherianRing_of_finite ℤ E.Point
  haveI : Module.Finite ℤ (AddCommGroup.torsion E.Point) :=
    Module.Finite.of_injective (AddSubgroup.subtype _).toIntLinearMap Subtype.val_injective
  apply Module.finite_of_fg_torsion
  intro x
  obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _).mp x.2)
  exact ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩,
    by ext; simpa [natCast_zsmul] using hx⟩

/-! ## T8. Identity theorem: a function meromorphic on ℂ with infinite order at one point has
infinite order everywhere -/

theorem order_top_everywhere (L : ℂ → ℂ) (hon : MeromorphicOn L Set.univ) (a b : ℂ)
    (ha : meromorphicOrderAt L a = ⊤) : meromorphicOrderAt L b = ⊤ := by
  have hcl := MeromorphicOn.isClopen_setOfPred_meromorphicOrderAt_eq_top hon
  have h1 : (⟨a, Set.mem_univ _⟩ : (Set.univ : Set ℂ)) ∈
      {u : (Set.univ : Set ℂ) | meromorphicOrderAt L u = ⊤} := ha
  haveI : PreconnectedSpace (Set.univ : Set ℂ) := Subtype.preconnectedSpace isPreconnected_univ
  have huniv := hcl.eq_univ ⟨_, h1⟩
  have h2 : (⟨b, Set.mem_univ _⟩ : (Set.univ : Set ℂ)) ∈
      {u : (Set.univ : Set ℂ) | meromorphicOrderAt L u = ⊤} := huniv ▸ Set.mem_univ _
  exact h2

/-! ## T9. The residue field at P has exactly p elements (p the rational prime under P) -/

theorem residueField_card_eq
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv P : ℕ) := by
  haveI : Fact (Rat.HeightOneSpectrum.primesEquiv P : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv P).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv P).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

theorem residueField_card_symm (p : Nat.Primes) :
    Nat.card (IsLocalRing.ResidueField (((Rat.HeightOneSpectrum.primesEquiv
      (R := _root_.NumberField.RingOfIntegers ℚ)).symm p).adicCompletionIntegers ℚ)) = p := by
  rw [residueField_card_eq]; simp

/-! ## T10. Reading one prime's coefficient off an Euler product -/

theorem conv_prime_pow (F G : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (hG1 : G 1 = 1)
    (hG : ∀ n, p ∣ n → G n = 0) (k : ℕ) : (F * G) (p ^ k) = F (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (p ^ k, 1)]
  · simp [hG1]
  · rintro ⟨d, e⟩ hx hne
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have he : e ∣ p ^ k := Dvd.intro_left d hx.1
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp he
    rcases j with _ | j
    · exfalso; apply hne
      simp only [pow_zero, mul_one] at hx
      simp [hx.1]
    · rw [hG _ (dvd_pow_self p (Nat.succ_ne_zero j)), mul_zero]
  · intro h; exfalso; apply h
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one _, pow_ne_zero _ hp.ne_zero⟩

theorem prod_vanish {ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → ArithmeticFunction ℤ)
    {p : ℕ} (hp : p.Prime) (h1 : ∀ i ∈ t, f i 1 = 1) (h0 : ∀ i ∈ t, ∀ n, p ∣ n → f i n = 0) :
    (∏ i ∈ t, f i) 1 = 1 ∧ ∀ n, p ∣ n → (∏ i ∈ t, f i) n = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun n hn => ?_⟩
    simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
    rw [if_neg]
    rintro rfl
    exact hp.one_lt.ne' (Nat.dvd_one.mp hn)
  | insert i t hi ih =>
    obtain ⟨ih1, ih0⟩ := ih (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi]
    refine ⟨?_, fun n hn => ?_⟩
    · rw [ArithmeticFunction.mul_apply]
      simp [ih1, h1 i (Finset.mem_insert_self i t)]
    · rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Nat.mem_divisorsAntidiagonal] at hx
      rcases (Nat.Prime.dvd_mul hp).mp (hx.1 ▸ hn) with hd | hd
      · rw [h0 i (Finset.mem_insert_self i t) _ hd, zero_mul]
      · rw [ih0 _ hd, mul_zero]

theorem ofPowerSeries_vanish {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (f : PowerSeries ℤ) (n : ℕ) (hn : p ∣ n) : ArithmeticFunction.ofPowerSeries q f n = 0 := by
  rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt]
  by_cases h : ∃ m, q ^ m = n
  · obtain ⟨m, rfl⟩ := h
    exfalso
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hn)).symm
  · rw [Function.extend_apply' _ _ _ h]
    rfl

/-- **The p^k-th coefficient of the L-function is the k-th coefficient of the local series at
the prime over p.** -/
theorem LFunction_prime_pow (W : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    W.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((W.baseChange (((Rat.HeightOneSpectrum.primesEquiv
          (R := _root_.NumberField.RingOfIntegers ℚ)).symm p).adicCompletion ℚ)).localPowerSeries
        (((Rat.HeightOneSpectrum.primesEquiv
          (R := _root_.NumberField.RingOfIntegers ℚ)).symm p).adicCompletionIntegers ℚ)) := by
  classical
  set P := (Rat.HeightOneSpectrum.primesEquiv (R := _root_.NumberField.RingOfIntegers ℚ)).symm p
    with hPdef
  let q : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ) → ℕ :=
    fun P => Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))
  let f : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ) → PowerSeries ℤ :=
    fun P => (W.baseChange (P.adicCompletion ℚ)).localPowerSeries (P.adicCompletionIntegers ℚ)
  have hqi : ∀ i, q i = (Rat.HeightOneSpectrum.primesEquiv i : ℕ) := fun i => residueField_card_eq i
  haveI : Northcott q := ⟨fun b => by
    have hs : {a | q a ≤ b} = (Rat.HeightOneSpectrum.primesEquiv) ⁻¹'
        (Subtype.val ⁻¹' (Set.Iic b) : Set Nat.Primes) := by
      ext a; rw [Set.mem_setOf_eq, hqi a]; exact Iff.rfl
    rw [hs]
    exact Set.Finite.preimage (Equiv.injective _).injOn
      (Set.Finite.preimage Subtype.val_injective.injOn (Set.finite_Iic b))⟩
  have hconst : ∀ i, (f i).constantCoeff = 1 := fun i => by
    simp only [f]
    unfold WeierstrassCurve.localPowerSeries
    rw [PowerSeries.constantCoeff_invOfUnit]
    simp
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f hconst ((p : ℕ) ^ k)
  obtain ⟨s, hs, hPs⟩ := (hev.and (Filter.eventually_ge_atTop {P})).exists
  have hL : W.LFunction ((p : ℕ) ^ k) = ArithmeticFunction.eulerProduct
      (fun i => ArithmeticFunction.ofPowerSeries (q i) (f i)) ((p : ℕ) ^ k) := rfl
  rw [hL, ← hs, ← Finset.mul_prod_erase s _ (Finset.singleton_subset_iff.mp hPs)]
  obtain ⟨hG1, hG0⟩ := prod_vanish (s.erase P)
    (fun i => ArithmeticFunction.ofPowerSeries (q i) (f i)) p.2
    (fun i _ => by simp [ArithmeticFunction.ofPowerSeries_apply_one, hconst])
    (fun i hi n hn => by
      rw [hqi i]
      refine ofPowerSeries_vanish (Rat.HeightOneSpectrum.primesEquiv i).2 p.2 ?_ (f i) n hn
      intro h
      apply (Finset.mem_erase.mp hi).1
      rw [hPdef, Equiv.eq_symm_apply]
      exact Subtype.ext h)
  rw [conv_prime_pow _ _ p.2 hG1 hG0]
  show ArithmeticFunction.ofPowerSeries (q P) (f P) ((p : ℕ) ^ k) = _
  have hP : (Rat.HeightOneSpectrum.primesEquiv P : ℕ) = p := by simp [hPdef]
  rw [hqi P, hP]
  exact ArithmeticFunction.ofPowerSeries_apply_pow p.2.one_lt _ k

/-! ## T11. The local three-term recurrence -/

theorem invOfUnit_recurrence (φ : PowerSeries ℤ) (h0 : PowerSeries.constantCoeff φ = 1)
    (h3 : ∀ n, 3 ≤ n → PowerSeries.coeff n φ = 0) (k : ℕ) :
    PowerSeries.coeff (k + 2) (PowerSeries.invOfUnit φ 1) =
      - PowerSeries.coeff 1 φ * PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit φ 1)
      - PowerSeries.coeff 2 φ * PowerSeries.coeff k (PowerSeries.invOfUnit φ 1) := by
  have h := congrArg (PowerSeries.coeff (k + 2)) (PowerSeries.mul_invOfUnit φ 1 (by simp [h0]))
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at h
  rw [Finset.sum_eq_zero (fun i _ => by rw [h3 (i + 1 + 1 + 1) (by omega), zero_mul])] at h
  have hc0 : PowerSeries.coeff 0 φ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  have e1 : k + 2 - (0 + 1 + 1) = k := by omega
  have e2 : k + 2 - (0 + 1) = k + 1 := by omega
  have e3 : k + 2 - 0 = k + 2 := by omega
  simp only [e1, e2, e3, zero_add, hc0, one_mul] at h
  linear_combination h

theorem local_recurrence (W : WeierstrassCurve ℚ)
    (P : IsDedekindDomain.HeightOneSpectrum (_root_.NumberField.RingOfIntegers ℚ)) (k : ℕ) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
      PowerSeries.coeff (k + 2) ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
          (P.adicCompletionIntegers ℚ)) =
        PowerSeries.coeff 1 ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
          (P.adicCompletionIntegers ℚ)) *
        PowerSeries.coeff (k + 1) ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
          (P.adicCompletionIntegers ℚ)) -
        ε * (Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) : ℤ) *
        PowerSeries.coeff k ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries
          (P.adicCompletionIntegers ℚ)) := by
  unfold WeierstrassCurve.localPowerSeries
  have hpoly0 : PowerSeries.constantCoeff
      ((W.baseChange (P.adicCompletion ℚ)).localPolynomial (P.adicCompletionIntegers ℚ) :
        PowerSeries ℤ) = 1 := by
    unfold WeierstrassCurve.localPolynomial
    split_ifs <;> simp
  have hpoly3 : ∀ n, 3 ≤ n → PowerSeries.coeff n
      ((W.baseChange (P.adicCompletion ℚ)).localPolynomial (P.adicCompletionIntegers ℚ) :
        PowerSeries ℤ) = 0 := by
    intro n hn
    have n0 : n ≠ 0 := by omega
    have n1 : n ≠ 1 := by omega
    have n2 : n ≠ 2 := by omega
    rw [Polynomial.coeff_coe]
    unfold WeierstrassCurve.localPolynomial
    split_ifs
    · rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      simp [n0, n1, n2, n1.symm, n2.symm]
    all_goals simp [Polynomial.coeff_one, Polynomial.coeff_X, n0, n1, n2, n1.symm, n2.symm]
  rw [invOfUnit_recurrence _ hpoly0 hpoly3 k, coeff_one_inv]
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe]
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · refine ⟨1, Or.inr rfl, ?_⟩
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · refine ⟨0, Or.inl rfl, ?_⟩
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · refine ⟨0, Or.inl rfl, ?_⟩
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · refine ⟨0, Or.inl rfl, ?_⟩
    simp [Polynomial.coeff_one]

/-! ## T12. |aₙ| ≤ n² for every n, so the L-series converges absolutely for Re s > 3 -/

theorem abs_LFunction_prime_pow_le (W : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    |(W.LFunction ((p : ℕ) ^ k) : ℝ)| ≤ (2 : ℝ) ^ k * (p : ℝ) ^ k := by
  set P := (Rat.HeightOneSpectrum.primesEquiv (R := _root_.NumberField.RingOfIntegers ℚ)).symm p
    with hPdef
  set c : ℕ → ℤ := fun j => PowerSeries.coeff j
    ((W.baseChange (P.adicCompletion ℚ)).localPowerSeries (P.adicCompletionIntegers ℚ)) with hcdef
  have hc : ∀ j, W.LFunction ((p : ℕ) ^ j) = c j := fun j => LFunction_prime_pow W p j
  rw [hc]
  have hcard := residueField_card_symm p
  refine prime_power_growth (c 1) p p.2.two_le ?_ c ?_ rfl ?_ k
  · have h := abs_local_ap_le W P
    rw [hcard] at h
    exact h
  · simp only [hcdef]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold WeierstrassCurve.localPowerSeries
    rw [PowerSeries.constantCoeff_invOfUnit]
    simp
  · intro j
    obtain ⟨ε, hε, h⟩ := local_recurrence W P j
    rw [hcard] at h
    exact ⟨ε, hε, h⟩

theorem abs_LFunction_le_sq (W : WeierstrassCurve ℚ) (n : ℕ) :
    |(W.LFunction n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => simp [LFunction_one]
  | prime_pow_mul a p k hp hk ha ih =>
    rw [(LFunction_isMultiplicative W).map_mul_of_coprime
      (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk))]
    push_cast
    rw [abs_mul, mul_pow]
    have h1 := abs_LFunction_prime_pow_le W ⟨p, hp⟩ k
    have h2 := two_pow_mul_le_sq p k hp.two_le
    exact mul_le_mul (h1.trans h2) ih (abs_nonneg _) (by positivity)

theorem LSeriesSummable_of_three_lt (W : WeierstrassCurve ℚ) {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable ((↑) ∘ W.LFunction) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 3) hs ⟨1, fun n _ => ?_⟩
  rw [one_mul, show ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [Function.comp_apply, Complex.norm_intCast]
  exact_mod_cast abs_LFunction_le_sq W n

theorem abscissa_le_three (W : WeierstrassCurve ℚ) :
    LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) ≤ (3 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_of_three_lt W (by simpa using hy)

/-! ## T13. The L-series is not eventually zero along the real axis (it tends to a₁ = 1) -/

theorem LSeries_not_eventually_zero (W : WeierstrassCurve ℚ) :
    ¬ (fun x : ℝ => LSeries ((↑) ∘ W.LFunction) x) =ᶠ[Filter.atTop] 0 := by
  rw [LSeries_eventually_eq_zero_iff']
  rintro (h | h)
  · have := h 1 one_ne_zero
    simp [LFunction_one] at this
  · have := abscissa_le_three W
    rw [h] at this
    simp at this

/-! ## T14. Every meromorphic continuation of L(E, s) has finite order at s = 1 -/

theorem order_ne_top (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) (hL : HasMeromorphicContinuation W L) :
    meromorphicOrderAt L 1 ≠ ⊤ := by
  intro htop
  have hall : ∀ x : ℝ, 3 < x → LSeries ((↑) ∘ W.LFunction) x = 0 := by
    intro x hx
    have hx' := order_top_everywhere L (fun z _ => hL.1 z) 1 x htop
    have hev := meromorphicOrderAt_eq_top_iff.mp hx'
    have hre : ∀ᶠ z in nhds (x : ℂ), (3 : ℝ) < z.re :=
      (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simpa using hx)
    have hnear : ∀ᶠ z in nhdsWithin (x : ℂ) {(x : ℂ)}ᶜ, LSeries ((↑) ∘ W.LFunction) z = 0 := by
      filter_upwards [hev, nhdsWithin_le_nhds hre] with z hz hzr
      have := hL.2 z (by linarith)
      rw [hz] at this
      exact this.symm
    have hmem : LSeries.abscissaOfAbsConv ((↑) ∘ W.LFunction) < (x : ℂ).re := by
      refine lt_of_le_of_lt (abscissa_le_three W) ?_
      simpa using hx
    have hcont : ContinuousAt (LSeries ((↑) ∘ W.LFunction)) (x : ℂ) :=
      ((LSeries_differentiableOn _).differentiableAt
        ((Complex.isOpen_re_gt_EReal _).mem_nhds hmem)).continuousAt
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hnear.mono fun z hz => hz.symm))
  apply LSeries_not_eventually_zero W
  filter_upwards [Filter.eventually_gt_atTop 3] with x hx
  exact hall x hx

/-! ## T15. The canonical (Néron–Tate) height over ℚ: Tate's limit exists and is a quadratic form

FormalConjectures defines `canonicalHeight P = limUnder atTop (n ↦ h(2ⁿP)/4ⁿ)`. Stoll's port gives the
approximate parallelogram law for the same naive height; Tate's telescoping turns it into a genuine
limit, an exact parallelogram law, ĥ(nP) = n²ĥ(P), and ĥ(P) = 0 ⇒ P torsion (Northcott). -/

section Heights

open Filter Topology

variable (E : Affine ℚ) [E.IsElliptic]

theorem naiveHeight_eq_mw (P : E.Point) : P.naiveHeight = P.mwNaiveHeight := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  cases P with
  | zero => simp [Affine.Point.naiveHeight, Affine.Point.xRep]
  | some x y h => simp [Affine.Point.naiveHeight, Affine.Point.xRep]

theorem naiveHeight_nonneg (P : E.Point) : 0 ≤ P.naiveHeight := by
  rw [naiveHeight_eq_mw, Affine.Point.naiveHeight_eq_logHeight]
  positivity

theorem naiveHeight_zero : (0 : E.Point).naiveHeight = 0 := rfl

theorem naive_parallelogram : ∃ C, ∀ P Q : E.Point,
    |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := Affine.approx_parallelogram_law E
  exact ⟨C, fun P Q => by simpa only [naiveHeight_eq_mw] using hC P Q⟩

theorem dup_bound : ∃ C, 0 ≤ C ∧ ∀ P : E.Point, |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := naive_parallelogram E
  refine ⟨C, (abs_nonneg _).trans (hC 0 0), fun P => ?_⟩
  have h := hC P P
  rw [sub_self, naiveHeight_zero, ← two_nsmul] at h
  have e : (2 • P).naiveHeight + 0 - 2 * (P.naiveHeight + P.naiveHeight) =
      (2 • P).naiveHeight - 4 * P.naiveHeight := by ring
  rwa [e] at h

theorem tate_step (C : ℝ) (hC : ∀ P : E.Point, |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ C)
    (P : E.Point) (n : ℕ) :
    dist ((2 ^ n • P).naiveHeight / 4 ^ n) ((2 ^ (n + 1) • P).naiveHeight / 4 ^ (n + 1)) ≤
      C / 4 * (1 / 4) ^ n := by
  have hX := hC (2 ^ n • P)
  rw [pow_succ', mul_smul, Real.dist_eq]
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have e : (2 ^ n • P).naiveHeight / 4 ^ n - (2 • 2 ^ n • P).naiveHeight / 4 ^ (n + 1) =
      -((2 • 2 ^ n • P).naiveHeight - 4 * (2 ^ n • P).naiveHeight) / (4 * 4 ^ n) := by
    rw [pow_succ]; field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * 4 ^ n)]
  calc |(2 • 2 ^ n • P).naiveHeight - 4 * (2 ^ n • P).naiveHeight| / (4 * 4 ^ n)
      ≤ C / (4 * 4 ^ n) := by gcongr
    _ = C / 4 * (1 / 4) ^ n := by rw [one_div_pow]; field_simp

/-- **Tate's limit**: h(2ⁿP)/4ⁿ converges to `canonicalHeight P`, which is within C/3 of h(P). -/
theorem canonical_spec : ∃ C, ∀ P : E.Point,
    Tendsto (fun n : ℕ => (2 ^ n • P).naiveHeight / 4 ^ n) atTop (𝓝 P.canonicalHeight) ∧
      |P.canonicalHeight - P.naiveHeight| ≤ C / 3 := by
  obtain ⟨C, hC0, hC⟩ := dup_bound E
  refine ⟨C, fun P => ?_⟩
  have hstep := tate_step E C hC P
  have hcauchy : CauchySeq (fun n : ℕ => (2 ^ n • P).naiveHeight / 4 ^ n) :=
    cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num) hstep
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcan : P.canonicalHeight = L := by
    unfold Affine.Point.canonicalHeight
    exact hL.limUnder_eq
  refine ⟨hcan ▸ hL, ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (C / 4) (by norm_num) hstep hL
  rw [hcan]
  simp only [pow_zero, one_smul, div_one, Real.dist_eq] at hd
  rw [abs_sub_comm]
  calc |P.naiveHeight - L| ≤ C / 4 / (1 - 1 / 4) := hd
    _ = C / 3 := by norm_num; ring

theorem canonicalHeight_nonneg (P : E.Point) : 0 ≤ P.canonicalHeight := by
  obtain ⟨C, hC⟩ := canonical_spec E
  exact ge_of_tendsto' (hC P).1 fun n => div_nonneg (naiveHeight_nonneg E _) (by positivity)

/-- **The exact parallelogram law** for the canonical height. -/
theorem canonical_parallelogram (P Q : E.Point) :
    (P + Q).canonicalHeight + (P - Q).canonicalHeight =
      2 * P.canonicalHeight + 2 * Q.canonicalHeight := by
  obtain ⟨C, hC⟩ := canonical_spec E
  obtain ⟨D, hD⟩ := naive_parallelogram E
  let a : E.Point → ℕ → ℝ := fun R n => (2 ^ n • R).naiveHeight / 4 ^ n
  have hlim : Tendsto (fun n => a (P + Q) n + a (P - Q) n - 2 * (a P n + a Q n)) atTop
      (𝓝 ((P + Q).canonicalHeight + (P - Q).canonicalHeight -
        2 * (P.canonicalHeight + Q.canonicalHeight))) :=
    (((hC (P + Q)).1.add (hC (P - Q)).1).sub (((hC P).1.add (hC Q).1).const_mul 2))
  have hzero : Tendsto (fun n => a (P + Q) n + a (P - Q) n - 2 * (a P n + a Q n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => D * (1 / 4) ^ n) (fun n => ?_) ?_
    · have h := hD (2 ^ n • P) (2 ^ n • Q)
      have e : a (P + Q) n + a (P - Q) n - 2 * (a P n + a Q n) =
          ((2 ^ n • P + 2 ^ n • Q).naiveHeight + (2 ^ n • P - 2 ^ n • Q).naiveHeight -
            2 * ((2 ^ n • P).naiveHeight + (2 ^ n • Q).naiveHeight)) / 4 ^ n := by
        simp only [a, nsmul_add, nsmul_sub]; ring
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n), one_div_pow,
        mul_one_div]
      gcongr
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 4)
        (by norm_num)).const_mul D
  have := tendsto_nhds_unique hlim hzero
  linarith

theorem canonicalHeight_zero : (0 : E.Point).canonicalHeight = 0 := by
  have h := canonical_parallelogram E 0 0
  simp only [add_zero, sub_zero] at h
  linarith

theorem canonicalHeight_neg (P : E.Point) : (-P).canonicalHeight = P.canonicalHeight := by
  have h := canonical_parallelogram E 0 P
  rw [zero_add, zero_sub, canonicalHeight_zero] at h
  linarith

/-- ĥ(nP) = n² ĥ(P). -/
theorem canonicalHeight_nsmul (P : E.Point) (n : ℕ) :
    (n • P).canonicalHeight = (n : ℝ) ^ 2 * P.canonicalHeight := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [canonicalHeight_zero]
    · simp
    · have h := canonical_parallelogram E ((n + 1) • P) P
      rw [← succ_nsmul, show (n + 1) • P - P = n • P by rw [succ_nsmul, add_sub_cancel_right],
        ih (n + 1) (by omega)] at h
      rw [ih n (by omega)] at h
      push_cast at h ⊢
      linarith

/-- ĥ(P) = 0 ⇒ P is torsion (Northcott). -/
theorem torsion_of_canonicalHeight_eq_zero (P : E.Point) (h0 : P.canonicalHeight = 0) :
    IsOfFinAddOrder P := by
  obtain ⟨C, hC⟩ := canonical_spec E
  have hbound : ∀ n : ℕ, n • P ∈ {Q : E.Point | Q.mwNaiveHeight ≤ C / 3} := by
    intro n
    have h := (hC (n • P)).2
    rw [canonicalHeight_nsmul, h0, mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (naiveHeight_nonneg E _)] at h
    simpa [Set.mem_setOf_eq, ← naiveHeight_eq_mw] using h
  have hfin := Affine.finite_naiveHeight_le E (C / 3)
  haveI := hfin.to_subtype
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨k • P, hbound k⟩ : {Q : E.Point | Q.mwNaiveHeight ≤ C / 3}))
  have heq' : m • P = n • P := congrArg Subtype.val heq
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n - m, by omega, ?_⟩
    have : (n - m) • P + m • P = n • P := by rw [← add_nsmul, Nat.sub_add_cancel h.le]
    rw [heq'] at this
    simpa using this
  · refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m - n, by omega, ?_⟩
    have : (m - n) • P + n • P = m • P := by rw [← add_nsmul, Nat.sub_add_cancel h.le]
    rw [heq'] at this
    simpa using this

/-- The three-variable identity behind bilinearity (from the parallelogram law alone). -/
theorem canonical_three (x y z : E.Point) :
    (x + y + z).canonicalHeight + x.canonicalHeight + y.canonicalHeight + z.canonicalHeight =
      (x + y).canonicalHeight + (x + z).canonicalHeight + (y + z).canonicalHeight := by
  have h0 := canonical_parallelogram E (x + y) z
  have h1 := canonical_parallelogram E (x + z) y
  have h2 := canonical_parallelogram E (y + z) x
  have h3 := canonical_parallelogram E x (y - z)
  have h4 := canonical_parallelogram E y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at h1
  rw [show y + z + x = x + y + z by abel] at h2
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at h3
  linarith

/-- The Néron–Tate pairing is additive in its first argument. -/
theorem neronTate_add_left (x x' y : E.Point) :
    (x + x').neronTatePairing y = x.neronTatePairing y + x'.neronTatePairing y := by
  unfold Affine.Point.neronTatePairing
  have h := canonical_three E x x' y
  linarith

theorem neronTate_comm (x y : E.Point) : x.neronTatePairing y = y.neronTatePairing x := by
  unfold Affine.Point.neronTatePairing
  rw [add_comm x y]; ring

theorem neronTate_add_right (x y y' : E.Point) :
    x.neronTatePairing (y + y') = x.neronTatePairing y + x.neronTatePairing y' := by
  rw [neronTate_comm, neronTate_add_left, neronTate_comm E y, neronTate_comm E y']

theorem neronTate_self (x : E.Point) : x.neronTatePairing x = x.canonicalHeight := by
  unfold Affine.Point.neronTatePairing
  rw [← two_nsmul, canonicalHeight_nsmul]
  push_cast; ring

/-! ## T18. The regulator is nonzero -/

open Matrix

theorem neronTate_sum_left {ι : Type*} [Fintype ι] (y : E.Point) (x : ι → E.Point) (v : ι → ℤ) :
    (∑ i, v i • x i).neronTatePairing y = ∑ i, (v i : ℝ) * (x i).neronTatePairing y := by
  let L : E.Point →+ ℝ :=
    AddMonoidHom.mk' (fun z => z.neronTatePairing y) (fun a c => neronTate_add_left E a c y)
  have hL : ∀ z, z.neronTatePairing y = L z := fun _ => rfl
  simp only [hL, map_sum, map_zsmul, zsmul_eq_mul]

/-- ĥ(Σ vᵢPᵢ) = vᵀ G v for integer v, G the Néron–Tate Gram matrix. -/
theorem canonical_lincomb {ι : Type*} [Fintype ι] (P : ι → E.Point) (v : ι → ℤ) :
    (∑ i, v i • P i).canonicalHeight =
      (fun i => (v i : ℝ)) ⬝ᵥ (Affine.Point.neronTateMatrix P *ᵥ fun i => (v i : ℝ)) := by
  rw [← neronTate_self, neronTate_sum_left]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neronTate_comm, neronTate_sum_left]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neronTate_comm, mul_comm]
  rfl

theorem quad_shift {n : Type*} [Fintype n] (G : Matrix n n ℝ) (hG : Gᵀ = G) (w : n → ℝ)
    (hw : G *ᵥ w = 0) (e : n → ℝ) (t : ℝ) :
    (e + t • w) ⬝ᵥ (G *ᵥ (e + t • w)) = e ⬝ᵥ (G *ᵥ e) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw, smul_zero, add_zero, add_dotProduct,
    smul_dotProduct]
  have h0 : w ⬝ᵥ (G *ᵥ e) = 0 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hG, hw, zero_dotProduct]
  rw [h0, smul_zero, add_zero]

theorem quad_bound {n : Type*} [Fintype n] (G : Matrix n n ℝ) (e : n → ℝ) (he : ∀ i, |e i| ≤ 1) :
    |e ⬝ᵥ (G *ᵥ e)| ≤ ∑ i, ∑ j, |G i j| := by
  simp only [dotProduct, Matrix.mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have hrow : |∑ j, G i j * e j| ≤ ∑ j, |G i j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (he j))
  calc |e i| * |∑ j, G i j * e j| ≤ 1 * ∑ j, |G i j| :=
        mul_le_mul (he i) hrow (abs_nonneg _) zero_le_one
    _ = ∑ j, |G i j| := one_mul _

/-- **The regulator of every elliptic curve over ℚ is nonzero.** If the Néron–Tate Gram matrix of a
basis of E(ℚ)/torsion had a null vector w, the lattice points Σ round(t·wᵢ)Pᵢ would have bounded
canonical height for every t, hence (Northcott) finitely many of them, contradicting that they are
distinct for t spaced by 2/|w_{i₀}|. -/
theorem regulator_ne_zero : Affine.Point.regulator E ≠ 0 := by
  classical
  obtain ⟨C, hC⟩ := canonical_spec E
  unfold Affine.Point.regulator
  rw [ne_eq, abs_eq_zero]
  intro hdet
  set b := Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) with hb
  set P : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → E.Point :=
    Quotient.out ∘ b with hP
  set G := Affine.Point.neronTateMatrix P with hGdef
  obtain ⟨w, hw0, hGw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hGsym : Gᵀ = G := by
    ext i j
    show (P j).neronTatePairing (P i) = (P i).neronTatePairing (P j)
    exact neronTate_comm E _ _
  obtain ⟨i0, hi0⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hw0 (funext h)
  have hwpos : 0 < |w i0| := abs_pos.mpr hi0
  set c : ℝ := 2 / |w i0| with hc
  have hcpos : 0 < c := by positivity
  let v : ℕ → Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → ℤ :=
    fun k i => round (((k : ℝ) * c) * w i)
  let f : ℕ → E.Point := fun k => ∑ i, v k i • P i
  set B := ∑ i, ∑ j, |G i j| with hB
  have hbound : ∀ k, (f k).mwNaiveHeight ≤ B + C / 3 := by
    intro k
    have hq := canonical_lincomb E P (v k)
    set e : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → ℝ :=
      fun i => (v k i : ℝ) - ((k : ℝ) * c) * w i with he_def
    have hv : (fun i => (v k i : ℝ)) = e + ((k : ℝ) * c) • w := by
      ext i; simp [he_def]
    rw [hv, quad_shift G hGsym w hGw e _] at hq
    have he : ∀ i, |e i| ≤ 1 := fun i => by
      have := abs_sub_round (((k : ℝ) * c) * w i)
      simp only [he_def]
      rw [abs_sub_comm]
      linarith
    have h1 := quad_bound G e he
    have h2 := (abs_le.mp (hC (f k)).2).1
    have h3 : (f k).canonicalHeight ≤ B := by
      show (∑ i, v k i • P i).canonicalHeight ≤ B
      rw [hq]
      exact (le_abs_self _).trans h1
    rw [← naiveHeight_eq_mw]
    linarith
  have hfin := Affine.finite_naiveHeight_le E (B + C / 3)
  haveI := hfin.to_subtype
  obtain ⟨k, k', hkk, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨f k, hbound k⟩ : {Q : E.Point | Q.mwNaiveHeight ≤ B + C / 3}))
  have hfk : f k = f k' := congrArg Subtype.val heq
  have hmk : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i := fun i =>
    Submodule.Quotient.mk_out _
  have hsum : ∑ i, (v k i - v k' i) • b i = 0 := by
    have h := congrArg (Submodule.torsion ℤ E.Point).mkQ (sub_eq_zero.mpr hfk)
    simp only [f, map_sub, map_zero, map_sum, map_zsmul, hmk] at h
    rw [← h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
  have hv0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum i0
  have hround : round (((k : ℝ) * c) * w i0) = round (((k' : ℝ) * c) * w i0) :=
    sub_eq_zero.mp hv0
  have r1 := abs_sub_round (((k : ℝ) * c) * w i0)
  have r2 := abs_sub_round (((k' : ℝ) * c) * w i0)
  rw [hround] at r1
  have hdist : |((k : ℝ) - k') * (c * w i0)| ≤ 1 := by
    have e : ((k : ℝ) - k') * (c * w i0) =
        (((k : ℝ) * c) * w i0 - round (((k' : ℝ) * c) * w i0)) -
          (((k' : ℝ) * c) * w i0 - round (((k' : ℝ) * c) * w i0)) := by ring
    rw [e]
    calc _ ≤ |((k : ℝ) * c) * w i0 - round (((k' : ℝ) * c) * w i0)| +
          |((k' : ℝ) * c) * w i0 - round (((k' : ℝ) * c) * w i0)| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add r1 r2
      _ = 1 := by norm_num
  have hcw : |c * w i0| = 2 := by
    rw [abs_mul, abs_of_pos hcpos, hc]; field_simp
  have hkk' : (1 : ℝ) ≤ |(k : ℝ) - k'| := by
    rcases Nat.lt_or_gt_of_ne hkk with h | h
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [abs_mul, hcw] at hdist
  linarith

end Heights

/-! ## T19. The period: every factor except the real period's integrability

`period E = (|N(Δ)| / N(𝔇_min))^(1/12) · ∏_{v | ∞} Ω_v`. Over ℚ there is one infinite place, real, and
`Ω_ℝ = 2 ∫ dx / √F(x)` with F the 2-division cubic (integrand 0 where F ≤ 0). -/

theorem minimalDiscriminant_ne_bot (W : WeierstrassCurve ℚ) : W.minimalDiscriminant ≠ ⊥ := by
  unfold WeierstrassCurve.minimalDiscriminant
  refine finprod_induction (fun I : Ideal (_root_.NumberField.RingOfIntegers ℚ) => I ≠ ⊥) ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [Ne, ← Ideal.zero_eq_bot] at *
    exact mul_ne_zero hx hy
  · intro v
    rw [Ne, ← Ideal.zero_eq_bot]
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot)

theorem disc_factor_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 < (|(Algebra.norm ℚ W.Δ : ℝ)| / W.minimalDiscriminant.absNorm) ^ (1 / 12 : ℝ) := by
  apply Real.rpow_pos_of_pos
  apply div_pos
  · rw [Algebra.norm_self, MonoidHom.id_apply]
    exact abs_pos.mpr (by exact_mod_cast W.isUnit_Δ.ne_zero)
  · exact_mod_cast Nat.pos_of_ne_zero
      (fun h => minimalDiscriminant_ne_bot W (Ideal.absNorm_eq_zero_iff.mp h))

theorem psi2Sq_pos_eventually (W : WeierstrassCurve ℝ) :
    ∃ R, ∀ x, R < x → 0 < W.Ψ₂Sq.eval x := by
  refine ⟨1 + |W.b₂| + 2 * |W.b₄| + |W.b₆|, fun x hx => ?_⟩
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hx1 : 1 < x := by linarith [abs_nonneg W.b₂, abs_nonneg W.b₄, abs_nonneg W.b₆]
  have h2 : -(|W.b₂| * x ^ 2) ≤ W.b₂ * x ^ 2 := by
    have := neg_abs_le W.b₂; nlinarith [sq_nonneg x]
  have h4 : -(2 * |W.b₄| * x) ≤ 2 * W.b₄ * x := by
    have := neg_abs_le W.b₄; nlinarith
  have h6 : -|W.b₆| ≤ W.b₆ := neg_abs_le _
  have hx2 : 0 < x ^ 2 := by positivity
  nlinarith [abs_nonneg W.b₂, abs_nonneg W.b₄, abs_nonneg W.b₆, mul_pos hx2 (by linarith : (0:ℝ) < x - 1)]

/-- The real period is positive once its integrand is integrable. -/
theorem realPeriod_pos (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand) :
    0 < W.realPeriod := by
  unfold WeierstrassCurve.realPeriod
  have hnn : 0 ≤ W.realPeriodIntegrand := fun x => by
    unfold WeierstrassCurve.realPeriodIntegrand; positivity
  have hpos : 0 < ∫ x, W.realPeriodIntegrand x := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn hint]
    obtain ⟨R, hR⟩ := psi2Sq_pos_eventually W
    have hsub : Set.Ioi R ⊆ Function.support W.realPeriodIntegrand := fun x hx => by
      unfold WeierstrassCurve.realPeriodIntegrand
      exact (inv_pos.mpr (Real.sqrt_pos.mpr (hR x hx))).ne'
    exact lt_of_lt_of_le (by simp) (MeasureTheory.measure_mono hsub)
  linarith

/-! ## T20. Integrability of the real-period integrand 1/√F -/

theorem rpow_neg_half_of_neg {y : ℝ} (hy : y < 0) : y ^ (-(1 / 2) : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hy]
  have : (-(1 / 2) : ℝ) * Real.pi = -(Real.pi / 2) := by ring
  rw [this, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

theorem abs_rpow_neg_half_le (x a : ℝ) :
    |x - a| ^ (-(1 / 2) : ℝ) ≤ (x - a) ^ (-(1 / 2) : ℝ) + (a - x) ^ (-(1 / 2) : ℝ) := by
  rcases lt_trichotomy x a with h | h | h
  · rw [abs_of_neg (by linarith), neg_sub, rpow_neg_half_of_neg (y := x - a) (by linarith),
      zero_add]
  · subst h; simp [Real.zero_rpow (by norm_num : (-(1 / 2) : ℝ) ≠ 0)]
  · rw [abs_of_pos (by linarith), rpow_neg_half_of_neg (y := a - x) (by linarith), add_zero]

theorem intervalIntegrable_sub_rpow (a u v : ℝ) :
    IntervalIntegrable (fun x : ℝ => (x - a) ^ (-(1 / 2) : ℝ)) MeasureTheory.volume u v := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (r := (-(1 / 2) : ℝ)) (by norm_num)
    (a := u - a) (b := v - a)).comp_sub_right a
  simpa using h

theorem intervalIntegrable_rsub_rpow (a u v : ℝ) :
    IntervalIntegrable (fun x : ℝ => (a - x) ^ (-(1 / 2) : ℝ)) MeasureTheory.volume u v := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (r := (-(1 / 2) : ℝ)) (by norm_num)
    (a := a - u) (b := a - v)).comp_sub_left a
  simpa using h

theorem three_prod_bound (d1 d2 d3 δ : ℝ) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (hδ : 0 < δ)
    (h12 : δ ≤ d1 + d2) (h13 : δ ≤ d1 + d3) (h23 : δ ≤ d2 + d3) :
    (δ / 2) ^ 2 * min (δ / 2) (min (min d1 d2) d3) ≤ d1 * d2 * d3 := by
  set m := min (δ / 2) (min (min d1 d2) d3) with hm
  have hm0 : m ≤ δ / 2 := min_le_left _ _
  have hm1 : m ≤ d1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm2 : m ≤ d2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm3 : m ≤ d3 := (min_le_right _ _).trans (min_le_right _ _)
  have hq : 0 ≤ (δ / 2) ^ 2 := by positivity
  by_cases c1 : d1 < δ / 2
  · have e2 : δ / 2 ≤ d2 := by linarith
    have e3 : δ / 2 ≤ d3 := by linarith
    calc (δ / 2) ^ 2 * m ≤ (δ / 2) ^ 2 * d1 := mul_le_mul_of_nonneg_left hm1 hq
      _ = d1 * ((δ / 2) * (δ / 2)) := by ring
      _ ≤ d1 * (d2 * d3) := mul_le_mul_of_nonneg_left
          (mul_le_mul e2 e3 (by positivity) h2) h1
      _ = d1 * d2 * d3 := by ring
  by_cases c2 : d2 < δ / 2
  · have e1 : δ / 2 ≤ d1 := by linarith
    have e3 : δ / 2 ≤ d3 := by linarith
    calc (δ / 2) ^ 2 * m ≤ (δ / 2) ^ 2 * d2 := mul_le_mul_of_nonneg_left hm2 hq
      _ = d2 * ((δ / 2) * (δ / 2)) := by ring
      _ ≤ d2 * (d1 * d3) := mul_le_mul_of_nonneg_left
          (mul_le_mul e1 e3 (by positivity) h1) h2
      _ = d1 * d2 * d3 := by ring
  by_cases c3 : d3 < δ / 2
  · have e1 : δ / 2 ≤ d1 := by linarith
    have e2 : δ / 2 ≤ d2 := by linarith
    calc (δ / 2) ^ 2 * m ≤ (δ / 2) ^ 2 * d3 := mul_le_mul_of_nonneg_left hm3 hq
      _ = d3 * ((δ / 2) * (δ / 2)) := by ring
      _ ≤ d3 * (d1 * d2) := mul_le_mul_of_nonneg_left
          (mul_le_mul e1 e2 (by positivity) h1) h3
      _ = d1 * d2 * d3 := by ring
  push_neg at c1 c2 c3
  calc (δ / 2) ^ 2 * m ≤ (δ / 2) ^ 2 * (δ / 2) := mul_le_mul_of_nonneg_left hm0 hq
    _ = (δ / 2) * (δ / 2) * (δ / 2) := by ring
    _ ≤ d1 * d2 * d3 := mul_le_mul (mul_le_mul c1 c2 (by positivity) h1) c3 (by positivity)
        (mul_nonneg h1 h2)

/-- Over ℂ the 2-division cubic of a curve with Δ ≠ 0 factors with three distinct roots. -/
theorem psi2Sq_three_roots (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    ∃ x y z : ℂ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ t : ℝ,
      ((W.Ψ₂Sq.eval t : ℝ) : ℂ) = 4 * ((t : ℂ) - x) * ((t : ℂ) - y) * ((t : ℂ) - z) := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hsplit : (W.twoTorsionPolynomial.toPoly.map Complex.ofRealHom).Splits :=
    IsAlgClosed.splits _
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := Complex.ofRealHom) ha).mp hsplit
  have hd : W.twoTorsionPolynomial.discr ≠ 0 := by
    rw [WeierstrassCurve.twoTorsionPolynomial_discr]; exact mul_ne_zero (by norm_num) hΔ
  obtain ⟨hxy, hxz, hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp hd
  refine ⟨x, y, z, hxy, hxz, hyz, fun t => ?_⟩
  have hp := Cubic.eq_prod_three_roots ha h3
  have he := congrArg (Polynomial.eval (t : ℂ)) hp
  rw [Cubic.map_toPoly, Polynomial.eval_map, show (t : ℂ) = Complex.ofRealHom t from rfl,
    Polynomial.eval₂_at_apply] at he
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X] at he
  rw [WeierstrassCurve.Ψ₂Sq_eq]
  have h4 : Complex.ofRealHom W.twoTorsionPolynomial.a = 4 := by
    simp [WeierstrassCurve.twoTorsionPolynomial]
  rw [h4] at he
  exact he

theorem rpow_neg_half_nonneg (y : ℝ) : 0 ≤ y ^ (-(1 / 2) : ℝ) := by
  rcases lt_or_ge y 0 with h | h
  · rw [rpow_neg_half_of_neg h]
  · exact Real.rpow_nonneg h _

theorem inv_sqrt_eq_rpow {v : ℝ} (hv : 0 ≤ v) : (√v)⁻¹ = v ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hv]

theorem psi2Sq_tails (W : WeierstrassCurve ℝ) :
    ∃ R, 1 < R ∧ (∀ t, R < t → t ^ 3 ≤ W.Ψ₂Sq.eval t) ∧ (∀ t, t < -R → W.Ψ₂Sq.eval t < 0) := by
  set S := |W.b₂| + 2 * |W.b₄| + |W.b₆| with hS
  have hS0 : 0 ≤ S := by positivity
  have key : ∀ u : ℝ, 1 + S < u →
      |W.b₂| * u ^ 2 + 2 * |W.b₄| * u + |W.b₆| ≤ S * u ^ 2 ∧ S * u ^ 2 ≤ u ^ 3 := by
    intro u hu
    have hu1 : 1 ≤ u := by linarith
    have hu2 : u ≤ u ^ 2 := by nlinarith
    have hu3 : 1 ≤ u ^ 2 := by nlinarith
    have a4 : 2 * |W.b₄| * u ≤ 2 * |W.b₄| * u ^ 2 :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    have a6 : |W.b₆| ≤ |W.b₆| * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hu3 (abs_nonneg W.b₆); linarith
    refine ⟨by rw [hS]; nlinarith, ?_⟩
    have : S ≤ u := by linarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg u)
    nlinarith
  refine ⟨2 + S, by linarith, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have ht0 : 0 < t := by linarith
    obtain ⟨k1, k2⟩ := key t (by linarith)
    have b2 : -(|W.b₂| * t ^ 2) ≤ W.b₂ * t ^ 2 :=
      by have := mul_le_mul_of_nonneg_right (neg_abs_le W.b₂) (sq_nonneg t); linarith
    have b4 : -(2 * |W.b₄| * t) ≤ 2 * W.b₄ * t :=
      by have := mul_le_mul_of_nonneg_right (neg_abs_le W.b₄) ht0.le; linarith
    have b6 : -|W.b₆| ≤ W.b₆ := neg_abs_le _
    nlinarith
  · simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hs0 : 0 < -t := by linarith
    obtain ⟨k1, k2⟩ := key (-t) (by linarith)
    have b2 : W.b₂ * t ^ 2 ≤ |W.b₂| * (-t) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (le_abs_self W.b₂) (sq_nonneg t); nlinarith
    have b4 : 2 * W.b₄ * t ≤ 2 * |W.b₄| * (-t) := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le W.b₄) hs0.le; linarith
    have b6 : W.b₆ ≤ |W.b₆| := le_abs_self _
    have hcube : t ^ 3 = -((-t) ^ 3) := by ring
    have hpos : 0 < (-t) ^ 3 := by positivity
    nlinarith

/-- **The real-period integrand 1/√F is integrable on ℝ** for every real curve with Δ ≠ 0. -/
theorem realPeriodIntegrand_integrable (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    MeasureTheory.Integrable W.realPeriodIntegrand := by
  open MeasureTheory in
  obtain ⟨x, y, z, hxy, hxz, hyz, hfac⟩ := psi2Sq_three_roots W hΔ
  obtain ⟨R, hR1, hright, hleft⟩ := psi2Sq_tails W
  have hmeas : Measurable W.realPeriodIntegrand := by
    unfold WeierstrassCurve.realPeriodIntegrand
    exact (Real.continuous_sqrt.comp (Polynomial.continuous _)).measurable.inv
  set δ := min (min ‖x - y‖ ‖x - z‖) ‖y - z‖ with hδdef
  have hδ : 0 < δ := lt_min (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxz))) (norm_pos_iff.mpr (sub_ne_zero.mpr hyz))
  let g : ℝ → ℝ := fun t => δ⁻¹ * ((√(δ / 2))⁻¹ +
    (((t - x.re) ^ (-(1 / 2) : ℝ) + (x.re - t) ^ (-(1 / 2) : ℝ)) +
     ((t - y.re) ^ (-(1 / 2) : ℝ) + (y.re - t) ^ (-(1 / 2) : ℝ)) +
     ((t - z.re) ^ (-(1 / 2) : ℝ) + (z.re - t) ^ (-(1 / 2) : ℝ))))
  -- pointwise bound away from the three real parts
  have hbound : ∀ t, t ≠ x.re → t ≠ y.re → t ≠ z.re → W.realPeriodIntegrand t ≤ g t := by
    intro t htx hty htz
    have hg0 : 0 ≤ g t := by
      simp only [g]
      exact mul_nonneg (inv_nonneg.mpr hδ.le) (add_nonneg (by positivity)
        (add_nonneg (add_nonneg (add_nonneg (rpow_neg_half_nonneg _) (rpow_neg_half_nonneg _))
          (add_nonneg (rpow_neg_half_nonneg _) (rpow_neg_half_nonneg _)))
          (add_nonneg (rpow_neg_half_nonneg _) (rpow_neg_half_nonneg _))))
    unfold WeierstrassCurve.realPeriodIntegrand
    by_cases hF : W.Ψ₂Sq.eval t ≤ 0
    · rw [Real.sqrt_eq_zero'.mpr hF, inv_zero]; exact hg0
    push_neg at hF
    set d1 := ‖(t : ℂ) - x‖
    set d2 := ‖(t : ℂ) - y‖
    set d3 := ‖(t : ℂ) - z‖
    have hFeq : W.Ψ₂Sq.eval t = 4 * (d1 * d2 * d3) := by
      have h := congrArg (‖·‖) (hfac t)
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat] at h
      rw [abs_of_pos hF] at h
      rw [h]; ring
    have tri : ∀ u v : ℂ, ‖u - v‖ ≤ ‖(t : ℂ) - u‖ + ‖(t : ℂ) - v‖ := fun u v => by
      have := norm_sub_le ((t : ℂ) - v) ((t : ℂ) - u)
      rw [show (t : ℂ) - v - ((t : ℂ) - u) = u - v by ring] at this
      linarith [norm_sub_rev (t : ℂ) u]
    have h12 : δ ≤ d1 + d2 := (min_le_left _ _).trans ((min_le_left _ _).trans (tri x y))
    have h13 : δ ≤ d1 + d3 := (min_le_left _ _).trans ((min_le_right _ _).trans (tri x z))
    have h23 : δ ≤ d2 + d3 := (min_le_right _ _).trans (tri y z)
    have hprod := three_prod_bound d1 d2 d3 δ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hδ
      h12 h13 h23
    set μ := min (δ / 2) (min (min d1 d2) d3) with hμ
    have hpos3 : 0 < d1 * d2 * d3 := by nlinarith
    have hn1 : 0 ≤ d1 := norm_nonneg _
    have hn2 : 0 ≤ d2 := norm_nonneg _
    have hn3 : 0 ≤ d3 := norm_nonneg _
    have hd1 : 0 < d1 := by
      by_contra hc; push_neg at hc
      have : d1 = 0 := le_antisymm hc hn1
      rw [this] at hpos3; simp at hpos3
    have hd2 : 0 < d2 := by
      by_contra hc; push_neg at hc
      have : d2 = 0 := le_antisymm hc hn2
      rw [this] at hpos3; simp at hpos3
    have hd3 : 0 < d3 := by
      by_contra hc; push_neg at hc
      have : d3 = 0 := le_antisymm hc hn3
      rw [this] at hpos3; simp at hpos3
    have hμpos : 0 < μ := lt_min (by linarith) (lt_min (lt_min hd1 hd2) hd3)
    -- √F ≥ δ √μ
    have hsq : δ * √μ ≤ √(W.Ψ₂Sq.eval t) := by
      rw [hFeq]
      have : (δ * √μ) ^ 2 ≤ 4 * (d1 * d2 * d3) := by
        rw [mul_pow, Real.sq_sqrt hμpos.le]
        nlinarith
      calc δ * √μ = √((δ * √μ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(4 * (d1 * d2 * d3)) := Real.sqrt_le_sqrt this
    have step1 : (√(W.Ψ₂Sq.eval t))⁻¹ ≤ δ⁻¹ * (√μ)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hsq
    -- (√μ)⁻¹ ≤ sum of the four candidates
    have hre : ∀ (r : ℂ), 0 < |t - r.re| → (√‖(t : ℂ) - r‖)⁻¹ ≤
        (t - r.re) ^ (-(1 / 2) : ℝ) + (r.re - t) ^ (-(1 / 2) : ℝ) := by
      intro r hr
      have hle : |t - r.re| ≤ ‖(t : ℂ) - r‖ := by
        have := Complex.abs_re_le_norm ((t : ℂ) - r)
        simpa using this
      calc (√‖(t : ℂ) - r‖)⁻¹ ≤ (√|t - r.re|)⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt hle)
        _ = |t - r.re| ^ (-(1 / 2) : ℝ) := inv_sqrt_eq_rpow (abs_nonneg _)
        _ ≤ _ := abs_rpow_neg_half_le t r.re
    have e1 := hre x (abs_pos.mpr (sub_ne_zero.mpr htx))
    have e2 := hre y (abs_pos.mpr (sub_ne_zero.mpr hty))
    have e3 := hre z (abs_pos.mpr (sub_ne_zero.mpr htz))
    have n1 := rpow_neg_half_nonneg (t - x.re)
    have n1' := rpow_neg_half_nonneg (x.re - t)
    have n2 := rpow_neg_half_nonneg (t - y.re)
    have n2' := rpow_neg_half_nonneg (y.re - t)
    have n3 := rpow_neg_half_nonneg (t - z.re)
    have n3' := rpow_neg_half_nonneg (z.re - t)
    have n0 : 0 ≤ (√(δ / 2))⁻¹ := by positivity
    have hμsum : (√μ)⁻¹ ≤ (√(δ / 2))⁻¹ +
        (((t - x.re) ^ (-(1 / 2) : ℝ) + (x.re - t) ^ (-(1 / 2) : ℝ)) +
         ((t - y.re) ^ (-(1 / 2) : ℝ) + (y.re - t) ^ (-(1 / 2) : ℝ)) +
         ((t - z.re) ^ (-(1 / 2) : ℝ) + (z.re - t) ^ (-(1 / 2) : ℝ))) := by
      rcases min_choice (δ / 2) (min (min d1 d2) d3) with h | h <;> rw [hμ, h]
      · linarith
      rcases min_choice (min d1 d2) d3 with h' | h' <;> rw [h']
      · rcases min_choice d1 d2 with h'' | h'' <;> rw [h''] <;> linarith
      · linarith
    calc (√(W.Ψ₂Sq.eval t))⁻¹ ≤ δ⁻¹ * (√μ)⁻¹ := step1
      _ ≤ g t := mul_le_mul_of_nonneg_left hμsum (by positivity)
  -- the three pieces
  have hmid : IntegrableOn W.realPeriodIntegrand (Set.Icc (-R) R) := by
    have hgi : IntervalIntegrable g volume (-R) R := by
      simp only [g]
      refine (IntervalIntegrable.const_mul ?_ _)
      refine ((intervalIntegrable_const).add ?_)
      refine (((IntervalIntegrable.add ?_ ?_).add (IntervalIntegrable.add ?_ ?_)).add
        (IntervalIntegrable.add ?_ ?_))
      all_goals first
        | exact intervalIntegrable_sub_rpow _ _ _
        | exact intervalIntegrable_rsub_rpow _ _ _
    have hgi' := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hgi
    refine hgi'.mono' hmeas.aestronglyMeasurable ?_
    have hnot : ∀ᵐ t ∂volume, t ∉ ({x.re, y.re, z.re} : Set ℝ) :=
      Set.Countable.ae_notMem (Set.toFinite _).countable volume
    refine ae_restrict_of_ae ?_
    filter_upwards [hnot] with t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold WeierstrassCurve.realPeriodIntegrand; positivity)]
    exact hbound t ht.1 ht.2.1 ht.2.2
  have hrt : IntegrableOn W.realPeriodIntegrand (Set.Ioi R) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2) : ℝ)) (by norm_num) (by linarith)).mono'
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by simp only [Set.mem_Ioi] at ht; linarith
    have hF := hright t ht
    unfold WeierstrassCurve.realPeriodIntegrand
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (√(W.Ψ₂Sq.eval t))⁻¹ ≤ (√(t ^ 3))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hF)
      _ = t ^ (-(3 / 2) : ℝ) := by
          rw [inv_sqrt_eq_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
          norm_num
  have hlt : IntegrableOn W.realPeriodIntegrand (Set.Iio (-R)) := by
    refine (integrableOn_zero).congr_fun (fun t ht => ?_) measurableSet_Iio
    unfold WeierstrassCurve.realPeriodIntegrand
    rw [Real.sqrt_eq_zero'.mpr (hleft t ht).le, inv_zero]
  have hall : Set.univ = Set.Iio (-R) ∪ Set.Icc (-R) R ∪ Set.Ioi R := by
    ext t
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : t < -R
    · exact Or.inl (Or.inl h1)
    by_cases h2 : t ≤ R
    · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
    · exact Or.inr (by linarith)
  rw [← integrableOn_univ, hall]
  exact (hlt.union hmid).union hrt

/-- **period ≠ 0 over ℚ, given integrability of the real-period integrand.** -/
theorem period_ne_zero_of_integrable (E : Affine ℚ) [E.IsElliptic]
    (hint : ∀ φ : ℚ →+* ℝ,
      MeasureTheory.Integrable ((E : WeierstrassCurve ℚ).map φ).realPeriodIntegrand) :
    (E : WeierstrassCurve ℚ).period ≠ 0 := by
  unfold WeierstrassCurve.period
  refine mul_ne_zero (disc_factor_pos (E : WeierstrassCurve ℚ)).ne' ?_
  rw [Finset.prod_ne_zero_iff]
  intro v _
  have hv : v.IsReal := Subsingleton.elim Rat.infinitePlace v ▸ Rat.isReal_infinitePlace
  rw [dif_pos hv]
  exact (realPeriod_pos _ (hint _)).ne'

/-- **The period of every elliptic curve over ℚ is nonzero.** -/
theorem period_ne_zero (E : Affine ℚ) [E.IsElliptic] : (E : WeierstrassCurve ℚ).period ≠ 0 :=
  period_ne_zero_of_integrable E fun φ => realPeriodIntegrand_integrable _ (by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero φ).mpr (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero)

end FullBSDTower

#print axioms FullBSDTower.NumberField.StrongBSD
#print axioms FullBSDTower.NumberField.bsdQuotient
#print axioms FullBSDTower.residueField_finite
#print axioms FullBSDTower.residueField_card_isPrimePow
#print axioms FullBSDTower.localEulerFactor_isMultiplicative
#print axioms FullBSDTower.LFunction_isMultiplicative
#print axioms FullBSDTower.LFunction_one
#print axioms FullBSDTower.twisted_isMultiplicative
#print axioms FullBSDTower.coeff_one_inv
#print axioms FullBSDTower.abs_local_ap_le
#print axioms FullBSDTower.prime_power_growth
#print axioms FullBSDTower.two_pow_mul_le_sq
#print axioms FullBSDTower.torsion_finite
#print axioms FullBSDTower.order_top_everywhere
#print axioms FullBSDTower.residueField_card_eq
#print axioms FullBSDTower.conv_prime_pow
#print axioms FullBSDTower.prod_vanish
#print axioms FullBSDTower.ofPowerSeries_vanish
#print axioms FullBSDTower.LFunction_prime_pow
#print axioms FullBSDTower.invOfUnit_recurrence
#print axioms FullBSDTower.local_recurrence
#print axioms FullBSDTower.residueField_card_symm
#print axioms FullBSDTower.abs_LFunction_prime_pow_le
#print axioms FullBSDTower.abs_LFunction_le_sq
#print axioms FullBSDTower.LSeriesSummable_of_three_lt
#print axioms FullBSDTower.abscissa_le_three
#print axioms FullBSDTower.LSeries_not_eventually_zero
#print axioms FullBSDTower.order_ne_top
#print axioms FullBSDTower.naiveHeight_eq_mw
#print axioms FullBSDTower.dup_bound
#print axioms FullBSDTower.tate_step
#print axioms FullBSDTower.canonical_spec
#print axioms FullBSDTower.canonicalHeight_nonneg
#print axioms FullBSDTower.canonical_parallelogram
#print axioms FullBSDTower.canonicalHeight_zero
#print axioms FullBSDTower.canonicalHeight_neg
#print axioms FullBSDTower.canonicalHeight_nsmul
#print axioms FullBSDTower.torsion_of_canonicalHeight_eq_zero
#print axioms FullBSDTower.canonical_three
#print axioms FullBSDTower.neronTate_add_left
#print axioms FullBSDTower.neronTate_comm
#print axioms FullBSDTower.neronTate_add_right
#print axioms FullBSDTower.neronTate_self
#print axioms FullBSDTower.neronTate_sum_left
#print axioms FullBSDTower.canonical_lincomb
#print axioms FullBSDTower.quad_shift
#print axioms FullBSDTower.quad_bound
#print axioms FullBSDTower.regulator_ne_zero
#print axioms FullBSDTower.minimalDiscriminant_ne_bot
#print axioms FullBSDTower.disc_factor_pos
#print axioms FullBSDTower.psi2Sq_pos_eventually
#print axioms FullBSDTower.realPeriod_pos
#print axioms FullBSDTower.period_ne_zero_of_integrable
#print axioms FullBSDTower.rpow_neg_half_of_neg
#print axioms FullBSDTower.abs_rpow_neg_half_le
#print axioms FullBSDTower.intervalIntegrable_sub_rpow
#print axioms FullBSDTower.intervalIntegrable_rsub_rpow
#print axioms FullBSDTower.three_prod_bound
#print axioms FullBSDTower.psi2Sq_three_roots
#print axioms FullBSDTower.psi2Sq_tails
#print axioms FullBSDTower.realPeriodIntegrand_integrable
#print axioms FullBSDTower.period_ne_zero
