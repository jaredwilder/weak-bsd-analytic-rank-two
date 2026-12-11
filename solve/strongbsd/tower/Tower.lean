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
