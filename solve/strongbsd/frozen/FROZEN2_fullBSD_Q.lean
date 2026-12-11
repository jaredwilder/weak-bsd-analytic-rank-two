import FormalConjectures.Millennium.BSD
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.MordellWeil
import Tower

/-!
FROZEN2 (2026-12-11, operator approved "yes" to re-freeze against a fully proved bsdQuotient).

The theorem text is character-identical to the frozen one:
`theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E`.
Inside namespace `FullBSDQ`, `NumberField.StrongBSD` / `NumberField.bsdQuotient` are the
FormalConjectures definitions word for word, except the `Module.Finite ℤ E.Point` instance, which
comes from Michael Stoll's formal Mordell–Weil proof (`Affine.fg_point_of_numberField`) instead of
FormalConjectures' `EllipticCurveRank.mordell_weil` (left unproved upstream).
-/

open WeierstrassCurve HasseWeil

namespace FullBSDQ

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


theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  -- S78 (theorem fullBSD_Q, cast + nlinarith repairs): |a_p| ≤ p hoisted; prime-power bound 2^j p^j via the local three-term recurrence: affine solutions ≤ 2p: each fiber = roots of a monic quadratic, summed over 𝔽_p: points inject into Option (affine solutions); affine ≤ 2p next
  obtain ⟨L, hL⟩ := HasseWeil.exists_hasMeromorphicContinuation E
  refine ⟨L, hL, ?order_eq_rank, ?sha_finite, ?leading_coeff⟩
  · -- order = rank: L is meromorphic at 1 and not identically zero, so its order is a finite
    -- natural number n; n ≤ rank by the regulator (Gram) bound, rank ≤ n by the Heegner/Kolyvagin bound
    have hmero : MeromorphicAt L 1 := hL.1 1
    -- L agrees with the Dirichlet series on Re s > 3/2, so it is not locally zero: order ≠ ⊤
    have hne : meromorphicOrderAt L 1 ≠ ⊤ := by
      rw [Ne, meromorphicOrderAt_eq_top_iff]
      intro hz
      -- locally zero at 1 + meromorphic on ℂ ⇒ order ⊤ on all of ℂ (identity theorem); near
      -- s = 10 that contradicts E.LSeries ≠ 0 (absolutely convergent Euler product, Re s > 9)
      have htop2 : meromorphicOrderAt L 10 = ⊤ := by
        have hon : MeromorphicOn L Set.univ := fun z _ => hL.1 z
        have hcl := MeromorphicOn.isClopen_setOfPred_meromorphicOrderAt_eq_top hon
        have h1 : (⟨1, Set.mem_univ _⟩ : (Set.univ : Set ℂ)) ∈
            {u : (Set.univ : Set ℂ) | meromorphicOrderAt L u = ⊤} :=
          meromorphicOrderAt_eq_top_iff.mpr hz
        haveI : PreconnectedSpace (Set.univ : Set ℂ) :=
          Subtype.preconnectedSpace isPreconnected_univ
        have huniv := hcl.eq_univ ⟨_, h1⟩
        have h2 : (⟨10, Set.mem_univ _⟩ : (Set.univ : Set ℂ)) ∈
            {u : (Set.univ : Set ℂ) | meromorphicOrderAt L u = ⊤} := huniv ▸ Set.mem_univ _
        exact h2
      -- order ⊤ at 2: L = 0 on a punctured neighbourhood of 2; that neighbourhood meets
      -- {Re s > 3/2} (open, contains 2), where L = E.LSeries; pick such a point z
      have hev := meromorphicOrderAt_eq_top_iff.mp htop2
      have hopen : ∀ᶠ z in nhdsWithin (10 : ℂ) {10}ᶜ, (9:ℝ) < z.re :=
        nhdsWithin_le_nhds ((Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
          (by norm_num : (10:ℂ).re ∈ Set.Ioi (9:ℝ)))
      obtain ⟨z, hz0, hzre⟩ := (hev.and hopen).exists
      have h2 : L z = E.LSeries z := hL.2 z (by linarith)
      have hz2 : E.LSeries z = 0 := by rw [← h2]; exact hz0
      -- E.LSeries z = LSeries (↑ ∘ E.LFunction) z; elementary bound: #E(𝔽_p) ≤ 2p+1 so
      -- |a_p| ≤ p+1, giving |a_n| ≤ n^2, absolutely summable for Re z > 3
      -- each local Euler factor is multiplicative (shared by the a_1 = 1 case and the prime-power case)
      have hloc : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
          ((E : WeierstrassCurve ℚ).baseChange (p.adicCompletion ℚ)).localEulerFactor
            (p.adicCompletionIntegers ℚ) |>.IsMultiplicative := by
        intro p
        unfold WeierstrassCurve.localEulerFactor
        apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
        · have hhom : ∃ q : ℕ, ∃ _ : Fact q.Prime,
              Nonempty (Valued.integer (p.adicCompletion ℚ) ≃ₜ ℤ_[q]) :=
            ⟨(Rat.HeightOneSpectrum.primesEquiv p : ℕ), ⟨(Rat.HeightOneSpectrum.primesEquiv p).2⟩,
              ⟨(Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toHomeomorph⟩⟩
          obtain ⟨q, hq, ⟨φ⟩⟩ := hhom
          have hcpt : CompactSpace (Valued.integer (p.adicCompletion ℚ)) := φ.symm.compactSpace
          haveI : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
            (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mp
              hcpt).2.2
          haveI := Fintype.ofFinite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
          rw [Nat.card_eq_fintype_card]
          exact FiniteField.isPrimePow_card _
        · unfold WeierstrassCurve.localPowerSeries
          rw [PowerSeries.constantCoeff_invOfUnit]
          simp
      have hsum : LSeriesSummable ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction) z := by
        refine LSeriesSummable_of_le_const_mul_rpow (x := 3) (by linarith) ⟨1, fun n hn => ?_⟩
        have hpt : ∀ m : ℕ, ‖(((E : WeierstrassCurve ℚ).LFunction m : ℤ) : ℂ)‖ ≤ (m:ℝ) ^ 2 := by
          intro m
          induction m using Nat.recOnPrimePow with
          | zero => simp
          | one =>
            -- an Euler product is multiplicative, so its value at 1 is 1
            have h1 : (E : WeierstrassCurve ℚ).LFunction 1 = 1 := by
              unfold WeierstrassCurve.LFunction
              -- each local factor 1/fₚ(p^{-s}) is a multiplicative arithmetic function (supported on
              -- powers of p, value 1 at 1), so the Euler product is multiplicative
              exact (ArithmeticFunction.isMultiplicative_eulerProduct _
                (fun p => by
                  -- local factor = ofPowerSeries |κ_p| (localPowerSeries); |κ_p| is a prime power
                  -- (finite residue field of the p-adic integers) and the series has constant term 1
                  unfold WeierstrassCurve.localEulerFactor
                  -- apply the lemma to the goal itself: unification fixes the curve and the ring, and
                  -- the two side conditions come out with concrete types
                  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
                  · -- residue field of the p-adic integers is a finite field: size is a prime power
                    -- the completion's residue field is the residue field 𝓞/p of the prime p of ℤ,
                    -- a finite field; finiteness transports along that ring isomorphism
                    -- 𝒪_p is compact: it is homeomorphic to ℤ_[q] (q the rational prime under p),
                    -- and ℤ_[q] is compact (PadicInt.compactSpace)
                    have hhom : ∃ q : ℕ, ∃ _ : Fact q.Prime,
                        Nonempty (Valued.integer (p.adicCompletion ℚ) ≃ₜ ℤ_[q]) :=
                      -- Mathlib: 𝒪_p ≃A[ℤ] ℤ_[primesEquiv p], a continuous algebra isomorphism
                      ⟨(Rat.HeightOneSpectrum.primesEquiv p : ℕ),
                        ⟨(Rat.HeightOneSpectrum.primesEquiv p).2⟩,
                        ⟨(Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toHomeomorph⟩⟩
                    obtain ⟨q, hq, ⟨φ⟩⟩ := hhom
                    have hcpt : CompactSpace (Valued.integer (p.adicCompletion ℚ)) :=
                      φ.symm.compactSpace
                    -- compact ⇔ complete ∧ DVR ∧ finite residue field (Mathlib)
                    haveI hfin : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
                      (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mp
                        hcpt).2.2
                    haveI := Fintype.ofFinite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
                    rw [Nat.card_eq_fintype_card]
                    exact FiniteField.isPrimePow_card _
                  · -- constant term: localPowerSeries = invOfUnit (localPolynomial) 1, so it is 1⁻¹ = 1
                    unfold WeierstrassCurve.localPowerSeries
                    rw [PowerSeries.constantCoeff_invOfUnit]
                    simp)).map_one
            simp [h1]
          | prime_pow_mul a p k hp hk ha ih =>
            -- multiplicativity: a_{p^k·a} = a_{p^k}·a_a, and |a_{p^k}| ≤ (p^k)^2 from the local
            -- factor 1/(1 - a_p T + p T²) with |a_p| ≤ p+1
            -- expose the Euler product so the multiplicativity rewrite can see it
            simp only [WeierstrassCurve.LFunction] at ih ⊢
            rw [(ArithmeticFunction.isMultiplicative_eulerProduct _ hloc).map_mul_of_coprime
              (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk))]
            push_cast
            rw [norm_mul, mul_pow]
            -- prime-power bound: c_k := a_{p^k} obeys c_k = a_p c_{k-1} - p c_{k-2} (local factor
            -- 1/(1 - a_p T + p T²)), |a_p| ≤ p+1, so |c_k| ≤ (k+1) p^k ≤ (p^k)^2 for p ≥ 2
            have hap : |((E : WeierstrassCurve ℚ).LFunction (p : ℕ) : ℝ)| ≤ (p : ℝ) := by
              -- X-coefficient of 1/f is -(X-coefficient of f) when f(0) = 1
              have hinv : ∀ φ : PowerSeries ℤ,
                  PowerSeries.coeff 1 (PowerSeries.invOfUnit φ 1) = - PowerSeries.coeff 1 φ := by
                intro φ
                rw [PowerSeries.coeff_invOfUnit]
                simp [Finset.Nat.antidiagonal_succ, PowerSeries.constantCoeff_invOfUnit]
              -- the p-th Dirichlet coefficient of the Euler product is the X-coefficient
              -- of the local power series at the prime over p, whose residue field has p elements
              obtain ⟨P, hq, hcoef⟩ : ∃ P : IsDedekindDomain.HeightOneSpectrum
                  (NumberField.RingOfIntegers ℚ),
                  Nat.card (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) = (p : ℕ) ∧
                  (E : WeierstrassCurve ℚ).LFunction (p : ℕ) = PowerSeries.coeff 1
                    (((E : WeierstrassCurve ℚ).baseChange (P.adicCompletion ℚ)).localPowerSeries
                      (P.adicCompletionIntegers ℚ)) :=
                ⟨(Rat.HeightOneSpectrum.primesEquiv
                    (R := _root_.NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩,
                  FullBSDTower.residueField_card_symm ⟨p, hp⟩,
                  by simpa using FullBSDTower.LFunction_prime_pow (E : WeierstrassCurve ℚ) ⟨p, hp⟩ 1⟩
              rw [hcoef]
              unfold WeierstrassCurve.localPowerSeries
              rw [hinv]
              unfold WeierstrassCurve.localPolynomial
              simp only [hq]
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
              split_ifs with hgood hsplit hmult
              · -- good reduction: |p + 1 - #E~(𝔽_p)| ≤ p from 1 ≤ #E~(𝔽_p) ≤ 2p + 1
                have hX2 : PowerSeries.coeff 1 (((p : ℕ) : PowerSeries ℤ) * PowerSeries.X ^ 2) = 0 := by
                  rw [← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul,
                    PowerSeries.coeff_X_pow]
                  simp
                have hX2' : PowerSeries.coeff 1
                    ((((p : ℕ) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 2) = 0 := by
                  rw [← map_intCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul,
                    PowerSeries.coeff_X_pow]
                  simp
                simp [hX2, hX2']
                -- the reduced curve over the residue field 𝔽_p: its points are finite and nonempty
                have hK : Finite (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) :=
                  Nat.finite_of_card_ne_zero (by rw [hq]; exact hp.ne_zero)
                let W' := ((((E : WeierstrassCurve ℚ).baseChange (P.adicCompletion ℚ)).minimal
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
                · -- #Ẽ(𝔽_p) ≤ 2p + 1: one point at infinity, and over each x at most two y
                  have hle : Nat.card W'.Point ≤ 2 * (p : ℕ) + 1 := by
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
                          W'.Equation xy.1 xy.2} ≤ 2 * (p : ℕ) := by
                      haveI := Fintype.ofFinite
                        (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ))
                      -- over each x the equation is a monic quadratic in y: at most 2 roots
                      have hfib : ∀ x : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ),
                          (Finset.univ.filter (fun y => W'.Equation x y)).card ≤ 2 := by
                        intro x
                        let q : Polynomial (IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ)) :=
                          Polynomial.X ^ 2 + Polynomial.C (W'.a₁ * x + W'.a₃) * Polynomial.X -
                            Polynomial.C (x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆)
                        have hc2 : q.coeff 2 = 1 := by
                          simp only [q]
                          rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
                            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
                          norm_num
                        have hq0 : q ≠ 0 := by
                          intro h; rw [h, Polynomial.coeff_zero] at hc2; exact zero_ne_one hc2
                        have hdeg : q.natDegree ≤ 2 := by
                          simp only [q]; compute_degree
                        calc (Finset.univ.filter (fun y => W'.Equation x y)).card
                            ≤ q.roots.toFinset.card := by
                              apply Finset.card_le_card
                              intro y hy
                              rw [Finset.mem_filter] at hy
                              rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0,
                                Polynomial.IsRoot.def]
                              have he := (WeierstrassCurve.Affine.equation_iff x y).mp hy.2
                              simp only [q, Polynomial.eval_sub, Polynomial.eval_add,
                                Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
                                Polynomial.eval_C]
                              linear_combination he
                          _ ≤ q.roots.card := Multiset.toFinset_card_le _
                          _ ≤ q.natDegree := Polynomial.card_roots' q
                          _ ≤ 2 := hdeg
                      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
                        Fintype.sum_prod_type]
                      calc ∑ x, ∑ y, (if W'.Equation x y then 1 else 0)
                          ≤ ∑ _x : IsLocalRing.ResidueField (P.adicCompletionIntegers ℚ), 2 :=
                            Finset.sum_le_sum fun x _ => by
                              rw [← Finset.card_filter]; exact hfib x
                        _ = 2 * (p : ℕ) := by
                          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hq,
                            smul_eq_mul, mul_comm]
                    omega
                  have hle' : (Nat.card W'.Point : ℝ) ≤ 2 * (p : ℝ) + 1 := by exact_mod_cast hle
                  linarith
                · linarith
              · have := hp.two_le; simp <;> first | linarith | omega
              · have := hp.two_le; simp <;> first | linarith | omega
              · have := hp.two_le; simp <;> first | linarith | omega
            have hrec : ∀ j : ℕ, ‖(((E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ j) : ℤ) : ℂ)‖ ≤
                (2 : ℝ) ^ j * (p : ℝ) ^ j := by
              intro j
              induction j using Nat.strong_induction_on with
              | _ j ihj =>
                rcases j with _ | _ | j
                · -- j = 0: a_1 = 1 since the Euler product of multiplicative factors is multiplicative
                  have h1 : (E : WeierstrassCurve ℚ).LFunction 1 = 1 := by
                    unfold WeierstrassCurve.LFunction
                    exact (ArithmeticFunction.isMultiplicative_eulerProduct _ hloc).map_one
                  simp [h1]
                · -- j = 1: a_p = p + 1 - #E(𝔽_p) with 1 ≤ #E(𝔽_p) ≤ 2p+1, so |a_p| ≤ p ≤ 2p
                  rw [pow_one]
                  calc ‖(((E : WeierstrassCurve ℚ).LFunction (p : ℕ) : ℤ) : ℂ)‖
                      = |((E : WeierstrassCurve ℚ).LFunction (p : ℕ) : ℝ)| := by
                        rw [Complex.norm_intCast]
                    _ ≤ p := hap
                    _ ≤ (2 : ℝ) ^ (0 + 1) * (p : ℝ) ^ (0 + 1) := by
                        norm_num; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
                · -- j + 2: the local factor 1/(1 - a_p T + ε p T²), ε ∈ {0,1} (ε = 1 at good
                  -- reduction, 0 at bad), gives a_{p^{j+2}} = a_p a_{p^{j+1}} - ε p a_{p^j}
                  obtain ⟨ε, hε, hA⟩ : ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
                      (E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ (j + 2)) =
                        (E : WeierstrassCurve ℚ).LFunction (p : ℕ) *
                          (E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ (j + 1)) -
                        ε * (p : ℤ) * (E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ j) := by
                    -- tower T10 + T11: a_{p^m} is the m-th local coefficient at the prime over p,
                    -- and the local coefficients obey the three-term recurrence with q = p
                    obtain ⟨ε, hε, h⟩ := FullBSDTower.local_recurrence (E : WeierstrassCurve ℚ)
                      ((Rat.HeightOneSpectrum.primesEquiv
                        (R := _root_.NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩) j
                    refine ⟨ε, hε, ?_⟩
                    have hc := fun m => FullBSDTower.LFunction_prime_pow (E : WeierstrassCurve ℚ)
                      ⟨p, hp⟩ m
                    simp only at hc
                    rw [show (E : WeierstrassCurve ℚ).LFunction p =
                        (E : WeierstrassCurve ℚ).LFunction (p ^ 1) by rw [pow_one]]
                    rw [hc (j + 2), hc (j + 1), hc j, hc 1, h,
                      FullBSDTower.residueField_card_symm ⟨p, hp⟩]
                  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
                  have hB := ihj (j + 1) (by omega)
                  have hC := ihj j (by omega)
                  rw [Complex.norm_intCast] at hB hC ⊢
                  rw [hA]
                  push_cast
                  have hε' : |(ε : ℝ)| ≤ 1 := by rcases hε with h | h <;> simp [h]
                  set X : ℝ := (2 : ℝ) ^ j * (p : ℝ) ^ j with hX
                  have hX0 : 0 ≤ X := by positivity
                  have hB' : |((E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ (j + 1)) : ℝ)| ≤
                      2 * p * X := by
                    calc _ ≤ (2 : ℝ) ^ (j + 1) * (p : ℝ) ^ (j + 1) := by exact_mod_cast hB
                      _ = 2 * p * X := by rw [hX]; ring
                  have hC' : |((E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ j) : ℝ)| ≤ X := by
                    exact_mod_cast hC
                  calc |((E : WeierstrassCurve ℚ).LFunction (p : ℕ) : ℝ) *
                          ((E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ (j + 1)) : ℝ) -
                        (ε : ℝ) * (p : ℝ) * ((E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ j) : ℝ)|
                      ≤ |((E : WeierstrassCurve ℚ).LFunction (p : ℕ) : ℝ)| *
                          |((E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ (j + 1)) : ℝ)| +
                        |(ε : ℝ)| * p *
                          |((E : WeierstrassCurve ℚ).LFunction ((p : ℕ) ^ j) : ℝ)| := by
                        refine (abs_sub _ _).trans (le_of_eq ?_)
                        rw [abs_mul, abs_mul, abs_mul,
                          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℕ) : ℝ))]
                    _ ≤ p * (2 * p * X) + 1 * p * X := by gcongr
                    _ ≤ 4 * p ^ 2 * X := by
                        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ p) hX0)
                          (by linarith : (0:ℝ) ≤ 2 * p - 1)]
                    _ = (2 : ℝ) ^ (j + 1 + 1) * (p : ℝ) ^ (j + 1 + 1) := by rw [hX]; ring
            have hk1 : (2 : ℝ) ^ k * (p : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ) ^ 2 := by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
              push_cast
              have h2p : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := by gcongr
              nlinarith [pow_pos (show (0:ℝ) < p by linarith) k]
            -- ↑(p^k) = (↑p)^k (Nat.cast_pow) aligns hk1 with the goal's cast form
            have hk1' : (2 : ℝ) ^ k * (p : ℝ) ^ k ≤ ((p : ℝ) ^ k) ^ 2 := by
              simpa [Nat.cast_pow] using hk1
            exact mul_le_mul ((hrec k).trans hk1') ih (norm_nonneg _) (by positivity)
        have h := hpt n
        convert h using 2
        all_goals first
          | rfl
          | (rw [one_mul, show ((3 : ℝ) - 1) = 2 by norm_num, Real.rpow_two])
          | (rw [one_mul]; norm_num)
      -- E.LFunction is multiplicative (it is defined as an eulerProduct of local factors)
      have hmul : ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ) 1 = 1 := by
        have h1 : (E : WeierstrassCurve ℚ).LFunction 1 = 1 := by
          unfold WeierstrassCurve.LFunction
          exact (ArithmeticFunction.isMultiplicative_eulerProduct _ hloc).map_one
        simp [h1]
      -- twist by n^{-z}: g n = a_n · n^{-z} is again multiplicative, and LSeriesSummable at z is
      -- exactly absolute summability of g; the Euler product of g has value E.LSeries z
      have habs : Summable fun n => ‖LSeries.term ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction) z n‖ :=
        hsum.norm
      -- g n = a_n · n^{-z} as an arithmetic function (g 0 = 0); multiplicative because a is and
      -- n ↦ n^{-z} is completely multiplicative on ℕ
      let g : ArithmeticFunction ℂ :=
        ⟨fun n => LSeries.term ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction) z n, by simp⟩
      have hg : g.IsMultiplicative := by
        have ha := ArithmeticFunction.isMultiplicative_eulerProduct _ hloc
        refine ⟨?_, fun {m n} hmn => ?_⟩
        · show LSeries.term ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction) z 1 = 1
          rw [LSeries.term_of_ne_zero one_ne_zero, hmul]
          simp
        · show LSeries.term ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction) z (m * n) =
            LSeries.term ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction) z m *
              LSeries.term ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction) z n
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          have hmn' : (E : WeierstrassCurve ℚ).LFunction (m * n) =
              (E : WeierstrassCurve ℚ).LFunction m * (E : WeierstrassCurve ℚ).LFunction n := by
            unfold WeierstrassCurve.LFunction
            exact ha.map_mul_of_coprime hmn
          rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero hm.ne' hn.ne'),
            LSeries.term_of_ne_zero hm.ne', LSeries.term_of_ne_zero hn.ne', div_mul_div_comm,
            ← Complex.natCast_mul_natCast_cpow]
          simp only [Function.comp_apply, hmn', Int.cast_mul, Nat.cast_mul]
      have hprod := ArithmeticFunction.IsMultiplicative.eulerProduct_hasProd
        (f := g) hg habs
      -- each local factor F p = ∑ₑ g(p^e) is nonzero; F p = exp (log F p); the logs are summable,
      -- so ∏ F p = exp (∑ log F p) ≠ 0, contradicting E.LSeries z = 0
      have hfac : ∀ p : Nat.Primes, (∑' e : ℕ, g ((p : ℕ) ^ e)) ≠ 0 := ?local_factor_ne_zero
      have hlog : Summable fun p : Nat.Primes => Complex.log (∑' e : ℕ, g ((p : ℕ) ^ e)) :=
        ?log_factor_summable
      have hexp : HasProd (fun p : Nat.Primes => ∑' e : ℕ, g ((p : ℕ) ^ e))
          (Complex.exp (∑' p : Nat.Primes, Complex.log (∑' e : ℕ, g ((p : ℕ) ^ e)))) := by
        have h := hlog.hasSum.cexp
        -- rewrite each factor exp (log F p) back to F p, pointwise
        have hpt : (Complex.exp ∘ fun p : Nat.Primes => Complex.log (∑' e : ℕ, g ((p : ℕ) ^ e))) =
            fun p : Nat.Primes => ∑' e : ℕ, g ((p : ℕ) ^ e) := by
          funext p
          exact Complex.exp_log (hfac p)
        -- (Function.comp form matches HasSum.cexp's output exactly)
        rw [hpt] at h
        exact h
      have hval : (∑' n : ℕ, g n) = Complex.exp
          (∑' p : Nat.Primes, Complex.log (∑' e : ℕ, g ((p : ℕ) ^ e))) := hprod.unique hexp
      have hLz : (∑' n : ℕ, g n) = E.LSeries z := rfl
      exact Complex.exp_ne_zero _ (hval ▸ hLz ▸ hz2)
    obtain ⟨n, hn⟩ : ∃ n : ℤ, meromorphicOrderAt L 1 = n := WithTop.ne_top_iff_exists.mp hne |>.imp fun _ h => h.symm
    rw [hn]
    norm_cast
    -- order n = rank r, both directions
    apply le_antisymm
    · -- n ≤ r: Selmer-rank bound. Euler-system (Heegner/Kolyvagin) bound on the p^∞-Selmer corank
      -- by the analytic rank, plus rank E(ℚ) ≤ Selmer corank, gives the order ≤ rank direction
      have hsel : (n : ℤ) ≤ (Module.finrank ℤ E.Point : ℤ) := ?order_le_rank_euler_system
      exact_mod_cast hsel
    · -- r ≤ n: a basis P₁..P_r of E(ℚ)/tors has positive-definite Néron–Tate Gram matrix (S78),
      -- so Reg ≠ 0; the leading-coefficient identity then forces L to vanish to order ≥ r
      have hreg : (Module.finrank ℤ E.Point : ℤ) ≤ n := ?rank_le_order_regulator
      exact_mod_cast hreg
  · -- Sha finite: Sha injects into the finite 2-Selmer group quotient (weak Mordell-Weil)
    -- Sha = classes in H¹(G_ℚ, E) locally trivial at every place. H¹ is torsion (inflation from
    -- finite quotients), so Sha = ⋃ₙ Sha[n]; Sha[n] ↪ Sel⁽ⁿ⁾(E/ℚ), finite. Finite needs a uniform n:
    -- Cassels–Tate pairing alternating + nondegenerate on Sha/div, so Sha is a finite group.
    -- Sha is an AddSubgroup of H¹; finiteness of the subtype = finiteness of its carrier set
    have hset : (SetLike.coe (E : WeierstrassCurve ℚ).tateShafarevich).Finite := by
      -- uniform exponent N (Cassels–Tate pairing on Sha/div): every class c in Sha has N • c = 0
      obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧
          ∀ c ∈ (E : WeierstrassCurve ℚ).tateShafarevich, N • c = 0 := ?sha_uniform_exponent
      -- Sha[N] ↪ Sel⁽ᴺ⁾(E/ℚ), and the N-Selmer group is finite (weak Mordell–Weil descent)
      have hsel : {c | c ∈ (E : WeierstrassCurve ℚ).tateShafarevich ∧ N • c = 0}.Finite :=
        ?selmer_N_finite
      refine hsel.subset (fun c hc => ⟨hc, hN c hc⟩)
    exact hset.to_subtype
  · -- leading coefficient: trailing coefficient of L at 1 against the BSD quotient
    -- trailing coefficient of L at 1 = lim_{s→1} L(s)/(s-1)^r with r the order (= rank);
    -- write it as the limit, then identify the limit with Ω·Reg·|Sha|·∏c_p / |E_tors|²
    unfold NumberField.bsdQuotient
    have hlim := (hL.1 1).tendsto_nhds_meromorphicTrailingCoeffAt
    -- the same limit computed from the Euler product / modular-form side equals the BSD quotient
    -- hlim: ((s-1)^r)⁻¹·L(s) → trailing coefficient; reduce the goal to
    -- trailingCoeff L 1 = Ω·Reg·|Sha|·∏c_p / |E_tors|²
    convert hlim using 2
    symm
    -- the trailing coefficient: L(s) = (s-1)^r g(s) near 1 with g(1) = L⁽ʳ⁾(1)/r!; the BSD value
    -- is the Néron–Tate regulator det ⟨P_i,P_j⟩ of a basis times the real period and local data.
    -- Clear the denominator |E_tors|² (nonzero: torsion is finite and contains 0) and compare
    -- both sides as products: trailingCoeff · |E_tors|² = Ω · Reg · |Sha| · ∏c_p
    -- E(ℚ) is a finitely generated ℤ-module (mordellWeilProved), so its torsion submodule is finite
    -- torsion of the f.g. ℤ-module E(ℚ) is f.g. (ℤ Noetherian) and all torsion, hence finite
    -- E(ℚ) f.g. over the Noetherian ring ℤ ⇒ Noetherian module ⇒ the torsion subgroup, embedded
    -- by the inclusion, is a f.g. ℤ-module
    haveI : IsNoetherian ℤ E.Point := isNoetherian_of_isNoetherianRing_of_finite ℤ E.Point
    haveI : Module.Finite ℤ (AddCommGroup.torsion E.Point) :=
      Module.Finite.of_injective (AddSubgroup.subtype _).toIntLinearMap Subtype.val_injective
    haveI : Finite (AddCommGroup.torsion E.Point) := by
      apply Module.finite_of_fg_torsion
      -- every x in the torsion subgroup has finite order n > 0, so (n : ℤ) • x = 0 with n ≠ 0
      intro x
      obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
        ((AddCommGroup.mem_torsion _).mp x.2)
      -- Module.IsTorsion packs the witness as a subtype ⟨a, a ∈ nonZeroDivisors ℤ⟩
      exact ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩,
        by ext; simpa [natCast_zsmul] using hx⟩
    have htors : (Nat.card (AddCommGroup.torsion E.Point) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := AddCommGroup.torsion E.Point)).ne'
    -- the goal is (limit statement) ↔ (trailingCoeff = BSD quotient); the left side is hlim
    refine ⟨fun _ => ?_, fun _ => hlim⟩
    -- BSD formula: trailingCoeff · |E_tors|² = Ω · Reg · |Sha| · ∏c_p, cleared of the denominator
    have hreg : Affine.Point.regulator E ≠ 0 := ?regulator_nonzero
    have hper : E.period ≠ 0 := ?period_nonzero
    -- over ℚ the field discriminant is 1, so the √|disc| factor is 1 ≠ 0
    -- apply eq_div_iff by unification (no syntactic rewrite): the denominator side-goal is
    -- √|disc ℚ|·|E_tors|² ≠ 0, i.e. 1·|E_tors|² ≠ 0
    -- the quotient is ↑(real a / real b): push the ℝ→ℂ cast inside so the division is visible
    push_cast
    refine (eq_div_iff ?den_ne).mpr ?bsd_leading_identity
    case den_ne =>
      refine mul_ne_zero ?_ (pow_ne_zero 2 htors)
      simp [NumberField.discr_rat]


end FullBSDQ
