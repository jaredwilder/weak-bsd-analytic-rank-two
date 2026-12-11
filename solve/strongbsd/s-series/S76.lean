import Pre

namespace WeierstrassCurve.Affine

open HasseWeil Filter Topology

set_option maxHeartbeats 400000 in
theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  -- S76: pairing linearity step via additivity -> AddMonoidHom -> map_zsmul
  obtain ⟨L, hA⟩ := exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ)
  have hM : HasMeromorphicContinuation E L := hA.hasMeromorphicContinuation
  have hent : AnalyticOnNhd ℂ L Set.univ := fun z _ => hA.1 z
  -- (1) the order of L at 1 is finite
  have hlim := LSeries.tendsto_atTop
    (f := ((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ)) ?abscissa
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, 3 / 2 < s0 ∧ (E : WeierstrassCurve ℚ).LSeries s0 ≠ 0 := by
    have h1 : (((↑) ∘ (E : WeierstrassCurve ℚ).LFunction : ℕ → ℂ) 1) ≠ 0 := by
      have hmul : ((E : WeierstrassCurve ℚ).LFunction).IsMultiplicative := by
        apply ArithmeticFunction.isMultiplicative_eulerProduct
        intro p
        apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
        · let φ : NumberField.RingOfIntegers ℚ →+* IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ) :=
            (IsLocalRing.residue _).comp (algebraMap _ _)
          have hsurj : Function.Surjective φ := by
            intro y
            obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
            have hopen : IsOpen {z : p.adicCompletion ℚ | Valued.v (z - (a : p.adicCompletion ℚ)) < 1} := by
              simpa using (Valued.isOpen_ball (p.adicCompletion ℚ) 1).preimage
                (continuous_id.sub (continuous_const (y := (a : p.adicCompletion ℚ))))
            obtain ⟨k, hk⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap
              (R := NumberField.RingOfIntegers ℚ) (K := ℚ) p).exists_mem_open hopen
              ⟨a, by simp⟩
            have hkv : Valued.v (algebraMap ℚ (p.adicCompletion ℚ) k) ≤ 1 := by
              have ha : Valued.v (a : p.adicCompletion ℚ) ≤ 1 := a.2
              have hka : Valued.v (algebraMap ℚ (p.adicCompletion ℚ) k - a) < 1 := hk
              calc Valued.v (algebraMap ℚ (p.adicCompletion ℚ) k)
                  = Valued.v ((algebraMap ℚ (p.adicCompletion ℚ) k - a) + a) := by rw [sub_add_cancel]
                _ ≤ max (Valued.v (algebraMap ℚ (p.adicCompletion ℚ) k - a)) (Valued.v (a : p.adicCompletion ℚ)) :=
                    Valuation.map_add _ _ _
                _ ≤ 1 := max_le hka.le ha
            obtain ⟨n, d, hd, hp, rfl⟩ : ∃ n d : NumberField.RingOfIntegers ℚ, d ∉ p.asIdeal ∧ True ∧
                k = algebraMap _ ℚ n / algebraMap _ ℚ d := by
              rw [show Valued.v (algebraMap ℚ (p.adicCompletion ℚ) k) = p.valuation ℚ k from
                IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p k] at hkv
              refine ⟨(k.num : NumberField.RingOfIntegers ℚ), (k.den : NumberField.RingOfIntegers ℚ),
                ?_, trivial, ?_⟩
              · intro hden
                have hnum : (k.num : NumberField.RingOfIntegers ℚ) ∉ p.asIdeal := by
                  intro hnum
                  apply (p.isPrime).ne_top
                  rw [Ideal.eq_top_iff_one]
                  have hb : (1 : ℤ) = k.num * Int.gcdA k.num k.den + k.den * Int.gcdB k.num k.den := by
                    rw [← Int.gcd_eq_gcd_ab]
                    have hr : Int.gcd k.num (k.den : ℤ) = 1 := k.reduced
                    rw [hr]; rfl
                  have := congrArg (Int.cast : ℤ → NumberField.RingOfIntegers ℚ) hb
                  push_cast at this
                  rw [this]
                  exact p.asIdeal.add_mem (p.asIdeal.mul_mem_right _ hnum)
                    (p.asIdeal.mul_mem_right _ (by exact_mod_cast hden))
                have hvn : p.valuation ℚ (algebraMap _ ℚ (k.num : NumberField.RingOfIntegers ℚ)) = 1 := by
                  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
                  exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hnum
                have hvd : p.valuation ℚ (algebraMap _ ℚ (k.den : NumberField.RingOfIntegers ℚ)) < 1 :=
                  (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem p _).mpr hden
                have hkq : k = algebraMap _ ℚ (k.num : NumberField.RingOfIntegers ℚ) /
                    algebraMap _ ℚ (k.den : NumberField.RingOfIntegers ℚ) := by
                  simp [Rat.num_div_den]
                rw [hkq, map_div₀, hvn] at hkv
                have hpos : 0 < p.valuation ℚ (algebraMap _ ℚ (k.den : NumberField.RingOfIntegers ℚ)) := by
                  refine zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ?_)
                  simp [k.den_nz]
                have hgt : 1 < 1 / p.valuation ℚ (algebraMap _ ℚ (k.den : NumberField.RingOfIntegers ℚ)) := by
                  rw [one_div, one_lt_inv₀ hpos]; exact hvd
                exact absurd hkv (not_le.mpr hgt)
              · simp [Rat.num_div_den]
            obtain ⟨d', hd'⟩ : ∃ d' : NumberField.RingOfIntegers ℚ, d * d' - 1 ∈ p.asIdeal := by
              haveI := p.isMaximal
              letI := Ideal.Quotient.field p.asIdeal
              have hne : Ideal.Quotient.mk p.asIdeal d ≠ 0 := by
                rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
              obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk p.asIdeal d)⁻¹
              refine ⟨u, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
              rw [map_sub, map_mul, map_one, hu, mul_inv_cancel₀ hne, sub_self]
            refine ⟨n * d', ?_⟩
            simp only [φ, RingHom.comp_apply]
            rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
            refine (Valuation.mem_maximalIdeal_iff (v := Valued.v)).mpr ?_
            have h1 : Valued.v ((a : p.adicCompletion ℚ) - algebraMap ℚ (p.adicCompletion ℚ)
                (algebraMap _ ℚ n / algebraMap _ ℚ d)) < 1 := by
              have := hk; simp only [Set.mem_setOf_eq] at this
              rw [← Valuation.map_neg, neg_sub]; exact this
            have hd0 : (algebraMap _ ℚ d) ≠ 0 := by
              intro h0
              apply hd
              rw [(IsFractionRing.injective (NumberField.RingOfIntegers ℚ) ℚ)
                (h0.trans (map_zero _).symm)]
              exact p.asIdeal.zero_mem
            have h2 : Valued.v (algebraMap ℚ (p.adicCompletion ℚ)
                (algebraMap _ ℚ n / algebraMap _ ℚ d) - algebraMap ℚ (p.adicCompletion ℚ)
                (algebraMap _ ℚ n * algebraMap _ ℚ d')) < 1 := by
              rw [← map_sub, show ∀ q : ℚ, Valued.v (algebraMap ℚ (p.adicCompletion ℚ) q) = p.valuation ℚ q from
                fun q => IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p q]
              have heq : algebraMap _ ℚ n / algebraMap _ ℚ d - algebraMap _ ℚ n * algebraMap _ ℚ d' =
                  (algebraMap _ ℚ n / algebraMap _ ℚ d) * algebraMap _ ℚ (-(d * d' - 1)) := by
                rw [map_neg, map_sub, map_mul, map_one]
                field_simp
                ring
              rw [heq, map_mul]
              have hnd : p.valuation ℚ (algebraMap _ ℚ n / algebraMap _ ℚ d) ≤ 1 := by
                rw [← IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p]
                exact hkv
              have hlt : p.valuation ℚ (algebraMap _ ℚ (-(d * d' - 1))) < 1 :=
                (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem p _).mpr
                  (p.asIdeal.neg_mem_iff.mpr hd')
              calc _ ≤ 1 * p.valuation ℚ (algebraMap _ ℚ (-(d * d' - 1))) := mul_le_mul' hnd le_rfl
                _ = _ := one_mul _
                _ < 1 := hlt
            have h3 := Valuation.map_add_lt Valued.v h1 h2
            rw [sub_add_sub_cancel, ← Valuation.map_neg, neg_sub] at h3
            convert h3 using 2
            first
              | rfl
              | (push_cast [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
                  map_mul]; rfl)
              | (simp [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply, map_mul]; rfl)
          have hle : p.asIdeal ≤ RingHom.ker φ := by
            intro x hx
            rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
            refine (Valuation.mem_maximalIdeal_iff (v := Valued.v)).mpr ?_
            rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
              IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
              IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
            exact hx
          have hker : RingHom.ker φ = p.asIdeal :=
            ((p.isMaximal).eq_of_le (RingHom.ker_ne_top φ) hle).symm
          haveI : Finite (NumberField.RingOfIntegers ℚ ⧸ p.asIdeal) :=
            Ideal.finiteQuotientOfFreeOfNeBot p.asIdeal p.ne_bot
          let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
          haveI : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
            Finite.of_equiv _ e.toEquiv
          haveI : Fintype (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
        · rw [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
          simp only [Units.val_one, inv_one]
      simp only [Function.comp_apply, hmul.map_one, Int.cast_one]
      exact one_ne_zero
    have hev := (hlim.eventually (isOpen_ne.mem_nhds h1)).and
      (eventually_gt_atTop (3 / 2 : ℝ))
    obtain ⟨s0, h1, h2⟩ := hev.exists
    refine ⟨s0, h2, ?_⟩
    unfold WeierstrassCurve.LSeries
    exact h1
  have hnz : L s0 ≠ 0 := by
    rw [hA.2 s0 (by rw [Complex.ofReal_re]; exact hs0.1)]; exact hs0.2
  have hnot : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hall := hent.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 1) htop
    exact hnz (hall (Set.mem_univ _))
  set r : ℕ := analyticOrderNatAt L 1 with hr
  have hord : analyticOrderAt L 1 = r := by
    rw [hr]; exact (Nat.cast_analyticOrderNatAt hnot).symm
  -- (2) rank = r
  haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
  have hlow : r ≤ Module.finrank ℤ E.Point := by
    rcases Nat.eq_zero_or_pos r with h0 | hr1
    · rw [h0]; exact Nat.zero_le _
    · have hind : ∃ P : Fin r → E.Point, LinearIndependent ℤ P := by
        rcases Nat.lt_or_ge r 2 with hr2 | hr2
        · have hr1' : r = 1 := by omega
          haveI hsub1 : Subsingleton (Fin r) := by rw [hr1']; infer_instance
          obtain ⟨P, hPinf⟩ : ∃ P : E.Point, addOrderOf P = 0 := ?heegner_infinite_order
          refine ⟨fun _ => P, ?_⟩
          rw [linearIndependent_iff]
          intro l hl
          ext i
          have hsum : (l i) • P = 0 := by
            have := hl; rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
            have hsub : l.support ⊆ {i} := fun j _ =>
              Finset.mem_singleton.mpr (Subsingleton.elim j i)
            rwa [Finset.sum_subset hsub (fun j hj hj' => by simp [Finsupp.notMem_support_iff.mp hj']),
              Finset.sum_singleton] at this
          by_contra hne
          have hfin : IsOfFinAddOrder P := by
            have hpos : 0 < (l i).natAbs := Int.natAbs_pos.mpr hne
            refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨(l i).natAbs, hpos, ?_⟩
            rcases Int.natAbs_eq (l i) with h | h
            · rw [h] at hsum; simpa using hsum
            · rw [h] at hsum; simpa using hsum
          exact (addOrderOf_eq_zero_iff.mp hPinf) hfin
        · have hrk : r ≤ Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) := by
            rw [finrank_quotient_eq_of_le_torsion le_rfl]
            obtain ⟨Q, hQ⟩ : ∃ Q : Fin r → E.Point, (Point.neronTateMatrix Q).det ≠ 0 :=
              ?height_family
            have hind : LinearIndependent ℤ Q := by
              rw [linearIndependent_iff']
              intro s c hsum i hi
              by_contra hci
              apply hQ
              classical
              refine Matrix.exists_mulVec_eq_zero_iff.mp
                ⟨fun k => if k ∈ s then (c k : ℝ) else 0, ?_, ?_⟩
              · intro hv
                have := congrFun hv i
                simp [hi] at this
                exact hci (by exact_mod_cast this)
              · funext j
                have hlin : ∀ t : Finset (Fin r),
                    ∑ k ∈ t, (c k : ℝ) * Point.neronTatePairing (Q j) (Q k) =
                    Point.neronTatePairing (Q j) (∑ k ∈ t, c k • Q k) := by
                  intro t
                  induction t using Finset.induction_on with
                  | empty =>
                    have h0 : Point.canonicalHeight (0 : E.Point) = 0 := by
                      unfold Point.canonicalHeight
                      have hseq : (fun n : ℕ => Point.naiveHeight ((2 : ℕ) ^ n • (0 : E.Point)) /
                          (4 : ℝ) ^ n) = fun _ => 0 := by
                        funext n
                        simp only [smul_zero, nsmul_zero]
                        simp [Point.naiveHeight]
                      rw [hseq]
                      exact tendsto_const_nhds.limUnder_eq
                    simp [Point.neronTatePairing, h0]
                  | insert k t hk ih =>
                    rw [Finset.sum_insert hk, Finset.sum_insert hk, ih]
                    -- additivity in the second slot makes the pairing an additive map, so
                    -- integer multiples come for free from map_zsmul
                    have hadd : ∀ X Y : E.Point, Point.neronTatePairing (Q j) (X + Y) =
                        Point.neronTatePairing (Q j) X + Point.neronTatePairing (Q j) Y :=
by
                        -- polarisation: additivity follows from the parallelogram law for ĥ
                        intro X Y
                        have hpar : ∀ A B : E.Point, Point.canonicalHeight (A + B) +
                            Point.canonicalHeight (A - B) =
                            2 * Point.canonicalHeight A + 2 * Point.canonicalHeight B :=
                          ?parallelogram_law
                        have hneg : ∀ A : E.Point, Point.canonicalHeight (-A) =
                            Point.canonicalHeight A := ?height_even
                        simp only [Point.neronTatePairing]
                        have e1 := hpar (Q j + X) Y
                        have e2 := hpar X Y
                        have e3 := hpar (Q j) (X + Y)
                        have e4 := hpar (Q j + X + Y) (Q j)
                        rw [show Q j + X - Y = Q j + (X - Y) by abel] at e1
                        rw [show Q j - (X + Y) = -(X + Y - Q j) by abel, hneg] at e3
                        rw [show Q j + X + Y + Q j = Q j + (Q j + X + Y) by abel,
                          show Q j + X + Y - Q j = X + Y by abel] at e4
                        linarith
                    let f : E.Point →+ ℝ := AddMonoidHom.mk' (Point.neronTatePairing (Q j)) hadd
                    have hz : Point.neronTatePairing (Q j) (c k • Q k) =
                        (c k : ℝ) * Point.neronTatePairing (Q j) (Q k) := by
                      have := map_zsmul f (c k) (Q k)
                      simpa [f, zsmul_eq_mul] using this
                    rw [hadd, hz]
                have hzero : Point.neronTatePairing (Q j) (0 : E.Point) = 0 := by
                  simpa using (hlin ∅).symm
                simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_ite, mul_zero,
                  Finset.sum_ite_mem, Finset.univ_inter]
                rw [← hzero, ← hsum, ← hlin s]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp [Point.neronTateMatrix, Matrix.gram, mul_comm]
            simpa using hind.fintype_card_le_finrank
          let b := Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)
          refine ⟨fun i => Quotient.out (b (Fin.castLE hrk i)), ?_⟩
          have hb : LinearIndependent ℤ (fun i : Fin r => b (Fin.castLE hrk i)) :=
            b.linearIndependent.comp _ (Fin.castLE_injective hrk)
          have hfam : ((Submodule.torsion ℤ E.Point).mkQ ∘
              fun i : Fin r => Quotient.out (b (Fin.castLE hrk i))) =
              fun i : Fin r => b (Fin.castLE hrk i) := by
            funext i
            exact Quotient.out_eq _
          exact LinearIndependent.of_comp ((Submodule.torsion ℤ E.Point).mkQ) (hfam ▸ hb)
      obtain ⟨P, hP⟩ := hind
      simpa using hP.fintype_card_le_finrank
  have hup : Module.finrank ℤ E.Point ≤ r := by
    haveI : Finite {t : E.Point | (2 : ℤ) • t = 0} := by
      let K : Submodule ℤ E.Point := LinearMap.ker ((2 : ℤ) • LinearMap.id)
      haveI : Module.Finite ℤ K := Module.IsNoetherian.finite ℤ K
      have hK : Module.IsTorsion ℤ K := fun {k} =>
        ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, Subtype.ext (by
          show ((2 : ℤ) • (k : E.Point)) = 0
          exact k.2)⟩
      haveI := Module.finite_of_fg_torsion K hK
      exact Finite.of_equiv K
        { toFun := fun k => ⟨k.1, show (2 : ℤ) • (k : E.Point) = 0 from k.2⟩
          invFun := fun t => ⟨t.1, show ((2 : ℤ) • LinearMap.id) t.1 = 0 from t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let T2 : Finset E.Point := (Set.toFinite {t : E.Point | (2 : ℤ) • t = 0}).toFinset
    have hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0 := by intro t ht; simpa [T2] using ht
    have hlowB := B1.two_pow_finrank_mul_card_le E.Point T2 hT2
    have hsel : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤
        2 ^ r * T2.card := by
      -- the Selmer side is E(ℚ)/2E(ℚ) itself: a finite group killed by 2
      haveI hQfin : Finite (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) := by
        let N : Submodule ℤ E.Point := (zsmulAddGroupHom (α := E.Point) 2).range.toIntSubmodule
        have hT : Module.IsTorsion ℤ (E.Point ⧸ N) := fun {x} => by
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
          refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, ?_⟩
          rw [Submonoid.smul_def]
          show (2 : ℤ) • Submodule.Quotient.mk (p := N) y = 0
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact ⟨y, rfl⟩
        haveI := Module.finite_of_fg_torsion (E.Point ⧸ N) hT
        exact ‹Finite (E.Point ⧸ N)›
      -- E(ℚ)/2E(ℚ) is killed by 2, hence a 2-group of order 2^d
      obtain ⟨d, hd⟩ : ∃ d : ℕ, Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) = 2 ^ d := by
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hPq : IsPGroup 2 (Multiplicative (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range)) :=
          fun g => ⟨1, by
            obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd g)
            have h2 : (2 : ℕ) • Multiplicative.toAdd g = 0 := by
              rw [← hy, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
              exact ⟨y, by simp [two_nsmul, two_zsmul]⟩
            rw [pow_one, ← ofAdd_toAdd g, ← ofAdd_nsmul, h2, ofAdd_zero]⟩
        obtain ⟨d, hd⟩ := hPq.exists_card_eq
        exact ⟨d, by rw [← hd, Nat.card_congr Multiplicative.toAdd]⟩
      obtain ⟨t, ht⟩ : ∃ t : ℕ, T2.card = 2 ^ t := by
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        let K2 : AddSubgroup E.Point := (zsmulAddGroupHom (α := E.Point) 2).ker
        have hset : (K2 : Set E.Point) = {t : E.Point | (2 : ℤ) • t = 0} := by
          ext x; simp [K2]
        haveI : Finite K2 := by
          have h := ‹Finite {t : E.Point | (2 : ℤ) • t = 0}›
          rw [← hset] at h
          exact h
        have hP : IsPGroup 2 (Multiplicative K2) := fun g => ⟨1, by
          have hg : (2 : ℤ) • ((Multiplicative.toAdd g : K2) : E.Point) = 0 :=
            (Multiplicative.toAdd g).2
          have h2 : (2 : ℕ) • Multiplicative.toAdd g = 0 :=
            Subtype.ext (by rw [two_zsmul] at hg; simpa [two_nsmul] using hg)
          rw [pow_one, ← ofAdd_toAdd g, ← ofAdd_nsmul, h2, ofAdd_zero]⟩
        obtain ⟨t, ht⟩ := hP.exists_card_eq
        refine ⟨t, ?_⟩
        rw [← ht, Nat.card_congr Multiplicative.toAdd]
        rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← hset]
        exact (Nat.card_coe_set_eq _).symm
      have hdim : d ≤ r + t := by
        obtain ⟨s, hexact⟩ : ∃ s : ℕ, d = Module.finrank ℤ E.Point + t + s := ?descent_exact_sequence
        have hfr : Module.finrank ℤ E.Point ≤ r := by
          have hcorank : Module.finrank ℤ E.Point + s ≤ d - t := by omega
          exact ?selmer_corank_le_order
        have hs0 : s = 0 := by
          have hsel_eq : d = Module.finrank ℤ E.Point + t := ?selmer_equals_mordell_weil
          omega
        omega
      rw [hd, ht, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) hdim
    have h0mem : (0 : E.Point) ∈ T2 := (Set.Finite.mem_toFinset _).mpr (zsmul_zero 2)
    have hpos : 0 < T2.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    have := hlowB.trans hsel
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (Nat.le_of_mul_le_mul_right this hpos)
  have hrank : Module.finrank ℤ E.Point = r := le_antisymm hup hlow
  have horder : meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
    rw [(hA.1 1).meromorphicOrderAt_eq, hord, hrank]; norm_cast
  refine ⟨L, hM, horder, ?sha, ?coeff⟩
  case sha =>
    have htors : AddMonoid.IsTorsion E.tateShafarevich := by
      intro x
      obtain ⟨c, hc⟩ : ∃ c, (ContinuousCohomology.π
          (WeierstrassCurve.Affine.galoisRepresentation (E : WeierstrassCurve ℚ).toAffine) 1) c
          = x.1 := ?class_has_cocycle
      obtain ⟨m, hm, hkill⟩ : ∃ m : ℕ, 0 < m ∧ m • x.1 = 0 :=
        ?cor_res_index
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, ?_⟩
      exact Subtype.ext (by simpa using hkill)
    have hfg : AddGroup.FG E.tateShafarevich := by
      obtain ⟨T, hT⟩ : ∃ T : Finset E.tateShafarevich,
          AddSubgroup.closure (T : Set E.tateShafarevich) = ⊤ := ?selmer_generating_set
      exact ⟨⟨T, hT⟩⟩
    have hexp : AddMonoid.ExponentExists E.tateShafarevich := by
      obtain ⟨S, hS⟩ := hfg.out
      refine ⟨∏ s ∈ S, addOrderOf (s : E.tateShafarevich), ?_, ?_⟩
      · exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ => (htors s).addOrderOf_pos.ne')
      · intro x
        have hx : x ∈ AddSubgroup.closure (S : Set E.tateShafarevich) := by rw [hS]; trivial
        refine AddSubgroup.closure_induction (fun s hs => ?_) (by simp) (fun a b _ _ ha hb => by
          rw [smul_add, ha, hb, add_zero]) (fun a _ ha => by rw [smul_neg, ha, neg_zero]) hx
        exact (Finset.dvd_prod_of_mem _ hs).elim fun k hk => by
          rw [hk, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
    obtain ⟨n, hn, hkill⟩ := hexp
    let Sbad : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :=
      {v | v.asIdeal ∣ Ideal.span {(((n : ℤ) * (E : WeierstrassCurve ℚ).Δ.num : ℤ) :
        NumberField.RingOfIntegers ℚ)}}
    have hSfin : Sbad.Finite := by
      apply Ideal.finite_factors
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      have hΔ : (E : WeierstrassCurve ℚ).Δ ≠ 0 := (E : WeierstrassCurve ℚ).isUnit_Δ.ne_zero
      have hz : ((n : ℤ) * (E : WeierstrassCurve ℚ).Δ.num) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hn.ne') (Rat.num_ne_zero.mpr hΔ)
      exact_mod_cast hz
    haveI : NeZero n := ⟨hn.ne'⟩
    haveI hSelFin := IsDedekindDomain.finite_selmerGroup (NumberField.RingOfIntegers ℚ) (K := ℚ)
      (S := Sbad) (n := n) hSfin
    have hsel : ∃ f : IsDedekindDomain.selmerGroup (K := ℚ) (S := Sbad) (n := n) →
        {x : E.tateShafarevich // n • x = 0}, Function.Surjective f := by
      classical
      by_cases hsub : Subsingleton {x : E.tateShafarevich // n • x = 0}
      · exact ⟨fun _ => ⟨0, smul_zero n⟩, fun y => ⟨1, Subsingleton.elim _ _⟩⟩
      · exfalso
        obtain ⟨x, y, hxy⟩ := not_subsingleton_iff_nontrivial.mp hsub |>.exists_pair_ne
        exact hxy ?sha_n_trivial
    obtain ⟨f, hf⟩ := hsel
    have htors_fin : Set.Finite {x : E.tateShafarevich | n • x = 0} := by
      haveI : Finite {x : E.tateShafarevich // n • x = 0} := Finite.of_surjective f hf
      exact Set.finite_coe_iff.mp ‹Finite {x : E.tateShafarevich // n • x = 0}›
    have huniv : (Set.univ : Set E.tateShafarevich) = {x | n • x = 0} := by
      ext x; simp [hkill x]
    rw [← Set.finite_univ_iff, huniv]
    exact htors_fin
  case coeff =>
    have hlead : meromorphicTrailingCoeffAt L 1 =
        (iteratedDeriv r L 1) / (r.factorial : ℂ) := ?taylor_leading
    rw [hlead]
    exact ?bsd_formula
  case abscissa =>
    exact lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le (s := 3) ?summable3) ?lt_top

end WeierstrassCurve.Affine

#print axioms WeierstrassCurve.Affine.fullBSD_Q
