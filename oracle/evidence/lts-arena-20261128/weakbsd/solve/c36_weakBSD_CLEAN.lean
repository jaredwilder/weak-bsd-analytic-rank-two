import FormalConjectures.WeakBSDPriv.E32Close
/- kbk process round 4: transplant E32's local pieces to 36a1 (y^2 = x^3 + 1) against the cached close. -/
open IsDedekindDomain IsDiscreteValuationRing

def C36Q : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

theorem C36Q_Δ : C36Q.Δ = -432 := by
  simp [C36Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

instance C36_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C36Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, 0, 1⟩, by
    ext <;> simp [C36Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩

theorem C36_good_away_from_6 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C36Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm432 : ((-432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h; apply h432; have := w.asIdeal.neg_mem h; push_cast at this ⊢; simpa using this
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C36Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ]
    have := dvr_val_unit w hm432
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm


/- /solve run 7 step 2 (/thinkbigger): the reduction count at every prime p >= 5 is the ZMod p count + 1. -/
open WeierstrassCurve IsDedekindDomain in
theorem C36_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((C36Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
        ∈ w.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem h' with h2' | h3'
    · exact hodd (w.isPrime.mem_of_pow_mem 4 h2')
    · exact h3n (w.isPrime.mem_of_pow_mem 3 h3')
  have hgood := C36_good_away_from_6 w h432
  have hm432 : ((-432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h; apply h432; have := w.asIdeal.neg_mem h; push_cast at this ⊢; simpa using this
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, 0, 1⟩
  have hEq : W'.baseChange K = C36Q.baseChange K := by
    ext <;> simp [W', C36Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, 1⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map]
  have h64p : (-432 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 4 * 3 ^ 3 : ℕ) : ZMod p) = 0 := by
      have : (432 : ZMod p) = 0 := by simpa using congrArg Neg.neg h
      push_cast; norm_num; exact this
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = -432 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((C36Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ]
    simpa using dvr_val_unit w hm432
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((C36Q.baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
  try (constructor <;> intro h <;> linear_combination h)

open Finset

def c36 (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)).sum (fun ab => ab.1)

theorem c36_inert (p : ℕ) (h3 : p % 3 = 2) : c36 p = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, h2, _⟩ := hab
  exfalso
  have e : (ab.1 ^ 2 + 3 * ab.2 ^ 2) % 3 = 1 := by
    simp [pow_two, Int.add_emod, Int.mul_emod, h2]
  rw [h1] at e
  omega

theorem cbrt_inert (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) (x : ZMod p) :
    (x ^ 3) ^ (2 * (p / 3) + 1) = x := by
  have hp' : 2 * p - 1 = 3 * (2 * (p / 3) + 1) := by omega
  rw [← pow_mul, ← hp']
  have h1 : x ^ p = x := ZMod.pow_card x
  have h2 : 2 * p - 1 = p + (p - 1) := by have := hp.out.two_le; omega
  rw [h2, pow_add, h1]
  have h3' : x * x ^ (p - 1) = x ^ p := by
    rw [← pow_succ']; congr 1; have := hp.out.two_le; omega
  rw [h3', h1]

theorem card_inert (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card = p := by
  set e := 2 * (p / 3) + 1
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    intro a b h
    have := congrArg (fun z => z ^ e) h
    simp only at this
    rwa [cbrt_inert p h3, cbrt_inert p h3] at this
  have hsurj := Finite.injective_iff_surjective.mp hinj
  have hcb : ∀ z : ZMod p, (z ^ e) ^ 3 = z := by
    intro z
    obtain ⟨w, rfl⟩ := hsurj z
    simp only
    rw [cbrt_inert p h3]
  have hset : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)
      = univ.image (fun y : ZMod p => ((y ^ 2 - 1) ^ e, y)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨y, ?_, rfl⟩
      rw [show y ^ 2 - 1 = x ^ 3 by rw [h]; ring, cbrt_inert p h3]
    · rintro ⟨y', h1, rfl⟩
      rw [← h1, hcb]; ring
  rw [hset, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_univ, ZMod.card]

theorem c36_prime_inert (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 2) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  rw [c36_inert p h3, card_inert p h3]; ring


theorem c36_exists_gen (p : ℕ) [hp : Fact p.Prime] : ∃ γ : ZMod p, γ ^ (p - 1) = 1 ∧
    (∀ i j, i < p - 1 → j < p - 1 → γ ^ i = γ ^ j → i = j) ∧
    ∀ f : ZMod p → ℤ, ∑ s, f s = f 0 + ∑ k ∈ range (p - 1), f (γ ^ k) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨(g : ZMod p), ?_, ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one]; rfl
  · intro i j hi hj h
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at h
    have := pow_injOn_Iio_orderOf (x := g) (by rw [hord]; exact hi) (by rw [hord]; exact hj)
      (Units.ext h)
    exact this
  · intro f
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    congr 1
    symm
    apply Finset.sum_nbij (fun k => (g : ZMod p) ^ k)
    · intro k _
      simp only [mem_erase, mem_univ, and_true]
      exact pow_ne_zero _ (Units.ne_zero g)
    · intro i hi j hj h
      simp only [coe_range, Set.mem_Iio] at hi hj
      simp only at h
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at h
      exact pow_injOn_Iio_orderOf (x := g) (by rw [hord]; exact hi) (by rw [hord]; exact hj)
        (Units.ext h)
    · intro s hs
      simp only [coe_erase, coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
        true_and] at hs
      have hmem : Units.mk0 s hs ∈ Finset.image (fun i => g ^ i) (range (orderOf g)) := by
        rw [IsCyclic.image_range_orderOf hg]; exact mem_univ _
      obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp hmem
      refine ⟨k, by rw [← hord]; simpa using hk, ?_⟩
      simp only
      rw [← Units.val_pow_eq_pow_val, hk']; rfl
    · intro k _; rfl

theorem c36_shift3 (F : ℕ → ℤ) (hF : ∀ k, F (k + 3) = F k) : ∀ m x, F (3 * m + x) = F x := by
  intro m
  induction m with
  | zero => intro x; simp
  | succ n ih => intro x; rw [show 3 * (n + 1) + x = (3 * n + x) + 3 by ring, hF, ih]

theorem c36_sum_period3 (F : ℕ → ℤ) (hF : ∀ k, F (k + 3) = F k) (m : ℕ) :
    ∑ k ∈ range (3 * m), F k = m * (F 0 + F 1 + F 2) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 3 by ring, Finset.sum_range_add, ih]
    simp [Finset.sum_range_succ, c36_shift3 F hF]
    push_cast; ring

theorem c36_sum_periodm (F : ℕ → ℤ) (m : ℕ) (hF : ∀ k, F (k + m) = F k) :
    ∑ k ∈ range (3 * m), F k = 3 * ∑ k ∈ range m, F k := by
  rw [show 3 * m = m + m + m by ring, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∀ x, F (m + x) = F x := fun x => by rw [add_comm]; exact hF x
  have h2 : ∀ x, F (m + m + x) = F x := fun x => by
    rw [show m + m + x = (x + m) + m by ring, hF, hF]
  simp only [h1, h2]; ring

noncomputable def T36 (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + t)

theorem T36_twist3 (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    T36 p (u ^ 3 * t) = quadraticChar (ZMod p) u * T36 p t := by
  unfold T36
  have hre : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + u ^ 3 * t)
      = ∑ y : ZMod p, quadraticChar (ZMod p) ((u * y) ^ 3 + u ^ 3 * t) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ (fun y => rfl)).symm
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e : (u * y) ^ 3 + u ^ 3 * t = u ^ 2 * (u * (y ^ 3 + t)) := by ring
  rw [e, map_mul, map_mul, map_pow, quadraticChar_sq_one hu, one_mul]

theorem T36_twist6 (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    T36 p (u ^ 6 * t) = T36 p t := by
  have := T36_twist3 p t (u ^ 2) (pow_ne_zero 2 hu)
  rw [← pow_mul] at this
  rw [this, map_pow, quadraticChar_sq_one hu, one_mul]

theorem T36_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : T36 p 0 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  have : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 0) = quadraticChar (ZMod p) x := by
    intro x
    rw [add_zero, map_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun x _ => this x), quadraticChar_sum_zero hch]

theorem T36_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∑ t : ZMod p, T36 p t = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [← quadraticChar_sum_zero hch]
  exact Fintype.sum_equiv (Equiv.addLeft (x ^ 3)) _ _ (fun t => rfl)

theorem T36_chi_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ x : ZMod p, ∑ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) (x ^ 3 + t)
      = (if x = 0 then (p : ℤ) else 0) - 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hterm : ∀ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) ((0 : ZMod p) ^ 3 + t)
          = 1 - if t = 0 then 1 else 0 := by
        intro t
        by_cases ht : t = 0
        · simp [ht]
        · rw [← map_mul, show t * ((0 : ZMod p) ^ 3 + t) = t ^ 2 by ring, quadraticChar_sq_one' ht]
          simp [ht]
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
      simp [ZMod.card]
    · have hc : -x ^ 3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hx)
      rw [if_neg hx, zero_sub, ← sum_quadraticChar_mul_shift hch hc]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib]
  simp [ZMod.card]

theorem T36_chi_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t ^ 2 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one hch
  have hr0 : r ≠ 0 := by intro h; rw [h, quadraticChar_zero] at hr; norm_num at hr
  have hS : ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t ^ 2
      = ∑ t : ZMod p, quadraticChar (ZMod p) (r ^ 3 * t) * T36 p (r ^ 3 * t) ^ 2 :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (r ^ 3) (pow_ne_zero 3 hr0)) _ _ (fun t => rfl)).symm
  have hT : ∀ t : ZMod p, quadraticChar (ZMod p) (r ^ 3 * t) * T36 p (r ^ 3 * t) ^ 2
      = -(quadraticChar (ZMod p) t * T36 p t ^ 2) := by
    intro t
    rw [T36_twist3 p t r hr0, map_mul, map_pow, hr]; ring
  rw [Finset.sum_congr rfl (fun t _ => hT t), Finset.sum_neg_distrib] at hS
  linarith

theorem cube_roots (p : ℕ) [Fact p.Prime] {ω : ZMod p} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    {x : ZMod p} (hx : x ≠ 0) :
    (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)) = {x, ω * x, ω ^ 2 * x} ∧
    (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)).card = 3 := by
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hω1
    · exact h
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω3
  have hset : (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)) = {x, ω * x, ω ^ 2 * x} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      have : (y - x) * (y - ω * x) * (y - ω ^ 2 * x) = 0 := by
        linear_combination (-1 : ZMod p) * h + (x ^ 2 * y - x * y ^ 2) * hsum + (x ^ 2 * y - x ^ 3) * hω3
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact Or.inl (sub_eq_zero.mp h2)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h1))
    · rintro (rfl | rfl | rfl)
      · rfl
      · rw [mul_pow, hω3, one_mul]
      · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow, one_mul]
  refine ⟨hset, ?_⟩
  rw [hset]
  have h12 : ω ^ 2 ≠ 1 := by
    intro h
    apply hω1
    have : ω = ω ^ 3 := by rw [show ω ^ 3 = ω ^ 2 * ω by ring, h, one_mul]
    rw [this, hω3]
  have hω2 : ω ≠ ω ^ 2 := by
    intro h; apply hω1
    have : ω * (ω - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hω0
    · exact sub_eq_zero.mp h'
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton]
    intro h; exact hω2 (mul_right_cancel₀ hx h)
  · simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h; exact hω1 (mul_right_cancel₀ hx (by rw [one_mul]; exact h.symm))
    · intro h; exact h12 (mul_right_cancel₀ hx (by rw [one_mul]; exact h.symm))

theorem T36_moment (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : ∑ t : ZMod p, T36 p t ^ 2 = 2 * p * (p - 1) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ := quadraticChar (ZMod p) with hχ
  have step1 : ∀ t : ZMod p, T36 p t ^ 2
      = ∑ x : ZMod p, ∑ y : ZMod p, χ ((x ^ 3 + t) * (y ^ 3 + t)) := by
    intro t
    unfold T36
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [← map_mul]
  have inner : ∀ x y : ZMod p, ∑ t : ZMod p, χ ((x ^ 3 + t) * (y ^ 3 + t))
      = if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1 := by
    intro x y
    split_ifs with h
    · rw [h]
      have hterm : ∀ t : ZMod p, χ ((y ^ 3 + t) * (y ^ 3 + t)) = 1 - if t = -y ^ 3 then 1 else 0 := by
        intro t
        by_cases ht : t = -y ^ 3
        · rw [if_pos ht, ht]; simp [hχ]
        · have hne : y ^ 3 + t ≠ 0 := by
            intro h'; apply ht; linear_combination h'
          rw [← sq, quadraticChar_sq_one' hne]; simp [ht]
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
      simp [ZMod.card]
    · have hab : -x ^ 3 ≠ -y ^ 3 := by intro h'; apply h; linear_combination -h'
      rw [← sum_quadraticChar_two_roots hch hab]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      congr 1; ring
  have hrow : ∀ x : ZMod p, ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
      = if x = 0 then 0 else 2 * (p : ℤ) := by
    intro x
    have e1 : ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
        = ((univ.filter fun y : ZMod p => x ^ 3 = y ^ 3).card : ℤ) * p - p := by
      rw [show (∑ y : ZMod p, if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
          = ∑ y : ZMod p, ((if x ^ 3 = y ^ 3 then (p : ℤ) else 0) - 1) from
          Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp [ZMod.card]
    rw [e1]
    by_cases hx : x = 0
    · subst hx
      have : (univ.filter fun y : ZMod p => (0 : ZMod p) ^ 3 = y ^ 3) = {0} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          exact (pow_eq_zero_iff (n := 3) (by norm_num)).mp (by rw [← h]; ring)
        · rintro rfl; rfl
      rw [if_pos rfl, this]; simp
    · rw [if_neg hx, (cube_roots p hω3 hω1 hx).2]; push_cast; ring
  rw [Finset.sum_congr rfl (fun t _ => step1 t), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => inner x y))]
  rw [Finset.sum_congr rfl (fun x _ => hrow x)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hc]
  have hp1 : 1 ≤ p := hp.out.one_le
  push_cast [Nat.cast_sub hp1]
  ring

theorem U36_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∑ s : ZMod p, T36 p (s ^ 2) = 0 := by
  rw [sum_sq_fiber p hp2 (T36 p)]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, T36_chi_sum p hp2, T36_sum p hp2, add_zero]

theorem U36_sq_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : ∑ s : ZMod p, T36 p (s ^ 2) ^ 2 = 2 * p * (p - 1) := by
  rw [sum_sq_fiber p hp2 (fun t => T36 p t ^ 2)]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, T36_chi_sq p hp2, T36_moment p hp2 hω3 hω1,
    zero_add]

theorem card_affine_36 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)).card : ℤ)
      = p + T36 p 1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 + 1) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 + 1)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  unfold T36
  simp [ZMod.card]; ring

theorem T36_one_even (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : T36 p 1 % 2 = 0 := by
  set χ := quadraticChar (ZMod p)
  have hterm : ∀ x : ZMod p, Even (χ (x ^ 3 + 1) + (if x ^ 3 + 1 = 0 then 1 else 0) - 1) := by
    intro x
    by_cases hz : x ^ 3 + 1 = 0
    · rw [hz, if_pos rfl]; simp [χ]
    · rw [if_neg hz]
      rcases quadraticChar_dichotomy hz with h | h <;> rw [h] <;> decide
  have hE : Even (∑ x : ZMod p, (χ (x ^ 3 + 1) + (if x ^ 3 + 1 = 0 then 1 else 0) - 1)) :=
    Finset.even_sum _ (fun x _ => hterm x)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at hE
  have hcnt : (univ.filter (fun x : ZMod p => x ^ 3 + 1 = 0)) = univ.filter (fun y : ZMod p => (-1 : ZMod p) ^ 3 = y ^ 3) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  rw [hcnt] at hE
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at hE
  rw [(cube_roots p hω3 hω1 (neg_ne_zero.mpr one_ne_zero)).2] at hE
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hT : T36 p 1 = ∑ x : ZMod p, χ (x ^ 3 + 1) := rfl
  rw [hT]
  rw [Int.even_iff] at hE
  push_cast at hE
  generalize ∑ x : ZMod p, χ (x ^ 3 + 1) = S at hE ⊢
  omega

theorem rep_aux (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {a b c d : ℤ} (h1 : a ^ 2 + 3 * b ^ 2 = p)
    (h2 : c ^ 2 + 3 * d ^ 2 = p) (hd : (p : ℤ) ∣ a * c + 3 * b * d) : a ^ 2 = c ^ 2 := by
  obtain ⟨e, he⟩ := hd
  have id2 : (a * c + 3 * b * d) ^ 2 + 3 * (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination (c ^ 2 + 3 * d ^ 2) * h1 + (p : ℤ) * h2
  rw [he] at id2
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  by_cases he0 : e = 0
  · exfalso
    rw [he0] at id2
    have h3 : (3 : ℤ) ∣ (p : ℤ) ^ 2 := ⟨(a * d - b * c) ^ 2, by linarith⟩
    have h3' : (3 : ℤ) ∣ (p : ℤ) := Int.prime_three.dvd_of_dvd_pow h3
    have h3n : 3 ∣ p := by exact_mod_cast h3'
    rcases hp.eq_one_or_self_of_dvd 3 h3n with h | h <;> omega
  · have he1 : 1 ≤ e ^ 2 := by
      have := pow_pos (abs_pos.mpr he0) 2
      rw [sq_abs] at this; omega
    have hz : (a * d - b * c) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a * d - b * c), mul_le_mul_of_nonneg_left he1 (sq_nonneg (p : ℤ))]
    have had : a * d = b * c := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz; linarith
    have hbd : b ^ 2 * p = d ^ 2 * p := by
      linear_combination (-b ^ 2) * h2 + d ^ 2 * h1 + (-(a * d + b * c)) * had
    have hb : b ^ 2 = d ^ 2 := mul_right_cancel₀ (ne_of_gt hp0) hbd
    linarith

theorem rep_unique (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {a b c d : ℤ} (h1 : a ^ 2 + 3 * b ^ 2 = p)
    (h2 : c ^ 2 + 3 * d ^ 2 = p) : a ^ 2 = c ^ 2 := by
  have key : (a * c + 3 * b * d) * (a * c + 3 * b * (-d)) = (p : ℤ) * (p - 3 * b ^ 2 - 3 * d ^ 2) := by
    linear_combination c ^ 2 * h1 + ((p : ℤ) - 3 * b ^ 2) * h2
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpp.dvd_or_dvd ⟨_, key⟩ with h | h
  · exact rep_aux p hp hp5 h1 h2 h
  · exact rep_aux p hp hp5 h1 (by rw [neg_sq]; exact h2) h

theorem c36_split_eval (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℤ} (hab : a ^ 2 + 3 * b ^ 2 = p)
    (ha : a % 3 = 1) : c36 p = 2 * a := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : a.natAbs ^ 2 = p := by
      have : ((a.natAbs ^ 2 : ℕ) : ℤ) = p := by push_cast; rw [sq_abs]; linarith
      exact_mod_cast this
    have hdvd : a.natAbs ∣ p := ⟨a.natAbs, by rw [← this]; ring⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · rw [h] at this; omega
    · rw [h] at this; nlinarith
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpar : (a + b) % 2 = 1 := by
    obtain ⟨k1, h1⟩ := Int.even_mul_pred_self a
    obtain ⟨k2, h2⟩ := Int.even_mul_pred_self b
    have : a + b = (p : ℤ) - 2 * b - 2 * k1 - 6 * k2 := by linear_combination hab - h1 - 3 * h2
    omega
  have hbound : ∀ x y : ℤ, x ^ 2 + 3 * y ^ 2 = p → (-(p : ℤ) ≤ x ∧ x ≤ p) ∧ (-(p : ℤ) ≤ y ∧ y ≤ p) := by
    intro x y h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (x + 1),
      sq_nonneg (y - 1), sq_nonneg (y + 1)]
  have hset : ((Finset.Icc (-(p : ℤ)) p ×ˢ Finset.Icc (-(p : ℤ)) p).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)) = {(a, b), (a, -b)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hxy, hx3, _⟩
      have hx2 : x ^ 2 = a ^ 2 := rep_unique p hp hp5 hxy hab
      have hy2 : y ^ 2 = b ^ 2 := by linarith
      have hxa : x = a := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with h | h
        · exact h
        · exfalso; rw [h] at hx3; omega
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h | h
      · exact Or.inl ⟨hxa, h⟩
      · exact Or.inr ⟨hxa, h⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · rw [hx, hy]; exact ⟨hbound a b hab, hab, ha, hpar⟩
      · rw [hx, hy]
        have hab' : a ^ 2 + 3 * (-b) ^ 2 = p := by rw [neg_sq]; exact hab
        exact ⟨hbound a (-b) hab', hab', ha, by omega⟩
  unfold c36
  rw [hset, Finset.sum_pair]
  · ring
  · intro h
    apply hb0
    have := (Prod.mk.inj h).2
    linarith

theorem T36_one_mod3 (p : ℕ) [Fact p.Prime] (γ : ZMod p) (hγ1 : γ ^ (p - 1) = 1)
    (hsum : ∀ f : ZMod p → ℤ, ∑ s, f s = f 0 + ∑ k ∈ range (p - 1), f (γ ^ k))
    (m : ℕ) (hm : p - 1 = 3 * m) : ∃ X : ℤ, T36 p 1 = 1 + 3 * X := by
  unfold T36
  rw [hsum, hm]
  have hper : ∀ k, quadraticChar (ZMod p) ((γ ^ (k + m)) ^ 3 + 1) = quadraticChar (ZMod p) ((γ ^ k) ^ 3 + 1) := by
    intro k
    have : (γ ^ (k + m)) ^ 3 = (γ ^ k) ^ 3 * γ ^ (3 * m) := by ring
    rw [this, ← hm, hγ1, mul_one]
  rw [c36_sum_periodm (fun k => quadraticChar (ZMod p) ((γ ^ k) ^ 3 + 1)) m hper]
  refine ⟨∑ k ∈ range m, quadraticChar (ZMod p) ((γ ^ k) ^ 3 + 1), ?_⟩
  simp

theorem c36_prime_split (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (h3 : p % 3 = 1) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  obtain ⟨γ, hγ1, hinj, hsum⟩ := c36_exists_gen p
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 3 with hmdef
  have hm : p - 1 = 3 * m := by omega
  have hm0 : 0 < m := by omega
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hγ1
    exact zero_ne_one hγ1
  have hω3 : (γ ^ m) ^ 3 = 1 := by rw [← pow_mul, mul_comm, ← hm, hγ1]
  have hω1 : γ ^ m ≠ 1 := by
    intro h
    have := hinj m 0 (by omega) (by omega) (by rw [pow_zero]; exact h)
    omega
  set U : ℕ → ℤ := fun k => T36 p ((γ ^ k) ^ 2) with hU
  have hper : ∀ k, U (k + 3) = U k := by
    intro k
    simp only [hU]
    rw [show (γ ^ (k + 3)) ^ 2 = γ ^ 6 * (γ ^ k) ^ 2 by ring, T36_twist6 p _ γ hγ0]
  have hper2 : ∀ k, U (k + 3) ^ 2 = U k ^ 2 := fun k => by rw [hper]
  have e1 := hsum (fun s => T36 p (s ^ 2))
  rw [U36_sum p hp2, hm] at e1
  have e1' := c36_sum_period3 U hper m
  simp only [hU] at e1'
  rw [e1'] at e1
  have e2 := hsum (fun s => T36 p (s ^ 2) ^ 2)
  rw [U36_sq_sum p hp2 hω3 hω1, hm] at e2
  have e2' := c36_sum_period3 (fun k => U k ^ 2) hper2 m
  simp only [hU] at e2'
  rw [e2'] at e2
  have h00 : T36 p ((0 : ZMod p) ^ 2) = 0 := by
    rw [show (0 : ZMod p) ^ 2 = 0 by ring]; exact T36_zero p hp2
  simp only [h00, zero_add, pow_zero, one_pow, pow_one] at e1 e2
  set A := T36 p 1
  set B := T36 p (γ ^ 2)
  set C := T36 p ((γ ^ 2) ^ 2)
  have hpm : (p : ℤ) - 1 = 3 * m := by
    have : ((p - 1 : ℕ) : ℤ) = ((3 * m : ℕ) : ℤ) := by rw [hm]
    push_cast [Nat.cast_sub hp.out.one_le] at this; linarith
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  have s1 : A + B + C = 0 := by
    have : (m : ℤ) * (A + B + C) = m * 0 := by linarith
    exact mul_left_cancel₀ hmz this
  have s2 : A ^ 2 + B ^ 2 + C ^ 2 = 6 * p := by
    have : (m : ℤ) * (A ^ 2 + B ^ 2 + C ^ 2) = m * (6 * p) := by rw [hpm] at e2; linarith
    exact mul_left_cancel₀ hmz this
  have hC : C = -A - B := by linarith
  rw [hC] at s2
  have hq : A ^ 2 + A * B + B ^ 2 = 3 * p := by nlinarith
  have hA2 : A % 2 = 0 := T36_one_even p hp2 hω3 hω1
  obtain ⟨X, hX⟩ := T36_one_mod3 p γ hγ1 hsum m hm
  set a := -(A / 2) with ha
  have hAa : A = -2 * a := by omega
  have hkey : (B - a) ^ 2 + 3 * a ^ 2 = 3 * p := by rw [hAa] at hq; linear_combination hq
  have h3d : (3 : ℤ) ∣ (B - a) := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨(p : ℤ) - a ^ 2, by linear_combination hkey⟩
  obtain ⟨b, hb⟩ := h3d
  have hab : a ^ 2 + 3 * b ^ 2 = p := by
    rw [hb] at hkey
    have : (3 : ℤ) * (a ^ 2 + 3 * b ^ 2) = 3 * p := by linear_combination hkey
    exact mul_left_cancel₀ (by norm_num) this
  have ha3 : a % 3 = 1 := by omega
  rw [c36_split_eval p hp.out hp5 hab ha3, card_affine_36 p hp2]
  linarith

theorem c36_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  have h : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := by
      intro h3
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
    omega
  rcases h with h | h
  · exact c36_prime_split p hp5 h
  · exact c36_prime_inert p h


/- 36a1 prime values: Mathlib's L-function coefficient at every prime p >= 5 equals c36 p.
   = LFunction_apply_prime_of_good + C36_red_count_ge5 (reduction count) + c36_prime (agent). -/
theorem c36_hprime_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) : C36Q.LFunction p = c36 p := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2 := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3 := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
        ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases v.isPrime.mem_or_mem h' with h2' | h3'
    · exact h2 (v.isPrime.mem_of_pow_mem 4 h2')
    · exact h3 (v.isPrime.mem_of_pow_mem 3 h3')
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C36Q v (C36_good_away_from_6 v h432)
  rw [hpv] at h
  have hc := C36_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc, c36_prime p hp5]
  push_cast
  ring


/- 36a1 wall A: Mathlib's L-function coefficients = c, from multiplicativity + prime values + recursion.
   Good primes (p not 2, 3) via C36_good_away_from_6; bad primes 2, 3 carried as one named hypothesis. -/
theorem C36_LFunction_rec (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C36Q.LFunction (p ^ (k + 2)) =
      C36Q.LFunction p * C36Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C36Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, hbad p hb (k + 2) (by omega), hbad p hb (k + 1) (by omega)]; simp
  · rw [if_neg hb]
    push_neg at hb
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro q hq hqp hd
      rw [int_mem_place_iff, hpv] at hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)).symm
    have h2 := hnot 2 Nat.prime_two (Ne.symm hb.1)
    have h3 := hnot 3 Nat.prime_three (Ne.symm hb.2)
    have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro h
      have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
          ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
      rcases v.isPrime.mem_or_mem h' with h2' | h3'
      · exact h2 (v.isPrime.mem_of_pow_mem 4 h2')
      · exact h3 (v.isPrime.mem_of_pow_mem 3 h3')
    have := WeierstrassCurve.LFunction_rec_of_good C36Q v (C36_good_away_from_6 v h432) k
    simpa only [hpv] using this

theorem C36_wallA (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (c : ArithmeticFunction ℤ) (hm : c.IsMultiplicative)
    (hprime : ∀ p, p.Prime → C36Q.LFunction p = c p)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k)) :
    ∀ n, C36Q.LFunction n = c n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C36Q) hm
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) hprime (fun p hp k => C36_LFunction_rec hbad p hp k) hrec
  intro n; rw [h]

/- 36a1 normalization engine: the SCALED theta-product Mellin identity (E32 had alpha = beta = 1). -/
open HurwitzZeta
set_option maxHeartbeats 1000000

theorem theta_product_hasSumS (a b α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * (α * t)) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * (β * t))))
      (evenKernel (a : UnitAddCircle) (α * t) * oddKernel (b : UnitAddCircle) (β * t)) := by
  have h1 := hasSum_int_evenKernel a (mul_pos hα ht)
  have h2 := hasSum_int_oddKernel b (mul_pos hβ ht)
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * (α * t))‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * (β * t))‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

theorem theta_product_mellinS (a b α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + b : ℝ) : ℂ)‖ /
      (Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2)) ^ s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * (((mn.2 : ℝ) + b : ℝ) : ℂ) /
        ((Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2) : ℝ) : ℂ) ^ s)
      (mellin (fun t => ((evenKernel (a : UnitAddCircle) (α * t) *
        oddKernel (b : UnitAddCircle) (β * t) : ℝ) : ℂ)) s) := by
  refine hasSum_mellin (a := fun mn : ℤ × ℤ => (((mn.2 : ℝ) + b : ℝ) : ℂ))
    (p := fun mn : ℤ × ℤ => Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2)) ?_ hs ?_ hsum
  · intro mn
    by_cases h : ((mn.2 : ℝ) + b) = 0
    · left; simp [h]
    · right
      have : 0 < ((mn.2 : ℝ) + b) ^ 2 := by positivity
      have : 0 ≤ ((mn.1 : ℝ) + a) ^ 2 := sq_nonneg _
      positivity
  · intro t ht
    have h := (theta_product_hasSumS a b α β hα hβ (t := t) ht)
    have h' := (Complex.ofRealCLM.hasSum h)
    convert h' using 1
    funext mn
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [show (-((Real.pi : ℂ) * ((α : ℂ) * ((mn.1 : ℂ) + a) ^ 2 + (β : ℂ) * ((mn.2 : ℂ) + b) ^ 2)) * (t : ℂ)) =
      (-(Real.pi : ℂ) * ((mn.1 : ℂ) + a) ^ 2 * ((α : ℂ) * (t : ℂ))) +
        (-(Real.pi : ℂ) * ((mn.2 : ℂ) + b) ^ 2 * ((β : ℂ) * (t : ℂ))) by ring,
      Complex.exp_add]
    ring
    all_goals first | rfl | simp


/- 36a1 block 1: x = 6n+1, y = 2m. Summability by comparison with the square lattice (x^2+3y^2 >= x^2+y^2). -/
theorem c36_form_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun v : Fin 2 → ℤ => |(v 0 : ℝ)| / (((v 0 : ℝ)) ^ 2 + 3 * ((v 1 : ℝ)) ^ 2) ^ σ := by
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (lattice_summable hσ)
  by_cases h0 : (v 0 : ℝ) = 0
  · simp [h0]
  · have hp : 0 < ((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2 := by positivity
    apply div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hp σ)
    exact Real.rpow_le_rpow hp.le (by nlinarith [sq_nonneg ((v 1 : ℝ))]) (by linarith)

theorem c36_block1_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun mn : ℤ × ℤ => |((6 * mn.2 + 1 : ℤ) : ℝ)| /
      ((((6 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![6 * mn.2 + 1, 2 * mn.1]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (c36_form_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this


theorem c36_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + 3 * y ^ 2) (s : ℂ) :
    ((x / 6 : ℝ) : ℂ) / ((Real.pi * (36 * (x / 6) ^ 2 + 12 * (y / 2) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + 3 * y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (36 * (x / 6) ^ 2 + 12 * (y / 2) ^ 2) = Real.pi * (x ^ 2 + 3 * y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + 3 * y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma c36_lat1_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + 1 / 6 : ℝ) : ℂ)‖ / (Real.pi * (12 * ((m : ℝ) + 0) ^ 2 + 36 * ((n : ℝ) + 1 / 6) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 6 *
        (|((6 * n + 1 : ℤ) : ℝ)| / ((((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (12 * ((m : ℝ) + 0) ^ 2 + 36 * ((n : ℝ) + 1 / 6) ^ 2) =
      Real.pi * ((((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + 1 / 6 : ℝ) : ℂ)‖ = |((6 * n + 1 : ℤ) : ℝ)| / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + 1 / 6 = (6 * n + 1) / 6 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((6 * n + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (6 * n + 1 : ℤ) ≠ 0 by omega)
    have : 0 < (((6 * n + 1 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((2 * m : ℤ) : ℝ))]
  · have h2 : ((((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem c36_lat1_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((6 * mn.2 + 1 : ℤ) : ℝ) : ℂ) /
          (((((6 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + 1 / 6 : ℝ) : ℂ)‖ /
      (Real.pi * (12 * ((mn.1 : ℝ) + 0) ^ 2 + 36 * ((mn.2 : ℝ) + 1 / 6) ^ 2)) ^ s.re := by
    have := ((c36_block1_summable hs).mul_left (Real.pi ^ (-s.re) / 6))
    refine this.congr fun mn => ?_
    rw [c36_lat1_norm_term]
  have h := theta_product_mellinS 0 (1 / 6) 12 36 (by norm_num) (by norm_num) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((6 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 : ℤ) : ℝ)) ^ 2 := by
    have : ((6 * mn.2 + 1 : ℤ) : ℝ) ≠ 0 := by
      have : (6 * mn.2 + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := c36_term_scale (((6 * mn.2 + 1 : ℤ) : ℝ)) (((2 * mn.1 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + 1 / 6) = ((6 * mn.2 + 1 : ℤ) : ℝ) / 6 := by push_cast; ring
  have e2 : Real.pi * (12 * ((mn.1 : ℝ) + 0) ^ 2 + 36 * (((6 * mn.2 + 1 : ℤ) : ℝ) / 6) ^ 2) =
      Real.pi * (36 * (((6 * mn.2 + 1 : ℤ) : ℝ) / 6) ^ 2 + 12 * (((2 * mn.1 : ℤ) : ℝ) / 2) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

theorem c36_block2_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun mn : ℤ × ℤ => |((6 * mn.2 + 4 : ℤ) : ℝ)| /
      ((((6 * mn.2 + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 + 1 : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![6 * mn.2 + 4, 2 * mn.1 + 1]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (c36_form_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

lemma c36_lat2_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + 2 / 3 : ℝ) : ℂ)‖ / (Real.pi * (12 * ((m : ℝ) + 1 / 2) ^ 2 + 36 * ((n : ℝ) + 2 / 3) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 6 *
        (|((6 * n + 4 : ℤ) : ℝ)| / ((((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (12 * ((m : ℝ) + 1 / 2) ^ 2 + 36 * ((n : ℝ) + 2 / 3) ^ 2) =
      Real.pi * ((((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + 2 / 3 : ℝ) : ℂ)‖ = |((6 * n + 4 : ℤ) : ℝ)| / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + 2 / 3 = (6 * n + 4) / 6 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((6 * n + 4 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (6 * n + 4 : ℤ) ≠ 0 by omega)
    have : 0 < (((6 * n + 4 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((2 * m + 1 : ℤ) : ℝ))]
  · have h2 : ((((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem c36_lat2_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((6 * mn.2 + 4 : ℤ) : ℝ) : ℂ) /
          (((((6 * mn.2 + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 + 1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + 2 / 3 : ℝ) : ℂ)‖ /
      (Real.pi * (12 * ((mn.1 : ℝ) + 1 / 2) ^ 2 + 36 * ((mn.2 : ℝ) + 2 / 3) ^ 2)) ^ s.re := by
    have := ((c36_block2_summable hs).mul_left (Real.pi ^ (-s.re) / 6))
    refine this.congr fun mn => ?_
    rw [c36_lat2_norm_term]
  have h := theta_product_mellinS (1 / 2) (2 / 3) 12 36 (by norm_num) (by norm_num) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((6 * mn.2 + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 + 1 : ℤ) : ℝ)) ^ 2 := by
    have : ((6 * mn.2 + 4 : ℤ) : ℝ) ≠ 0 := by
      have : (6 * mn.2 + 4 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := c36_term_scale (((6 * mn.2 + 4 : ℤ) : ℝ)) (((2 * mn.1 + 1 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + 2 / 3) = ((6 * mn.2 + 4 : ℤ) : ℝ) / 6 := by push_cast; ring
  have e2 : Real.pi * (12 * ((mn.1 : ℝ) + 1 / 2) ^ 2 + 36 * (((6 * mn.2 + 4 : ℤ) : ℝ) / 6) ^ 2) =
      Real.pi * (36 * (((6 * mn.2 + 4 : ℤ) : ℝ) / 6) ^ 2 + 12 * (((2 * mn.1 + 1 : ℤ) : ℝ) / 2) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]


open HurwitzZeta Filter Asymptotics

lemma isBigO_comp_mul {h : ℝ → ℝ} {c p : ℝ} (hc : 0 < c)
    (H : h =O[atTop] fun x => Real.exp (-p * x)) :
    (fun x => h (c * x)) =O[atTop] fun x => Real.exp (-(p * c) * x) := by
  have ht : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have := H.comp_tendsto ht
  simpa [Function.comp_def, mul_assoc, neg_mul] using this

lemma isBigO_sub_comp_mul {h : ℝ → ℝ} {c p d : ℝ} (hc : 0 < c)
    (H : (fun x => h x - d) =O[atTop] fun x => Real.exp (-p * x)) :
    (fun x => h (c * x) - d) =O[atTop] fun x => Real.exp (-(p * c) * x) :=
  isBigO_comp_mul (h := fun x => h x - d) hc H

noncomputable def cmFEPairS (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) : WeakFEPair ℂ where
  f x := ((evenKernel a (α * x) * oddKernel b (β * x) : ℝ) : ℂ)
  g x := ((α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2) *
      (cosKernel a (α⁻¹ * x) * sinKernel b (β⁻¹ * x)) : ℝ) : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_evenKernel a).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos hα hx)).mul
      ((continuousOn_oddKernel b).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos hβ hx)))).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul
      (((continuousOn_cosKernel a).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos (inv_pos.2 hα) hx)).mul
      ((continuousOn_sinKernel b).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos (inv_pos.2 hβ) hx))))).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    simp only [one_mul]
    have e1 : α * (1 / x) = 1 / (α⁻¹ * x) := by field_simp
    have e2 : β * (1 / x) = 1 / (β⁻¹ * x) := by field_simp
    rw [e1, e2, evenKernel_functional_equation, oddKernel_functional_equation, one_div_one_div,
      one_div_one_div]
    have ha : 0 < α⁻¹ * x := by positivity
    have hb : 0 < β⁻¹ * x := by positivity
    have key : 1 / (1 / (α⁻¹ * x)) ^ ((1 : ℝ) / 2) * (1 / (1 / (β⁻¹ * x)) ^ ((3 : ℝ) / 2)) =
        x ^ (2 : ℝ) * (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2)) := by
      rw [Real.div_rpow zero_le_one ha.le, Real.div_rpow zero_le_one hb.le, Real.one_rpow, Real.one_rpow, one_div_one_div, one_div_one_div, Real.mul_rpow (by positivity) hx'.le,
        Real.mul_rpow (by positivity) hx'.le, Real.inv_rpow hα.le, Real.inv_rpow hβ.le,
        ← Real.rpow_neg hα.le, ← Real.rpow_neg hβ.le]
      have : x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) = x ^ (2 : ℝ) := by
        rw [← Real.rpow_add hx']; norm_num
      rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring, show -((3 : ℝ) / 2) = -(3 : ℝ) / 2 by ring]
      calc _ = (x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2)) * (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2)) := by ring
        _ = _ := by rw [this]
    push_cast
    rw [smul_eq_mul]
    have : (1 / (1 / (α⁻¹ * x)) ^ ((1 : ℝ) / 2) * cosKernel a (α⁻¹ * x)) *
        (1 / (1 / (β⁻¹ * x)) ^ ((3 : ℝ) / 2) * sinKernel b (β⁻¹ * x)) =
        x ^ (2 : ℝ) * (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2) *
          (cosKernel a (α⁻¹ * x) * sinKernel b (β⁻¹ * x))) := by
      calc _ = (1 / (1 / (α⁻¹ * x)) ^ ((1 : ℝ) / 2) * (1 / (1 / (β⁻¹ * x)) ^ ((3 : ℝ) / 2))) *
            (cosKernel a (α⁻¹ * x) * sinKernel b (β⁻¹ * x)) := by ring
        _ = _ := by rw [key]; ring
    exact_mod_cast this
  hf_top r := by
    obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub a
    obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel b
    exact decay_mul (bounded_of_sub_exp (mul_pos hp hα) (isBigO_sub_comp_mul hα hE))
      (mul_pos hq hβ) (isBigO_comp_mul hβ hO) r
  hg_top r := by
    obtain ⟨p, hp, hC⟩ := isBigO_atTop_cosKernel_sub a
    obtain ⟨q, hq, hS⟩ := isBigO_atTop_sinKernel b
    have hu := bounded_of_sub_exp (mul_pos hp (inv_pos.2 hα)) (isBigO_sub_comp_mul (inv_pos.2 hα) hC)
    have hv := isBigO_comp_mul (inv_pos.2 hβ) hS
    have hv' := hv.const_mul_left (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2))
    have := decay_mul hu (mul_pos hq (inv_pos.2 hβ)) hv' r
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

theorem cmFEPairS_differentiable (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (s : ℂ) :
    DifferentiableAt ℂ (cmFEPairS a b α β hα hβ).Λ s :=
  (cmFEPairS a b α β hα hβ).differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)


/- 36a1 completed L-function, CORRECTED argument order (evenKernel a (12x) * oddKernel b (36x)),
   matching C36_kernel_pos and the two block Mellin identities. -/
noncomputable def LambdaC36' (s : ℂ) : ℂ :=
  (cmFEPairS ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36 (by norm_num) (by norm_num)).Λ s +
  (cmFEPairS ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36 (by norm_num) (by norm_num)).Λ s

theorem LambdaC36'_differentiable : Differentiable ℂ LambdaC36' := fun s =>
  (cmFEPairS_differentiable _ _ _ _ _ _ s).add (cmFEPairS_differentiable _ _ _ _ _ _ s)

theorem LambdaC36'_eq_mellin (s : ℂ) :
    LambdaC36' s =
      mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s +
      mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s := by
  unfold LambdaC36'
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl, WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl


/-! 36a1 normalization identity: lattice sum over x ≡ 1 mod 3, x + y odd, grouped by norm x^2 + 3y^2. -/


noncomputable def GnormC36 (s : ℂ) : ℂ := 6 * Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) * (Complex.Gamma s)⁻¹

def NormC (x y : ℤ) : Prop := x % 3 = 1 ∧ (x + y) % 2 = 1

instance (x y : ℤ) : Decidable (NormC x y) := by unfold NormC; infer_instance

def c36S (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)

lemma c36_def (n : ℕ) : c36 n = (c36S n).sum (fun ab => ab.1) := rfl

lemma c36_bnd {a n : ℤ} (h : a ^ 2 ≤ n) : -n ≤ a ∧ a ≤ n := by
  constructor
  · rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ -a) (by omega : (0:ℤ) ≤ -a - 1)]
  · rcases le_or_gt a 0 with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ a) (by omega : (0:ℤ) ≤ a - 1)]

lemma mem_c36S (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ c36S n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ NormC ab.1 ab.2 := by
  unfold c36S NormC
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩
    have h1 := c36_bnd (a := ab.1) (n := (n : ℤ)) (by nlinarith [sq_nonneg ab.2])
    have h2 := c36_bnd (a := ab.2) (n := (n : ℤ)) (by nlinarith [sq_nonneg ab.1])
    exact ⟨⟨h1, h2⟩, h, hn⟩

lemma c36_zero : c36 0 = 0 := by decide

noncomputable def latC (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if NormC ab.1 ab.2 then (ab.1 : ℂ) / (((ab.1 ^ 2 + 3 * ab.2 ^ 2 : ℤ) : ℂ)) ^ s else 0

def latNC (ab : ℤ × ℤ) : ℕ := (ab.1 ^ 2 + 3 * ab.2 ^ 2).toNat

lemma latNC_eq {ab : ℤ × ℤ} {n : ℕ} : latNC ab = n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) := by
  unfold latNC
  have h0 : 0 ≤ ab.1 ^ 2 + 3 * ab.2 ^ 2 := by positivity
  generalize ab.1 ^ 2 + 3 * ab.2 ^ 2 = t at *
  omega

theorem c36_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latNC ⁻¹' {n} : Set (ℤ × ℤ)), latC s b = LSeries.term (fun m => (c36 m : ℂ)) s n := by
  rw [tsum_subtype (latNC ⁻¹' {n}) (latC s)]
  rw [tsum_eq_sum (s := c36S n)]
  · have hsum : ∑ b ∈ c36S n, (latNC ⁻¹' {n}).indicator (latC s) b
        = ∑ b ∈ c36S n, (b.1 : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_c36S] at hb
      have hin : b ∈ latNC ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latNC_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latC
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c36 n : ℤ) : ℂ) = ∑ b ∈ c36S n, (b.1 : ℂ) := by rw [c36_def, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c36_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latNC ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latC
      rw [if_neg]
      intro hN; apply hb; rw [mem_c36S]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latNC_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c36_eq {s : ℂ} (hs : Summable (latC s)) :
    LSeries (fun m => (c36 m : ℂ)) s = ∑' ab, latC s ab := by
  have h := hs.hasSum.tsum_fiberwise latNC
  simp only [c36_fiber_tsum] at h
  exact h.tsum_eq

def latEmbC : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun mn => (6 * mn.2 + 1, 2 * mn.1)) (fun mn => (6 * mn.2 + 4, 2 * mn.1 + 1))

theorem latEmbC_injective : Function.Injective latEmbC := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp [latEmbC, Prod.ext_iff] at h <;>
    first | (congr 1; ext <;> omega) | omega

theorem latC_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmbC) : latC s ab = 0 := by
  unfold latC
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply h
  obtain ⟨x, y⟩ := ab
  simp only at h1 h2
  by_cases hy : y % 2 = 0
  · exact ⟨Sum.inl (y / 2, (x - 1) / 6), by simp [latEmbC]; constructor <;> omega⟩
  · exact ⟨Sum.inr ((y - 1) / 2, (x - 4) / 6), by simp [latEmbC]; constructor <;> omega⟩

theorem latC_hasSum_of_parts (s : ℂ) {A B : ℂ}
    (hA : HasSum (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 1, 2 * mn.1)) A)
    (hB : HasSum (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 4, 2 * mn.1 + 1)) B) :
    HasSum (latC s) (A + B) := by
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 1, 2 * mn.1))
      (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 4, 2 * mn.1 + 1))) (A + B) := HasSum.sum hA hB
  rw [← latEmbC_injective.hasSum_iff (latC_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> rfl

lemma latC_term (s : ℂ) (x y : ℤ) (hN : NormC x y) :
    latC s (x, y) = ((x : ℝ) : ℂ) / ((((x : ℝ)) ^ 2 + 3 * ((y : ℝ)) ^ 2 : ℝ) : ℂ) ^ s := by
  unfold latC; rw [if_pos hN]; push_cast; ring_nf

theorem latC_hasSum_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latC s)
      ((mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
          HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s +
        mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
          HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) /
        (Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  set K := Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s))
  have hK : K ≠ 0 := mul_ne_zero hΓ hc
  rw [add_div]
  refine latC_hasSum_of_parts s ?_ ?_
  · refine ((c36_lat1_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latC_term s _ _ (by unfold NormC; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
  · refine ((c36_lat2_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latC_term s _ _ (by unfold NormC; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]

theorem C36_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    LambdaC36' s * GnormC36 s = LSeries (fun n => (c36 n : ℂ)) s := by
  have H := latC_hasSum_mellin hs
  rw [lseries_c36_eq H.summable, H.tsum_eq, LambdaC36'_eq_mellin]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hps : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  unfold GnormC36
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

open HurwitzZeta Filter

theorem c36_pair3 (j : ℕ) {y : ℝ} (hy : 1 / 6 ≤ y) :
    ((3 * j + 2 : ℕ) : ℝ) * Real.exp (-Real.pi * ((3 * j + 2 : ℕ) : ℝ) ^ 2 * y)
      < ((3 * j + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((3 * j + 1 : ℕ) : ℝ) ^ 2 * y) := by
  push_cast
  set a : ℝ := 3 * j + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hsplit : Real.exp (-Real.pi * (a + 1) ^ 2 * y)
      = Real.exp (-Real.pi * a ^ 2 * y) * Real.exp (-(Real.pi * (2 * a + 1) * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : Real.exp (Real.pi / 2) ≤ Real.exp (Real.pi * (2 * a + 1) * y) := by
    apply Real.exp_le_exp.mpr
    have hp := Real.pi_pos
    have h8 : 1 / 2 ≤ (2 * a + 1) * y := by nlinarith
    have h9 := mul_le_mul_of_nonneg_left h8 hp.le
    have e : Real.pi * (2 * a + 1) * y = Real.pi * ((2 * a + 1) * y) := by ring
    rw [e]; linarith
  have hratio : (a + 1) * Real.exp (-(Real.pi * (2 * a + 1) * y)) < a := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have h3 := exp_pi_half_gt_three
    have : a + 1 ≤ 2 * a := by linarith
    nlinarith [Real.exp_pos (Real.pi / 2)]
  have hpos := Real.exp_pos (-Real.pi * a ^ 2 * y)
  rw [show (3 * (j : ℝ) + 2) = a + 1 by rw [ha]; ring, hsplit]
  calc (a + 1) * (Real.exp (-Real.pi * a ^ 2 * y) * Real.exp (-(Real.pi * (2 * a + 1) * y)))
      = ((a + 1) * Real.exp (-(Real.pi * (2 * a + 1) * y))) * Real.exp (-Real.pi * a ^ 2 * y) := by ring
    _ < a * Real.exp (-Real.pi * a ^ 2 * y) := mul_lt_mul_of_pos_right hratio hpos

theorem c36_sinKernel_third_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (n : ℝ) * Real.sin (2 * Real.pi * n / 3) * Real.exp (-Real.pi * n ^ 2 * t))
      (sinKernel ((1 / 3 : ℝ) : UnitAddCircle) t) := by
  have h := (hasSum_int_sinKernel (1 / 3) ht).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  convert h using 1
  funext n
  have e : 2 * ↑Real.pi * Complex.I * ((1 / 3 : ℝ) : ℂ) * (n : ℂ) = ((2 * Real.pi * n / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im, Complex.neg_im,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_im]
  ring

noncomputable def c36g (t : ℝ) (m : ℕ) : ℝ := (m : ℝ) * Real.sin (2 * Real.pi * m / 3) * Real.exp (-Real.pi * (m : ℝ) ^ 2 * t)
noncomputable def c36f (t : ℝ) (n : ℕ) : ℝ := c36g t n + c36g t (n + 1)

lemma c36_sin3 (k r : ℕ) : Real.sin (2 * Real.pi * ((3 * k + r : ℕ) : ℝ) / 3) = Real.sin (2 * Real.pi * r / 3) := by
  have : 2 * Real.pi * ((3 * k + r : ℕ) : ℝ) / 3 = 2 * Real.pi * r / 3 + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [this, Real.sin_add_int_mul_two_pi]

lemma c36g0 (t : ℝ) (k : ℕ) : c36g t (3 * k) = 0 := by
  unfold c36g
  have : Real.sin (2 * Real.pi * ((3 * k : ℕ) : ℝ) / 3) = 0 := by
    rw [show 2 * Real.pi * ((3 * k : ℕ) : ℝ) / 3 = ((2 * k : ℕ) : ℤ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  rw [this]; ring
lemma c36g1 (t : ℝ) (k : ℕ) : c36g t (3 * k + 1) =
    Real.sin (Real.pi / 3) * (((3 * k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((3 * k + 1 : ℕ) : ℝ) ^ 2 * t)) := by
  unfold c36g; rw [c36_sin3 k 1]
  rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring, Real.sin_pi_sub]; ring
lemma c36g2 (t : ℝ) (k : ℕ) : c36g t (3 * k + 2) =
    -(Real.sin (Real.pi / 3) * (((3 * k + 2 : ℕ) : ℝ) * Real.exp (-Real.pi * ((3 * k + 2 : ℕ) : ℝ) ^ 2 * t))) := by
  unfold c36g; rw [c36_sin3 k 2]
  rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring, Real.sin_add_pi]; ring

lemma c36_blk {t : ℝ} (ht : 1 / 6 ≤ t) (i : ℕ) :
    0 < c36f t (3 * i) + c36f t (3 * i + 1) + c36f t (3 * i + 2) := by
  unfold c36f
  rw [show 3 * i + 1 + 1 = 3 * i + 2 by ring, show 3 * i + 2 + 1 = 3 * (i + 1) by ring, c36g0, c36g0, c36g1, c36g2]
  have hS : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hd := mul_lt_mul_of_pos_left (c36_pair3 i ht) hS
  linarith

theorem c36_sinKernel_third_pos {t : ℝ} (ht : 1 / 6 ≤ t) : 0 < sinKernel ((1 / 3 : ℝ) : UnitAddCircle) t := by
  have ht0 : 0 < t := by linarith
  have h := (c36_sinKernel_third_hasSum ht0).nat_add_neg_add_one
  have hp : ∀ j : ℕ, ((j : ℤ) : ℝ) * Real.sin (2 * Real.pi * ((j : ℤ) : ℝ) / 3) * Real.exp (-Real.pi * ((j : ℤ) : ℝ) ^ 2 * t)
      + ((-((j : ℤ) + 1) : ℤ) : ℝ) * Real.sin (2 * Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) / 3)
          * Real.exp (-Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) ^ 2 * t) = c36f t j := by
    intro j; unfold c36f c36g; push_cast
    rw [show 2 * Real.pi * -((j : ℝ) + 1) / 3 = -(2 * Real.pi * ((j : ℝ) + 1) / 3) by ring, Real.sin_neg]; ring
  simp_rw [hp] at h
  have hpart : ∀ K : ℕ, (∑ n ∈ Finset.range 3, c36f t n) ≤ ∑ n ∈ Finset.range (3 * (K + 1)), c36f t n := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have e : ∑ n ∈ Finset.range (3 * (K + 1 + 1)), c36f t n
          = ∑ n ∈ Finset.range (3 * (K + 1)), c36f t n
            + (c36f t (3 * (K + 1)) + c36f t (3 * (K + 1) + 1) + c36f t (3 * (K + 1) + 2)) := by
        rw [show 3 * (K + 1 + 1) = 3 * (K + 1) + 2 + 1 by omega, Finset.sum_range_succ _ (3 * (K + 1) + 2),
          Finset.sum_range_succ _ (3 * (K + 1) + 1), Finset.sum_range_succ _ (3 * (K + 1))]
        ring
      rw [e]
      have hb := c36_blk ht (K + 1)
      linarith
  have h0 : 0 < ∑ n ∈ Finset.range 3, c36f t n := by
    have := c36_blk ht 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at *
    norm_num at this ⊢
    linarith
  have hmono : Tendsto (fun K : ℕ => 3 * (K + 1)) atTop atTop :=
    tendsto_atTop_mono (fun K => show id K ≤ 3 * (K + 1) by simp only [id]; omega) tendsto_id
  have htend := h.tendsto_sum_nat.comp hmono
  have hge : (∑ n ∈ Finset.range 3, c36f t n) ≤ sinKernel ((1 / 3 : ℝ) : UnitAddCircle) t :=
    ge_of_tendsto htend (Eventually.of_forall (fun K => hpart K))
  linarith

theorem c36_oddKernel_third_pos {x : ℝ} (hx : 3 / 2 ≤ x) : 0 < oddKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  have hx0 : 0 < x := by linarith
  have h := hasSum_int_oddKernel (1 / 3) hx0
  have hp := h.nat_add_neg_add_one
  have hy : (1 : ℝ) / 6 ≤ x / 9 := by linarith
  have hterm : ∀ j : ℕ, 0 < ((j : ℤ) + (1 / 3 : ℝ)) * Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 3) ^ 2 * x)
      + (((-(j + 1 : ℤ)) : ℝ) + 1 / 3) * Real.exp (-Real.pi * (((-(j + 1 : ℤ)) : ℤ) + (1 / 3 : ℝ)) ^ 2 * x) := by
    intro j
    have hd := c36_pair3 j hy
    push_cast at hd ⊢
    have e1 : ((j : ℝ) + 1 / 3) * Real.exp (-Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x)
        = (3 * j + 1) / 3 * Real.exp (-Real.pi * (3 * j + 1) ^ 2 * (x / 9)) := by
      congr 1 <;> [ring; (congr 1; ring)]
    have e2 : (-((j : ℝ) + 1) + 1 / 3) * Real.exp (-Real.pi * (-((j : ℝ) + 1) + 1 / 3) ^ 2 * x)
        = -((3 * j + 2) / 3 * Real.exp (-Real.pi * (3 * j + 2) ^ 2 * (x / 9))) := by
      rw [show (-((j : ℝ) + 1) + 1 / 3) = -((3 * j + 2) / 3) by ring, neg_mul]
      congr 2; congr 1; ring
    rw [e1, e2]
    linarith
  rw [← hp.tsum_eq]
  refine lt_of_lt_of_le ?_ (hp.summable.le_tsum 0 (fun j _ => ?_))
  · have := hterm 0; push_cast at this ⊢; linarith
  · have := (hterm j).le; push_cast at this ⊢; linarith

theorem c36_oddKernel_third_pos_all {x : ℝ} (hx : 0 < x) : 0 < oddKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  rcases le_or_gt (3 / 2) x with h | h
  · exact c36_oddKernel_third_pos h
  · rw [oddKernel_functional_equation]
    have h1 : 2 / 3 < 1 / x := by rw [lt_div_iff₀ hx]; linarith
    exact mul_pos (by positivity) (c36_sinKernel_third_pos (by linarith))

theorem c36_evenKernel_pos (a : ℝ) {x : ℝ} (hx : 0 < x) : 0 < evenKernel (a : UnitAddCircle) x := by
  have h := hasSum_int_evenKernel a hx
  rw [← h.tsum_eq]
  exact (Real.exp_pos _).trans_le (h.summable.le_tsum 0 (fun n _ => (Real.exp_pos _).le))

theorem c36_int_even_odd {f : ℤ → ℝ} {a b : ℝ} (he : HasSum (fun k : ℤ => f (2 * k)) a)
    (ho : HasSum (fun k : ℤ => f (2 * k + 1)) b) : HasSum f (a + b) := by
  have i1 : Function.Injective (fun k : ℤ => 2 * k) := fun x y h => by simp only at h; omega
  have i2 : Function.Injective (fun k : ℤ => 2 * k + 1) := fun x y h => by simp only at h; omega
  have hc : IsCompl (Set.range (fun k : ℤ => 2 * k)) (Set.range (fun k : ℤ => 2 * k + 1)) := by
    constructor
    · rw [Set.disjoint_left]; rintro x ⟨u, rfl⟩ ⟨v, hv⟩; simp only at hv; omega
    · rw [codisjoint_iff_le_sup]; intro x _
      rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
  exact HasSum.add_isCompl hc ((i1.hasSum_range_iff).mpr he) ((i2.hasSum_range_iff).mpr ho)

theorem c36_odd23 (x : ℝ) :
    oddKernel ((2 / 3 : ℝ) : UnitAddCircle) x = -oddKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  have e : ((2 / 3 : ℝ) : UnitAddCircle) = -((1 / 3 : ℝ) : UnitAddCircle) := by
    rw [show (2 / 3 : ℝ) = -(1 / 3) + 1 by norm_num, AddCircle.coe_add_period, AddCircle.coe_neg]
  rw [e, oddKernel_neg]

theorem c36_sixth_id {s : ℝ} (hs : 0 < s) :
    oddKernel ((1 / 3 : ℝ) : UnitAddCircle) (s / 4)
      = 2 * oddKernel ((1 / 6 : ℝ) : UnitAddCircle) s + 2 * oddKernel ((2 / 3 : ℝ) : UnitAddCircle) s := by
  have h3 := hasSum_int_oddKernel (1 / 3) (by positivity : 0 < s / 4)
  have he : HasSum (fun k : ℤ => (((2 * k : ℤ) : ℝ) + 1 / 3) * Real.exp (-Real.pi * (((2 * k : ℤ) : ℝ) + 1 / 3) ^ 2 * (s / 4)))
      (2 * oddKernel ((1 / 6 : ℝ) : UnitAddCircle) s) := by
    have := (hasSum_int_oddKernel (1 / 6) hs).mul_left 2
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (2 * (k : ℝ) + 1 / 3) ^ 2 * (s / 4) = -Real.pi * ((k : ℝ) + 1 / 6) ^ 2 * s by ring]; ring
  have ho : HasSum (fun k : ℤ => (((2 * k + 1 : ℤ) : ℝ) + 1 / 3) * Real.exp (-Real.pi * (((2 * k + 1 : ℤ) : ℝ) + 1 / 3) ^ 2 * (s / 4)))
      (2 * oddKernel ((2 / 3 : ℝ) : UnitAddCircle) s) := by
    have := (hasSum_int_oddKernel (2 / 3) hs).mul_left 2
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (2 * (k : ℝ) + 1 + 1 / 3) ^ 2 * (s / 4) = -Real.pi * ((k : ℝ) + 2 / 3) ^ 2 * s by ring]; ring
  have := c36_int_even_odd (f := fun n : ℤ => ((n : ℝ) + 1 / 3) * Real.exp (-Real.pi * ((n : ℝ) + 1 / 3) ^ 2 * (s / 4))) he ho
  exact h3.unique this

theorem C36_kernel_pos {t : ℝ} (ht : 0 < t) :
    0 < oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) * evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) +
      oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) * evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) := by
  have hs : 0 < 36 * t := by positivity
  have hB := c36_oddKernel_third_pos_all hs
  have hQ := c36_oddKernel_third_pos_all (by positivity : 0 < 36 * t / 4)
  have hid := c36_sixth_id hs
  rw [c36_odd23] at hid ⊢
  have hAB : 0 < oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) - oddKernel ((1 / 3 : ℝ) : UnitAddCircle) (36 * t) := by
    linarith
  have hE := even_diff_pos (by positivity : 0 < 12 * t)
  have hEh := c36_evenKernel_pos (1 / 2) (by positivity : 0 < 12 * t)
  have hE0 : 0 < evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) := by linarith
  have h1 := mul_pos hAB hE0
  have h2 := mul_pos hB hE
  nlinarith


/- 36a1: Lambda(1) > 0 and the conditional close (rank 0 + normalization -> WeakBSD), transplanted from E32. -/
open MeasureTheory Set

lemma cmFEPairS_strong (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    IsStrongFEPair (cmFEPairS a b α β hα hβ) := ⟨rfl, rfl⟩

noncomputable def C36K (x : ℝ) : ℝ :=
  evenKernel ((0 : ℝ) : UnitAddCircle) (12 * x) * oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * x)
    + evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * x) * oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * x)

theorem C36K_pos {x : ℝ} (hx : 0 < x) : 0 < C36K x := by
  have := C36_kernel_pos hx
  unfold C36K; linarith [mul_comm (oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * x))
    (evenKernel ((0 : ℝ) : UnitAddCircle) (12 * x)),
    mul_comm (oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * x))
    (evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * x))]

theorem LambdaC36'_one_ne_zero : LambdaC36' 1 ≠ 0 := by
  have h1 := (cmFEPairS_strong ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36
    (by norm_num) (by norm_num)).hasMellin 1
  have h2 := (cmFEPairS_strong ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36
    (by norm_num) (by norm_num)).hasMellin 1
  have hw : ∀ (F : ℝ → ℂ), mellin F 1 = ∫ x in Set.Ioi (0 : ℝ), F x := by
    intro F; unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp
  have hc1 := h1.1; unfold MellinConvergent at hc1
  have hc1' : IntegrableOn (fun x => (cmFEPairS ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36
      (by norm_num) (by norm_num)).f x) (Set.Ioi 0) := hc1.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hc2 := h2.1; unfold MellinConvergent at hc2
  have hc2' : IntegrableOn (fun x => (cmFEPairS ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36
      (by norm_num) (by norm_num)).f x) (Set.Ioi 0) := hc2.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hsum : LambdaC36' 1 = ∫ x in Set.Ioi (0 : ℝ), ((C36K x : ℝ) : ℂ) := by
    unfold LambdaC36'
    rw [← h1.2, ← h2.2, hw, hw, ← integral_add hc1' hc2']
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [cmFEPairS, C36K]; push_cast; ring
  have hint : IntegrableOn C36K (Set.Ioi 0) := by
    have : IntegrableOn (fun x => ((C36K x : ℝ) : ℂ)) (Set.Ioi 0) := by
      refine (hc1'.add hc2').congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, cmFEPairS, C36K]; push_cast; ring
    exact this.re
  have hpos : 0 < ∫ x in Set.Ioi (0 : ℝ), C36K x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (f := C36K) (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun x hx => (C36K_pos hx).le)) hint).mpr ?_
    have : Function.support C36K ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext x; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]
      exact ⟨fun h => h.2, fun h => ⟨(C36K_pos h).ne', h⟩⟩
    rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  rw [hsum, integral_complex_ofReal]
  exact_mod_cast hpos.ne'

namespace C36R
def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).toAffine
end C36R

/-- THE 36a1 CLOSE, conditional on exactly two walls: rank 0 and the normalization identity. -/
theorem C36_weakBSD_of_walls (hrank : Module.finrank ℤ C36R.E.Point = 0) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaC36' s * G s = C36R.E.LSeries s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E := by
  have hd : Differentiable ℂ (fun s => LambdaC36' s * G s) := LambdaC36'_differentiable.mul hG
  refine ⟨fun s => LambdaC36' s * G s, ⟨fun z => (hd.analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have h0 : meromorphicOrderAt (fun s => LambdaC36' s * G s) 1 = 0 :=
    meromorphicOrderAt_eq_zero_of_analytic (L := fun s => LambdaC36' s * G s)
      ((LambdaC36'_differentiable.analyticAt 1).mul (hG.analyticAt 1))
      (mul_ne_zero LambdaC36'_one_ne_zero hG1)
  rw [h0, hrank]
  rfl


/- 36a1 FINAL ASSEMBLY (conditional on the last named arithmetic facts + rank 0). Everything analytic,
   the prime values for p >= 5, the Euler-product wall and the normalization are CLEAN pieces above. -/
theorem C36R_LSeries_eq (hA : ∀ n : ℕ, C36Q.LFunction n = c36 n) (s : ℂ) :
    C36R.E.LSeries s = LSeries (fun n => (c36 n : ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  show ((C36Q.LFunction n : ℤ) : ℂ) = _
  rw [hA n]

theorem C36_weakBSD_of_arith (hrank : Module.finrank ℤ C36R.E.Point = 0)
    (c : ArithmeticFunction ℤ) (hc : ∀ n, c n = c36 n) (hm : c.IsMultiplicative)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k))
    (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (hc23 : c36 2 = 0 ∧ c36 3 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E := by
  have hprime : ∀ p, p.Prime → C36Q.LFunction p = c p := by
    intro p hp
    rw [hc]
    by_cases h23 : p = 2 ∨ p = 3
    · have := hbad p h23 1 le_rfl
      rw [pow_one] at this
      rw [this]
      rcases h23 with rfl | rfl
      · exact hc23.1.symm
      · exact hc23.2.symm
    · push_neg at h23
      haveI : Fact p.Prime := ⟨hp⟩
      have h5 : 5 ≤ p := by
        have := hp.two_le
        rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
        · exact absurd h h23.1
        · exact absurd h h23.2
        · exact absurd hp (by rw [h]; decide)
        · exact h
      exact c36_hprime_ge5 p h5
  have hA0 := C36_wallA hbad c hm hprime hrec
  have hA : ∀ n : ℕ, C36Q.LFunction n = c36 n := fun n => by rw [hA0 n, hc]
  refine C36_weakBSD_of_walls hrank (G := GnormC36) ?_ ?_ ?_
  · unfold GnormC36
    exact ((differentiable_const _).mul ((differentiable_id.const_mul _).cexp)).mul
      Complex.differentiable_one_div_Gamma
  · unfold GnormC36
    rw [Complex.Gamma_one, inv_one, mul_one]
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  · intro s hs
    rw [C36_hB hs, C36R_LSeries_eq hA]


theorem c36_two_three : c36 2 = 0 ∧ c36 3 = 0 := by decide

theorem C36_weakBSD_of_arith2 (hrank : Module.finrank ℤ C36R.E.Point = 0)
    (c : ArithmeticFunction ℤ) (hc : ∀ n, c n = c36 n) (hm : c.IsMultiplicative)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k))
    (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E :=
  C36_weakBSD_of_arith hrank c hc hm hrec hbad c36_two_three


open IsDedekindDomain WithZero IsDiscreteValuationRing


theorem C36Q_c₄ : C36Q.c₄ = 0 := by
  simp [C36Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

theorem pow12_ne_exp_n (x : ℤᵐ⁰) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n) : x ^ 12 ≠ exp n := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := n)).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    apply hn
    refine ⟨WithZero.log x, ?_⟩
    rw [← this, nsmul_eq_mul]
    push_cast
    ring

section redC
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem val_Δ_vc_ne_one_gen (W : WeierstrassCurve K) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n))
    (C : WeierstrassCurve.VariableChange K) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ ≠ 1 := by
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hW]
  intro h
  apply pow12_ne_exp_n (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ)) n hn
  have h6 : exp (-n) * exp n = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 12 *
        (exp (-n) * exp n) := by rw [h6, mul_one]
    _ = exp n := by rw [← mul_assoc, h, one_mul]

theorem not_good_minimal_gen (W : WeierstrassCurve K) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n)) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  exact val_Δ_vc_ne_one_gen R W n hn hW _ h.goodReduction

theorem not_mult_c4_zero_vc (W : WeierstrassCurve K) (hc : W.c₄ = 0)
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) : False := by
  rw [WeierstrassCurve.variableChange_c₄, hc, mul_zero, map_zero] at hc'
  exact zero_ne_one hc'

theorem not_mult_minimal_c4 (W : WeierstrassCurve K) (hc : W.c₄ = 0) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := fun h =>
  not_mult_c4_zero_vc R W hc _ h.multiplicativeReduction
end redC

theorem dvr_val_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 3) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((3 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((3 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((3 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((3 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

theorem C36_Δval_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C36Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(4 : ℤ)) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ, map_neg, map_ofNat]
  rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
  norm_num

theorem C36_Δval_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C36Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(3 : ℤ)) := by
  have h2 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
    have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h3 := dvr_val_three v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ, map_neg, map_ofNat]
  rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
  norm_num

theorem C36_c4_bc (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    (C36Q.baseChange (v.adicCompletion ℚ)).c₄ = 0 := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, C36Q_c₄, map_zero]

theorem C36_local_of_val (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℤ)
    (hn : ¬ (12 : ℤ) ∣ n)
    (hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C36Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-n)) (k : ℕ) (hk : 1 ≤ k) :
    (C36Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 := by
  have hm := not_mult_minimal_c4 (v.adicCompletionIntegers ℚ) _ (C36_c4_bc v)
  refine WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_good_minimal_gen _ _ n hn hΔ) hm (fun h => hm h.toHasMultiplicativeReduction) ?_ k hk
  rw [card_residueField_adicCompletionIntegers_rat]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt

theorem C36_LFunction_ppow_of_local (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (C36Q.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : C36Q.LFunction (p ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · have := hloc k hk
    rwa [hcard v, hpv] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => C36Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpv.symm)))

theorem C36_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    C36Q.LFunction (p ^ k) = 0 := by
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    exact C36_LFunction_ppow_of_local 2 Nat.prime_two v hp2
      (fun j hj => C36_local_of_val v 4 (by decide) (C36_Δval_two v hv) j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    exact C36_LFunction_ppow_of_local 3 Nat.prime_three v hp3
      (fun j hj => C36_local_of_val v 3 (by decide) (C36_Δval_three v hv) j hj) k hk


namespace C36D

theorem sqc {a b c : ℤ} (h : IsCoprime a b) (e : a * b = c ^ 2) : ∃ a0, a = a0 ^ 2 ∨ a = -a0 ^ 2 :=
  Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) e

theorem not_both3 {a b : ℤ} (h : IsCoprime a b) (ha : (3:ℤ) ∣ a) (hb : (3:ℤ) ∣ b) : False := by
  have := Int.isUnit_iff.mp (h.isUnit_of_dvd' ha hb)
  omega

theorem sq_eq_sq_nonneg {a b : ℤ} (h : (a ^ 2) ^ 2 = (b ^ 2) ^ 2) : a ^ 2 = b ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · nlinarith [sq_nonneg a, sq_nonneg b]

/-- fourth-power split of a coprime product -/
theorem H4 {a b f : ℤ} (hc : IsCoprime a b) (hf : f ≠ 0) (h : a * b = f ^ 4) :
    ∃ r s, IsCoprime r s ∧ f ^ 2 = r ^ 2 * s ^ 2 ∧
      ((a = r ^ 4 ∧ b = s ^ 4) ∨ (a = -r ^ 4 ∧ b = -s ^ 4)) := by
  have hf4 : 0 < f ^ 4 := by positivity
  obtain ⟨a0, ha⟩ := sqc hc (c := f ^ 2) (by rw [h]; ring)
  obtain ⟨b0, hb⟩ := sqc hc.symm (c := f ^ 2) (by rw [mul_comm, h]; ring)
  have hab0 : IsCoprime a0 b0 := by
    apply IsCoprime.of_isCoprime_of_dvd_right (IsCoprime.of_isCoprime_of_dvd_left hc _)
    · rcases hb with hb | hb <;> rw [hb] <;> simp [pow_two]
    · rcases ha with ha | ha <;> rw [ha] <;> simp [pow_two]
  -- same sign
  have key : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a = ε * a0 ^ 2 ∧ b = ε * b0 ^ 2 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ⟨1, Or.inl rfl, by rw [ha]; ring, by rw [hb]; ring⟩
    · exfalso; rw [ha, hb] at h; nlinarith [sq_nonneg a0, sq_nonneg b0, mul_nonneg (sq_nonneg a0) (sq_nonneg b0)]
    · exfalso; rw [ha, hb] at h; nlinarith [sq_nonneg a0, sq_nonneg b0, mul_nonneg (sq_nonneg a0) (sq_nonneg b0)]
    · exact ⟨-1, Or.inr rfl, by rw [ha]; ring, by rw [hb]; ring⟩
  obtain ⟨ε, hε, ha', hb'⟩ := key
  have hp : (a0 * b0) ^ 2 = (f ^ 2) ^ 2 := by
    have : a * b = ε ^ 2 * (a0 * b0) ^ 2 := by rw [ha', hb']; ring
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [hε2, one_mul, h] at this; rw [← this]; ring
  -- a0 b0 = ± f^2
  obtain ⟨c0, hc0, hcb⟩ : ∃ c0 : ℤ, a0 * c0 = (f) ^ 2 ∧ (c0 = b0 ∨ c0 = -b0) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with h1 | h1
    · exact ⟨b0, by linear_combination h1, Or.inl rfl⟩
    · exact ⟨-b0, by linear_combination -h1, Or.inr rfl⟩
  have hcop2 : IsCoprime a0 c0 := by
    rcases hcb with rfl | rfl
    · exact hab0
    · exact hab0.neg_right
  obtain ⟨r, hr⟩ := sqc hcop2 hc0
  obtain ⟨s, hs⟩ := sqc hcop2.symm (c := f) (by rw [mul_comm]; exact hc0)
  have hr4 : a0 ^ 2 = r ^ 4 := by rcases hr with hr | hr <;> rw [hr] <;> ring
  have hs4 : b0 ^ 2 = s ^ 4 := by
    have : c0 ^ 2 = b0 ^ 2 := by rcases hcb with rfl | rfl <;> ring
    rw [← this]; rcases hs with hs | hs <;> rw [hs] <;> ring
  have hrs : IsCoprime r s := by
    refine (hcop2.of_isCoprime_of_dvd_left ?_).of_isCoprime_of_dvd_right ?_
    · rcases hr with hr | hr <;> rw [hr] <;> simp [pow_two]
    · rcases hs with hs | hs <;> rw [hs] <;> simp [pow_two]
  refine ⟨r, s, hrs, ?_, ?_⟩
  · have : (a0 * b0) ^ 2 = (r * s) ^ 4 := by rw [mul_pow, mul_pow, hr4, hs4]
    rw [this] at hp
    rw [← mul_pow]
    exact sq_eq_sq_nonneg (by linear_combination -hp)
  · rcases hε with rfl | rfl
    · left; constructor <;> [rw [ha', hr4]; rw [hb', hs4]] <;> ring
    · right; constructor <;> [rw [ha', hr4]; rw [hb', hs4]] <;> ring

theorem H3 {u v f : ℤ} (hc : IsCoprime u v) (hf : f ≠ 0) (h : u * v = 3 * f ^ 4) :
    ∃ r s, IsCoprime r s ∧ f ^ 2 = r ^ 2 * s ^ 2 ∧
      ((u = 3 * r ^ 4 ∧ v = s ^ 4) ∨ (u = -3 * r ^ 4 ∧ v = -s ^ 4) ∨
       (u = r ^ 4 ∧ v = 3 * s ^ 4) ∨ (u = -r ^ 4 ∧ v = -3 * s ^ 4)) := by
  have h3 : (3:ℤ) ∣ u * v := ⟨f ^ 4, h⟩
  rcases Int.prime_three.dvd_or_dvd h3 with ⟨u', rfl⟩ | ⟨v', rfl⟩
  · obtain ⟨r, s, hrs, hf2, hh⟩ := H4 (a := u') (b := v) hc.of_mul_left_right hf
      (by linarith [h])
    refine ⟨r, s, hrs, hf2, ?_⟩
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rw [h1], h2⟩
    · right; left; exact ⟨by rw [h1]; ring, h2⟩
  · obtain ⟨r, s, hrs, hf2, hh⟩ := H4 (a := u) (b := v') hc.of_mul_right_right hf
      (by linarith [h])
    refine ⟨r, s, hrs, hf2, ?_⟩
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; right; left; exact ⟨h1, by rw [h2]⟩
    · right; right; right; exact ⟨h1, by rw [h2]; ring⟩

end C36D

namespace C36D

theorem dvd3_of_zmod {a : ℤ} (h : (a : ZMod 3) = 0) : (3:ℤ) ∣ a := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 h
  exact_mod_cast this

theorem three_q1 {m e n : ℤ} (hme : IsCoprime m e) (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    ¬ (3:ℤ) ∣ n := by
  intro h3n
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  have key : ∀ a b c : ZMod 3, a = 0 → a ^ 2 = b ^ 4 - 3 * b ^ 2 * c ^ 2 + 3 * c ^ 4 → b = 0 := by
    decide
  have hn0 : (n : ZMod 3) = 0 := by
    obtain ⟨k, rfl⟩ := h3n; push_cast; rw [show (3 : ZMod 3) = 0 by rfl]; ring
  have hm3 := dvd3_of_zmod (key _ _ _ hn0 hz)
  obtain ⟨m', rfl⟩ := hm3
  obtain ⟨n', rfl⟩ := h3n
  have h9 : 3 * e ^ 4 = 3 * (3 * (n' ^ 2 - 9 * m' ^ 4 + 3 * m' ^ 2 * e ^ 2)) := by linear_combination -h
  have he4 : (3:ℤ) ∣ e ^ 4 := ⟨_, mul_left_cancel₀ three_ne_zero h9⟩
  exact not_both3 hme (dvd_mul_right 3 m') (Int.prime_three.dvd_of_dvd_pow he4)

theorem three_q1p {M E N : ℤ} (hME : IsCoprime M E) (h : N ^ 2 = M ^ 4 + 6 * M ^ 2 * E ^ 2 - 3 * E ^ 4) :
    ¬ (3:ℤ) ∣ N := by
  intro h3n
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  have key : ∀ a b c : ZMod 3, a = 0 → a ^ 2 = b ^ 4 + 6 * b ^ 2 * c ^ 2 - 3 * c ^ 4 → b = 0 := by
    decide
  have hn0 : (N : ZMod 3) = 0 := by
    obtain ⟨k, rfl⟩ := h3n; push_cast; rw [show (3 : ZMod 3) = 0 by rfl]; ring
  have hm3 := dvd3_of_zmod (key _ _ _ hn0 hz)
  obtain ⟨m', rfl⟩ := hm3
  obtain ⟨n', rfl⟩ := h3n
  have h9 : 3 * E ^ 4 = 3 * (3 * (9 * m' ^ 4 + 6 * m' ^ 2 * E ^ 2 - n' ^ 2)) := by linear_combination h
  have he4 : (3:ℤ) ∣ E ^ 4 := ⟨_, mul_left_cancel₀ three_ne_zero h9⟩
  exact not_both3 hME (dvd_mul_right 3 m') (Int.prime_three.dvd_of_dvd_pow he4)

theorem cop1 {u v m e n : ℤ} (hme : IsCoprime m e) (h3 : ¬ (3:ℤ) ∣ n)
    (hd : v - u = m ^ 2 - 6 * e ^ 2) (hs : u + v = n) (hp : u * v = 3 * e ^ 4) (he : e ≠ 0) :
    IsCoprime u v := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨rfl, rfl⟩
    have : e ^ 4 = 0 := by linarith
    exact he (pow_eq_zero_iff (by norm_num) |>.1 this)
  · intro p hq hpu hpv
    have hpn : p ∣ n := hs ▸ dvd_add hpu hpv
    have hpe4 : p ∣ 3 * e ^ 4 := hp ▸ dvd_mul_of_dvd_left hpu v
    rcases hq.dvd_or_dvd hpe4 with h | h
    · have : IsCoprime (3:ℤ) n := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3
      exact hq.not_isUnit (this.isUnit_of_dvd' h hpn)
    · have hpe := hq.dvd_of_dvd_pow h
      have hpm2 : p ∣ m ^ 2 := by
        have : m ^ 2 = (v - u) + 6 * e ^ 2 := by linarith
        rw [this]; exact dvd_add (dvd_sub hpv hpu) (Dvd.dvd.mul_left (dvd_pow hpe two_ne_zero) 6)
      exact hq.not_isUnit (hme.isUnit_of_dvd' (hq.dvd_of_dvd_pow hpm2) hpe)

theorem cop2 {u v M E N : ℤ} (hME : IsCoprime M E) (h3 : ¬ (3:ℤ) ∣ N)
    (hs : u + v = M ^ 2 + 3 * E ^ 2) (hd : (v - u) ^ 2 = N ^ 2) (hp : u * v = 3 * E ^ 4) (hE : E ≠ 0) :
    IsCoprime u v := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨rfl, rfl⟩
    have : E ^ 4 = 0 := by linarith
    exact hE (pow_eq_zero_iff (by norm_num) |>.1 this)
  · intro p hq hpu hpv
    have hpN : p ∣ N := hq.dvd_of_dvd_pow (hd ▸ dvd_pow (dvd_sub hpv hpu) two_ne_zero)
    have hpe4 : p ∣ 3 * E ^ 4 := hp ▸ dvd_mul_of_dvd_left hpu v
    rcases hq.dvd_or_dvd hpe4 with h | h
    · have : IsCoprime (3:ℤ) N := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3
      exact hq.not_isUnit (this.isUnit_of_dvd' h hpN)
    · have hpe := hq.dvd_of_dvd_pow h
      have hpm2 : p ∣ M ^ 2 := by
        have : M ^ 2 = (u + v) - 3 * E ^ 2 := by linarith
        rw [this]; exact dvd_sub (dvd_add hpu hpv) (Dvd.dvd.mul_left (dvd_pow hpe two_ne_zero) 3)
      exact hq.not_isUnit (hME.isUnit_of_dvd' (hq.dvd_of_dvd_pow hpm2) hpe)

theorem e3 {e r s : ℤ} (hf : e ^ 2 = r ^ 2 * s ^ 2) (h : (3:ℤ) ∣ s ∨ (3:ℤ) ∣ r) : (3:ℤ) ∣ e := by
  apply Int.prime_three.dvd_of_dvd_pow (n := 2)
  rw [hf]
  rcases h with h | h
  · exact Dvd.dvd.mul_left (dvd_pow h two_ne_zero) _
  · exact Dvd.dvd.mul_right (dvd_pow h two_ne_zero) _

theorem core1 {u v m e n : ℤ} (hme : IsCoprime m e) (h3 : ¬ (3:ℤ) ∣ n)
    (hd : v - u = m ^ 2 - 6 * e ^ 2) (hs : u + v = n) (hp : u * v = 3 * e ^ 4) (he : e ≠ 0) :
    ∃ a b, IsCoprime a b ∧ m ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 ∧ e ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨r, s, hrs, hf2, hh⟩ := H3 (cop1 hme h3 hd hs hp he) he hp
  have hm : m ^ 2 = v - u + 6 * (r ^ 2 * s ^ 2) := by rw [← hf2]; linarith
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨s, r, hrs.symm, by rw [hm, h1, h2]; ring, by rw [hf2]; ring⟩
  · exfalso
    have hz := congrArg (Int.cast : ℤ → ZMod 3)
      (show m ^ 2 = -s ^ 4 + 3 * r ^ 4 + 6 * r ^ 2 * s ^ 2 by rw [hm, h1, h2]; ring)
    push_cast at hz
    have key : ∀ a b c : ZMod 3, a ^ 2 = -b ^ 4 + 3 * c ^ 4 + 6 * c ^ 2 * b ^ 2 → a = 0 ∧ b = 0 := by
      decide
    obtain ⟨hm0, hs0⟩ := key _ _ _ hz
    exact not_both3 hme (dvd3_of_zmod hm0) (e3 hf2 (Or.inl (dvd3_of_zmod hs0)))
  · exfalso
    have hz := congrArg (Int.cast : ℤ → ZMod 3)
      (show m ^ 2 = -r ^ 4 + 3 * s ^ 4 + 6 * s ^ 2 * r ^ 2 by rw [hm, h1, h2]; ring)
    push_cast at hz
    have key : ∀ a b c : ZMod 3, a ^ 2 = -b ^ 4 + 3 * c ^ 4 + 6 * c ^ 2 * b ^ 2 → a = 0 ∧ b = 0 := by
      decide
    obtain ⟨hm0, hs0⟩ := key _ _ _ hz
    exact not_both3 hme (dvd3_of_zmod hm0) (e3 hf2 (Or.inr (dvd3_of_zmod hs0)))
  · exact ⟨r, s, hrs, by rw [hm, h1, h2]; ring, hf2⟩

theorem core2 {u v M E N : ℤ} (hME : IsCoprime M E) (h3 : ¬ (3:ℤ) ∣ N)
    (hs : u + v = M ^ 2 + 3 * E ^ 2) (hd : (v - u) ^ 2 = N ^ 2) (hp : u * v = 3 * E ^ 4) (hE : E ≠ 0) :
    ∃ a b, IsCoprime a b ∧ M ^ 2 = a ^ 4 - 3 * a ^ 2 * b ^ 2 + 3 * b ^ 4 ∧ E ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨r, s, hrs, hf2, hh⟩ := H3 (cop2 hME h3 hs hd hp hE) hE hp
  have hE2 : 0 < E ^ 2 := by positivity
  have hM : M ^ 2 = u + v - 3 * (r ^ 2 * s ^ 2) := by rw [← hf2]; linarith
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨s, r, hrs.symm, by rw [hM, h1, h2]; ring, by rw [hf2]; ring⟩
  · exfalso; rw [h1, h2] at hs; nlinarith [sq_nonneg M, pow_two_nonneg (r ^ 2), pow_two_nonneg (s ^ 2)]
  · exact ⟨r, s, hrs, by rw [hM, h1, h2]; ring, hf2⟩
  · exfalso; rw [h1, h2] at hs; nlinarith [sq_nonneg M, pow_two_nonneg (r ^ 2), pow_two_nonneg (s ^ 2)]

end C36D

namespace C36D

theorem s2 {M E N : ℤ} (hME : IsCoprime M E) (hE : E ≠ 0)
    (h : N ^ 2 = M ^ 4 + 6 * M ^ 2 * E ^ 2 - 3 * E ^ 4) :
    ∃ a b, IsCoprime a b ∧ M ^ 2 = a ^ 4 - 3 * a ^ 2 * b ^ 2 + 3 * b ^ 4 ∧ E ^ 2 = a ^ 2 * b ^ 2 := by
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 → c = a ^ 2 + 3 * b ^ 2 := by
    decide
  have h2 : ((N : ℤ) : ZMod 2) = ((M ^ 2 + 3 * E ^ 2 : ℤ) : ZMod 2) := by
    push_cast; exact key _ _ _ hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = (M ^ 2 + 3 * E ^ 2) - N := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + N)) = 4 * (3 * E ^ 4) := by
    linear_combination (2 * k + (M ^ 2 + 3 * E ^ 2) - N + 2 * N) * e1 - h
  exact core2 hME (three_q1p hME h) (u := k) (v := k + N) (by linarith) (by ring)
    (mul_left_cancel₀ (by norm_num) hp4) hE

theorem s1pre {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0)
    (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    ∃ a b m', IsCoprime a b ∧ m' ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 ∧
      ((m' ^ 2 = 4 * m ^ 2 ∧ e ^ 2 = a ^ 2 * b ^ 2) ∨ (m' ^ 2 = m ^ 2 ∧ e ^ 2 = 4 * (a ^ 2 * b ^ 2))) := by
  have h3 := three_q1 hme h
  rcases Int.emod_two_eq_zero_or_one e with hev | hod
  · obtain ⟨f, rfl⟩ : (2:ℤ) ∣ e := Int.dvd_of_emod_eq_zero hev
    have hf : f ≠ 0 := by rintro rfl; simp at he
    have hz := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at hz
    have key : ∀ a b c : ZMod 2, a ^ 2 = b ^ 4 - 3 * b ^ 2 * (2 * c) ^ 2 + 3 * (2 * c) ^ 4 →
        b ^ 2 - 6 * c ^ 2 = a := by decide
    have h2 : ((m ^ 2 - 6 * f ^ 2 : ℤ) : ZMod 2) = ((n : ℤ) : ZMod 2) := by
      push_cast; exact key _ _ _ hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
    have e1 : 2 * k = n - (m ^ 2 - 6 * f ^ 2) := by push_cast at hk; linarith
    have hp4 : 4 * (k * (k + (m ^ 2 - 6 * f ^ 2))) = 4 * (3 * f ^ 4) := by
      linear_combination (2 * k + n - (m ^ 2 - 6 * f ^ 2) + 2 * (m ^ 2 - 6 * f ^ 2)) * e1 + h
    obtain ⟨a, b, hab, hm, hfab⟩ := core1 (u := k) (v := k + (m ^ 2 - 6 * f ^ 2)) (n := n)
      hme.of_mul_right_right h3 (by ring) (by linarith) (mul_left_cancel₀ (by norm_num) hp4) hf
    exact ⟨a, b, m, hab, hm, Or.inr ⟨rfl, by rw [mul_pow, hfab]; ring⟩⟩
  · have h2e : IsCoprime (2:ℤ) e :=
      (Int.prime_two.irreducible.coprime_iff_not_dvd).2 (by omega)
    have h34 : ¬ (3:ℤ) ∣ 4 * n := by
      intro hd
      rcases Int.prime_three.dvd_or_dvd hd with hd | hd
      · norm_num at hd
      · exact h3 hd
    obtain ⟨a, b, hab, hm, hfab⟩ := core1 (u := 2 * n - (2 * m ^ 2 - 3 * e ^ 2))
      (v := 2 * n + (2 * m ^ 2 - 3 * e ^ 2)) (m := 2 * m) (n := 4 * n)
      (h2e.mul_left hme) h34 (by ring) (by ring) (by linear_combination 4 * h) he
    exact ⟨a, b, 2 * m, hab, hm, Or.inl ⟨by ring, hfab⟩⟩

theorem pm1 {b : ℤ} (hb : b ≠ 0) (h : 0 ≤ 1 + 6 * b ^ 2 - 3 * b ^ 4) : b ^ 2 = 1 := by
  have hb1 : |b| ≤ 1 := by
    by_contra hc
    push_neg at hc
    have : 4 ≤ b ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
    nlinarith
  have := abs_le.mp hb1
  have : b = 1 ∨ b = -1 := by omega
  rcases this with rfl | rfl <;> norm_num

theorem two_le_sq {a : ℤ} (ha : a ≠ 0) (h1 : a ^ 2 ≠ 1) : 2 ≤ a ^ 2 := by
  have : 0 < a ^ 2 := by positivity
  have : 1 ≤ a ^ 2 := this
  exact lt_of_le_of_ne this (Ne.symm h1)

theorem s1 {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0)
    (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    m ^ 2 = e ^ 2 ∨ ∃ s r N : ℤ, IsCoprime s r ∧ N ^ 2 = s ^ 4 + 6 * s ^ 2 * r ^ 2 - 3 * r ^ 4 ∧
      r ≠ 0 ∧ r ^ 2 < e ^ 2 ∧ s ^ 2 ≠ 1 := by
  obtain ⟨a, b, m', hab, hm', hc⟩ := s1pre hme he h
  have he2 : 0 < e ^ 2 := by positivity
  have hab0 : a ≠ 0 ∧ b ≠ 0 := by
    constructor <;> rintro rfl <;> rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2 <;> simp [h2] at he2
  by_cases ha1 : a ^ 2 = 1
  · left
    have hb := pm1 hab0.2 (by rw [show (1:ℤ) = a ^ 4 by nlinarith [ha1]] ; nlinarith [sq_nonneg m', ha1])
    have hm4 : m' ^ 2 = 4 := by
      rw [hm', show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, ha1, hb]; norm_num
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, ha1, hb]; linarith
    · rw [h2, ha1, hb]; linarith
  · right
    have h2a := two_le_sq hab0.1 ha1
    have hb2 : 0 < b ^ 2 := by have := hab0.2; positivity
    refine ⟨a, b, m', hab, ?_, hab0.2, ?_, ha1⟩
    · rw [← hm']
    · rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> nlinarith

theorem q1_desc : ∀ k : ℕ, ∀ m e n : ℤ, e.natAbs = k → e ≠ 0 → IsCoprime m e →
    n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 → m ^ 2 = e ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m e n hk he hme h
  rcases s1 hme he h with h1 | ⟨s, r, N, hsr, hN, hr0, hlt, hs1⟩
  · exact h1
  exfalso
  obtain ⟨a, b, hab, hs2, hr2⟩ := s2 hsr hr0 hN
  have hb0 : b ≠ 0 := by rintro rfl; simp at hr2; exact hr0 hr2
  have ha0 : a ≠ 0 := by rintro rfl; simp at hr2; exact hr0 hr2
  have ha1 : 1 ≤ a ^ 2 := by have : 0 < a ^ 2 := by positivity
                             exact this
  have hble : b ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith [sq_nonneg b]
  have hlt' : b.natAbs < k := by rw [← hk]; exact Int.natAbs_lt_iff_sq_lt.2 (by linarith)
  have hab2 := ih _ hlt' a b s rfl hb0 hab hs2
  have hu : IsUnit a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab2 with h' | h'
    · exact hab.isUnit_of_dvd' dvd_rfl (by rw [h'])
    · exact hab.isUnit_of_dvd' dvd_rfl (by rw [h']; exact neg_dvd.2 dvd_rfl)
  have ha2 : a ^ 2 = 1 := by
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> norm_num
  apply hs1
  rw [hs2, show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, ← hab2, ha2]; norm_num

end C36D

namespace C36D

theorem rat_sq_ne_three (r : ℚ) : r ^ 2 ≠ 3 := by
  intro h
  have hs : Real.sqrt ((3:ℕ) : ℝ) = ((|r| : ℚ) : ℝ) := by
    rw [show ((3:ℕ):ℝ) = ((r ^ 2 : ℚ) : ℝ) by rw [h]; norm_num]
    push_cast
    rw [Real.sqrt_sq_eq_abs]
  exact Nat.prime_three.irrational_sqrt ⟨|r|, hs.symm⟩

/-- integer quartic over ℚ: u⁴ - 3u² + 3 = T² forces u² = 1 -/
theorem rat_quartic (u T : ℚ) (h : u ^ 4 - 3 * u ^ 2 + 3 = T ^ 2) : u ^ 2 = 1 := by
  set m : ℤ := u.num
  set e : ℤ := (u.den : ℤ)
  have he : (e : ℚ) ≠ 0 := by simp [e]
  have he0 : e ≠ 0 := by exact_mod_cast he
  have hu : u = (m : ℚ) / e := (Rat.num_div_den u).symm
  have hkey : (T * (e : ℚ) ^ 2) ^ 2 = (m : ℚ) ^ 4 - 3 * (m : ℚ) ^ 2 * (e : ℚ) ^ 2 + 3 * (e : ℚ) ^ 4 := by
    rw [hu] at h; field_simp at h; linear_combination -h
  obtain ⟨n, hn⟩ := rat_sq_int_is_int (T * (e : ℚ) ^ 2) (m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4)
    (by rw [hkey]; push_cast; ring)
  have hint : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 := by
    have : ((n ^ 2 : ℤ) : ℚ) = ((m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 : ℤ) : ℚ) := by
      push_cast; rw [hn, hkey]
    exact_mod_cast this
  have hcop : IsCoprime m e := Int.isCoprime_iff_gcd_eq_one.mpr u.reduced
  have hme := q1_desc _ m e n rfl he0 hcop hint
  rw [hu, div_pow]
  have : ((m : ℚ)) ^ 2 = (e : ℚ) ^ 2 := by exact_mod_cast hme
  rw [this, div_self (pow_ne_zero 2 he)]

theorem quart_id {P Q R : ℚ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (key : (P ^ 4 - 12 * Q * P ^ 2 + 48 * Q ^ 2) * P ^ 2 = R ^ 2) :
    (P ^ 2 / (4 * Q)) ^ 2 - 3 * (P ^ 2 / (4 * Q)) + 3 = (R / (4 * Q * P)) ^ 2 := by
  rw [← sub_eq_zero]
  have : (P ^ 2 / (4 * Q)) ^ 2 - 3 * (P ^ 2 / (4 * Q)) + 3 - (R / (4 * Q * P)) ^ 2 =
      ((P ^ 4 - 12 * Q * P ^ 2 + 48 * Q ^ 2) * P ^ 2 - R ^ 2) / (16 * Q ^ 2 * P ^ 2) := by
    field_simp; ring
  rw [this, key, sub_self, zero_div]

theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 + 1) :
    (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3)) := by
  by_cases hy : y = 0
  · left; refine ⟨?_, hy⟩
    subst hy
    have : (x + 1) * ((x - 1/2) ^ 2 + 3/4) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · nlinarith [sq_nonneg (x - 1/2)]
  · right
    have hP : x ^ 2 + 2 * x - 2 ≠ 0 := by
      intro h0; exact rat_sq_ne_three (x + 1) (by linear_combination h0)
    have hQ : x ^ 3 + 1 ≠ 0 := by rw [← h]; positivity
    set S : ℚ := (x ^ 2 + 2 * x - 2) / (2 * y) with hS
    have hS2 : S ^ 2 = (x ^ 2 + 2 * x - 2) ^ 2 / (4 * (x ^ 3 + 1)) := by
      rw [hS, div_pow, mul_pow, h]; ring
    have hq : S ^ 4 - 3 * S ^ 2 + 3 =
        ((x ^ 6 + 20 * x ^ 3 - 8) / (4 * (x ^ 3 + 1) * (x ^ 2 + 2 * x - 2))) ^ 2 := by
      rw [show S ^ 4 = (S ^ 2) ^ 2 by ring, hS2]
      exact quart_id hP hQ (by ring)
    have h1 := rat_quartic S _ hq
    rw [hS2, div_eq_one_iff_eq (by positivity)] at h1
    have hx : x * ((x - 2) * ((x + 1) ^ 2 + 3)) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 hx with h0 | h0
    · left; refine ⟨h0, ?_⟩
      subst h0
      have : (y - 1) * (y + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h2 | h2
      · left; linarith
      · right; linarith
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · right
        have hx2 : x = 2 := by linarith
        refine ⟨hx2, ?_⟩
        subst hx2
        have : (y - 3) * (y + 3) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h2 | h2
        · left; linarith
        · right; linarith
      · exfalso; nlinarith [sq_nonneg (x + 1)]

end C36D

namespace C36R
open WeierstrassCurve WeierstrassCurve.Affine


instance : (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- the six rational points of 36a1 -/
def S : Finset (Option (ℚ × ℚ)) :=
  {none, some (-1, 0), some (0, 1), some (0, -1), some (2, 3), some (2, -3)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      rcases C36D.rat_points x y (by linear_combination he) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

/-- every rational point of y² = x³ + 1 is torsion -/
theorem isOfFinOrder (P : E.Point) : IsOfFinAddOrder P := isOfFinAddOrder_of_finite P

/-- **Rank 0 of 36a1** (y² = x³ + 1) in Mathlib's own Point group. -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end C36R


theorem C36_weakBSD_of_mult_rec (c : ArithmeticFunction ℤ) (hc : ∀ n, c n = c36 n) (hm : c.IsMultiplicative)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E :=
  C36_weakBSD_of_arith2 C36R.rank_zero c hc hm hrec (fun p hp k hk => C36_LFunction_bad p hp k hk)


/-! ===== c36 multiplicativity + Hecke recursion, ported from the E32 Gaussian template to ℤ√-3 ===== -/

theorem c36_one : c36 1 = 1 := by decide

theorem c36_two_dvd {n : ℕ} (hn : 2 ∣ n) : c36 n = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, _, h3⟩ := hab
  exfalso
  obtain ⟨k1, e1⟩ := Int.even_mul_pred_self ab.1
  obtain ⟨k2, e2⟩ := Int.even_mul_pred_self ab.2
  obtain ⟨m, rfl⟩ := hn
  push_cast at h1
  have : ab.1 + ab.2 = 2 * (m : ℤ) - 2 * ab.2 - 2 * k1 - 6 * k2 := by
    linear_combination h1 - e1 - 3 * e2
  omega

theorem c36_three_dvd {n : ℕ} (hn : 3 ∣ n) : c36 n = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, h2, _⟩ := hab
  exfalso
  have e : (ab.1 ^ 2 + 3 * ab.2 ^ 2) % 3 = 1 := by
    simp [pow_two, Int.add_emod, Int.mul_emod, h2]
  obtain ⟨m, rfl⟩ := hn
  push_cast at h1
  rw [h1] at e
  omega

def N3 (x y : ℤ) : Prop := x % 3 = 1 ∧ (x + y) % 2 = 1

instance (x y : ℤ) : Decidable (N3 x y) := by unfold N3; infer_instance

lemma mod3_iff (x : ℤ) : x % 3 = 1 ↔ (x : ZMod 3) = 1 := by
  have h := ZMod.intCast_eq_intCast_iff' x 1 3
  push_cast at h
  constructor
  · intro h'; exact h.mpr (by omega)
  · intro h'; have := h.mp h'; omega

lemma mod2_iff (x : ℤ) : x % 2 = 1 ↔ (x : ZMod 2) = 1 := by
  have h := ZMod.intCast_eq_intCast_iff' x 1 2
  push_cast at h
  constructor
  · intro h'; exact h.mpr (by omega)
  · intro h'; have := h.mp h'; omega

lemma n3_iff' (x y : ℤ) : N3 x y ↔ (x : ZMod 3) = 1 ∧ (x : ZMod 2) + (y : ZMod 2) = 1 := by
  unfold N3; rw [mod3_iff, mod2_iff, Int.cast_add]

theorem n3_mul {a b c d : ℤ} (h1 : N3 a b) (h2 : N3 c d) :
    N3 (a * c + -3 * b * d) (a * d + b * c) := by
  rw [n3_iff'] at *
  obtain ⟨ha, hab⟩ := h1
  obtain ⟨hc, hcd⟩ := h2
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h2' : (2 : ZMod 2) = 0 := by decide
  push_cast
  constructor
  · linear_combination (c : ZMod 3) * ha + hc + (-(b : ZMod 3) * d) * h3
  · linear_combination ((c : ZMod 2) + d) * hab + hcd + (-2 * (b : ZMod 2) * d) * h2'

theorem n3_div {a b c d : ℤ} (h1 : N3 a b) (h : N3 (a * c + -3 * b * d) (a * d + b * c)) :
    N3 c d := by
  rw [n3_iff'] at *
  obtain ⟨ha, hab⟩ := h1
  obtain ⟨hx, hxy⟩ := h
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h2' : (2 : ZMod 2) = 0 := by decide
  push_cast at hx hxy
  constructor
  · linear_combination hx - (c : ZMod 3) * ha + ((b : ZMod 3) * d) * h3
  · linear_combination hxy - ((c : ZMod 2) + d) * hab + (2 * (b : ZMod 2) * d) * h2'

lemma n3_neg_mul {P a b : ℤ} (hP3 : P % 3 = 2) (hP2 : P % 2 = 1) :
    N3 (P * a) (P * b) ↔ N3 (-a) (-b) := by
  rw [n3_iff', n3_iff']
  have e3 : (P : ZMod 3) = -1 := by
    have h := ZMod.intCast_eq_intCast_iff' P (-1) 3
    push_cast at h
    exact h.mpr (by omega)
  have e2 : (P : ZMod 2) = 1 := by
    have h := ZMod.intCast_eq_intCast_iff' P 1 2
    push_cast at h
    exact h.mpr (by omega)
  push_cast
  rw [e3, e2, ZMod.neg_eq_self_mod_two (a : ZMod 2), ZMod.neg_eq_self_mod_two (b : ZMod 2)]
  simp

/-! the norm-form set -/
def cS (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)

lemma c36_defM (n : ℕ) : c36 n = (cS n).sum (fun ab => ab.1) := rfl

lemma bound3 {a b n : ℤ} (h : a ^ 2 + 3 * b ^ 2 = n) : (-n ≤ a ∧ a ≤ n) ∧ (-n ≤ b ∧ b ≤ n) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - 1),
    sq_nonneg (a + 1), sq_nonneg (b - 1), sq_nonneg (b + 1)]

lemma mem_cS (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ cS n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ N3 ab.1 ab.2 := by
  unfold cS N3
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩; exact ⟨bound3 h, h, hn⟩

/-! inert primes p ≡ 2 mod 3, p odd -/
theorem inert3_dvd {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (hp2 : p ≠ 2) {a b : ℤ}
    (h : (p : ℤ) ∣ a ^ 2 + 3 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have hz : (a : ZMod p) ^ 2 + 3 * (b : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 3 * b ^ 2) p).mpr h
    push_cast at this; exact this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : ((p : ℕ) : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by exact_mod_cast h0)
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) hd'
    have := hp.out.two_le
    omega
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    set t := (a : ZMod p) / b with htdef
    have hta : t * b = a := div_mul_cancel₀ _ hb
    have ht : (t ^ 2 + 3) * (b : ZMod p) ^ 2 = 0 := by
      rw [← hz, ← hta]; ring
    have ht' : t ^ 2 + 3 = 0 := by
      rcases mul_eq_zero.mp ht with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h') hb
    set ω := (t - 1) * (2 : ZMod p)⁻¹ with hωdef
    have hω2 : 2 * ω = t - 1 := by
      rw [show 2 * ω = (t - 1) * (2 * 2⁻¹) by simp only [hωdef]; ring, mul_inv_cancel₀ h2, mul_one]
    have hq4 : 4 * (ω ^ 2 + ω + 1) = 0 := by
      have e : 4 * (ω ^ 2 + ω + 1) = (2 * ω) ^ 2 + 2 * (2 * ω) + 4 := by ring
      rw [e, hω2]; linear_combination ht'
    have hq : ω ^ 2 + ω + 1 = 0 := by
      have h4 : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      rcases mul_eq_zero.mp hq4 with h' | h'
      · exact absurd h' h4
      · exact h'
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hq
    have hω1 : ω = 1 := by rw [← cbrt_inert p h3 ω, hω3, one_pow]
    rw [hω1] at hq
    have h3z : ((3 : ℤ) : ZMod p) = 0 := by push_cast; linear_combination hq
    have hd : ((p : ℕ) : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h3z
    have hd' : p ∣ 3 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) hd'
    omega
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simpa using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

lemma inert3_split {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (hp2 : p ≠ 2) (k : ℕ) {a b : ℤ}
    (h : a ^ 2 + 3 * b ^ 2 = (p : ℤ) ^ (k + 2)) :
    ∃ a' b', a = p * a' ∧ b = p * b' ∧ a' ^ 2 + 3 * b' ^ 2 = (p : ℤ) ^ k := by
  have hd : (p : ℤ) ∣ a ^ 2 + 3 * b ^ 2 := by rw [h]; exact dvd_pow_self _ (by omega)
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert3_dvd h3 hp2 hd
  refine ⟨a', b', rfl, rfl, ?_⟩
  have hp2' : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  apply mul_left_cancel₀ hp2'
  rw [pow_add] at h
  linear_combination h

theorem c36_inert_step {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (hp2 : p ≠ 2) (k : ℕ) :
    c36 (p ^ (k + 2)) = -(p : ℤ) * c36 (p ^ k) := by
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hP3 : (p : ℤ) % 3 = 2 := by omega
  have hP2 : (p : ℤ) % 2 = 1 := by omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [c36_defM, c36_defM, Finset.mul_sum]
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (-(ab.1 / (p:ℤ)), -(ab.2 / (p:ℤ))))
    (fun ab : ℤ × ℤ => (-(p:ℤ) * ab.1, -(p:ℤ) * ab.2))
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    rw [mem_cS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert3_split h3 hp2 k h
    dsimp only at hn ⊢
    rw [Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0]
    push_cast
    exact ⟨by linear_combination h', (n3_neg_mul hP3 hP2).mp hn⟩
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    rw [mem_cS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h ⊢
    dsimp only at hn ⊢
    refine ⟨by linear_combination (p:ℤ) ^ 2 * h, ?_⟩
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    rw [e1, e2, n3_neg_mul hP3 hP2, neg_neg, neg_neg]
    exact hn
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert3_split h3 hp2 k h
    simp only [Int.mul_ediv_cancel_left _ hp0, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b⟩ hab
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    simp only [e1, e2, Int.mul_ediv_cancel_left _ hp0, neg_neg]
  · rintro ⟨a, b⟩ hab
    rw [mem_cS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert3_split h3 hp2 k h
    simp only [Int.mul_ediv_cancel_left _ hp0]
    ring

/-! ℤ√-3 -/
abbrev ZE := ℤ√(-3)

instance : NoZeroDivisors ZE where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have h1 := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul] at h1
    have h0 : Zsqrtd.norm (0 : ZE) = 0 := by simp [Zsqrtd.norm_def]
    rw [h0] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).mp h2)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp h2)

instance : IsDomain ZE := NoZeroDivisors.to_isDomain _

def NE (z : ZE) : Prop := N3 z.re z.im

lemma normE (z : ZE) : Zsqrtd.norm z = z.re ^ 2 + 3 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem ne_mul {z w : ZE} (hz : NE z) (hw : NE w) : NE (z * w) := by
  unfold NE at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  exact n3_mul hz hw

theorem ne_div {z w : ZE} (hz : NE z) (hzw : NE (z * w)) : NE w := by
  unfold NE at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at hzw
  exact n3_div hz hzw

theorem ne_one : NE 1 := by unfold NE N3; decide

lemma ne_star {z : ZE} (hz : NE z) : NE (star z) := by
  unfold NE N3 at *
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  omega

def toE (ab : ℤ × ℤ) : ZE := ⟨ab.1, ab.2⟩

lemma toE_injective : Function.Injective toE := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toE, Zsqrtd.mk.injEq] at h
  rw [h.1, h.2]

def eS (n : ℕ) : Finset ZE := (cS n).image toE

theorem c36_eq_E (n : ℕ) : c36 n = (eS n).sum (fun z => z.re) := by
  rw [c36_defM, eS, Finset.sum_image (fun x _ y _ h => toE_injective h)]
  rfl

theorem eS_spec {n : ℕ} {z : ZE} (hz : z ∈ eS n) : Zsqrtd.norm z = n ∧ NE z := by
  rw [eS, Finset.mem_image] at hz
  obtain ⟨ab, hab, rfl⟩ := hz
  rw [mem_cS] at hab
  refine ⟨?_, hab.2⟩
  rw [normE]
  simp only [toE]
  linear_combination hab.1

lemma ne_unit_eq_one {u w : ZE} (hu : NE u) (huw : NE (u * w)) (hw : Zsqrtd.norm w = 1) : w = 1 := by
  obtain ⟨x, y⟩ := w
  obtain ⟨a, b⟩ := u
  rw [normE] at hw
  simp only at hw
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  unfold NE at hu huw
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at huw
  simp only at hu huw
  unfold N3 at hu huw
  interval_cases x <;> interval_cases y <;> first
    | rfl
    | (exfalso; omega)
    | (exfalso; norm_num at hw; done)
    | (exfalso; ring_nf at huw; omega)
    | (exfalso; simp only [mul_neg, mul_one, mul_zero, neg_mul, one_mul, zero_mul, add_zero, zero_add, sub_zero, neg_zero, neg_neg] at huw; omega)

theorem isCoprime_of_norm_coprimeE {u v : ZE}
    (h : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v)) : IsCoprime u v := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨(a : ZE) * star u, (b : ZE) * star v, ?_⟩
  have h1 := Zsqrtd.norm_eq_mul_conj u
  have h2 := Zsqrtd.norm_eq_mul_conj v
  have h3 : ((a * Zsqrtd.norm u + b * Zsqrtd.norm v : ℤ) : ZE) = 1 := by rw [hab]; simp
  push_cast at h3
  rw [h1, h2] at h3
  linear_combination h3

lemma ne_ne_zero {z : ZE} (hz : NE z) : z ≠ 0 := by
  rintro rfl
  unfold NE N3 at hz
  simp at hz

theorem mul_injective_ne {m n : ℕ} (hmn : Nat.Coprime m n) {u u' v v' : ZE}
    (hu : u ∈ eS m) (hu' : u' ∈ eS m) (hv : v ∈ eS n) (hv' : v' ∈ eS n)
    (h : u * v = u' * v') : u = u' ∧ v = v' := by
  obtain ⟨Nu, Du⟩ := eS_spec hu
  obtain ⟨Nu', Du'⟩ := eS_spec hu'
  obtain ⟨Nv', -⟩ := eS_spec hv'
  have hcop : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v') := by
    rw [Nu, Nv']; exact Nat.isCoprime_iff_coprime.mpr hmn
  obtain ⟨w, hw⟩ := (isCoprime_of_norm_coprimeE hcop).dvd_of_dvd_mul_right ⟨v, h.symm⟩
  have hu0 : u ≠ 0 := ne_ne_zero Du
  have hn0 : Zsqrtd.norm u ≠ 0 := by
    intro h0
    exact hu0 ((Zsqrtd.norm_eq_zero_iff (by norm_num) u).mp h0)
  have hnw : Zsqrtd.norm w = 1 := by
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul, Nu', ← Nu] at this
    apply mul_left_cancel₀ hn0
    rw [mul_one]; exact this.symm
  have hw1 : w = 1 := ne_unit_eq_one Du (hw ▸ Du') hnw
  rw [hw1, mul_one] at hw
  refine ⟨hw.symm, ?_⟩
  rw [hw] at h
  exact mul_left_cancel₀ hu0 h

lemma star_mem_eS {n : ℕ} {z : ZE} (hz : z ∈ eS n) : star z ∈ eS n := by
  rw [eS, Finset.mem_image] at hz ⊢
  obtain ⟨ab, hab, rfl⟩ := hz
  refine ⟨(ab.1, -ab.2), ?_, rfl⟩
  rw [mem_cS] at hab ⊢
  obtain ⟨h1, h2⟩ := hab
  refine ⟨by simpa using h1, ?_⟩
  unfold N3 at h2 ⊢
  simp only
  omega

lemma mem_eS_of {n : ℕ} {w : ZE} (hN : Zsqrtd.norm w = n) (hD : NE w) : w ∈ eS n := by
  have h : w.re ^ 2 + 3 * w.im ^ 2 = (n : ℤ) := by rw [← hN, normE]
  exact Finset.mem_image.mpr ⟨(w.re, w.im), (mem_cS n _).mpr ⟨h, hD⟩, rfl⟩

/-! a normalized element of prime norm is a PRIME of ℤ√-3 (kernel of ℤ√-3 → ZMod p) -/
theorem prime_of_eS {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) : Prime z := by
  haveI := Fact.mk hp
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  have hz0 : z ≠ 0 := ne_ne_zero Dz
  have hzz : z * star z = ((p : ℤ) : ZE) := by rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hN : z.re ^ 2 + 3 * z.im ^ 2 = p := by rw [← normE, Nz]
  have hb : (z.im : ZMod p) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    have ha : (p : ℤ) ∣ z.re := by
      have : (p : ℤ) ∣ z.re ^ 2 := ⟨1 - 3 * p * c ^ 2, by rw [hc] at hN; linear_combination hN⟩
      exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow this
    obtain ⟨e, he⟩ := ha
    rw [he, hc] at hN
    have h2 : (p : ℤ) * (p * (e ^ 2 + 3 * c ^ 2)) = p * 1 := by linear_combination hN
    have h1 := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) h2
    have hd : (p : ℤ) ∣ 1 := ⟨_, h1.symm⟩
    have := Int.le_of_dvd one_pos hd
    have := hp.two_le
    omega
  have hN' : (z.re : ZMod p) ^ 2 + 3 * (z.im : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hN
    push_cast at this
    rw [this]; exact ZMod.natCast_self p
  set r : ZMod p := -(z.re : ZMod p) / z.im with hr
  have hrb : r * z.im = -(z.re : ZMod p) := div_mul_cancel₀ _ hb
  have hrr : r * r = ((-3 : ℤ) : ZMod p) := by
    have h0 : (r * r + 3) * (z.im : ZMod p) ^ 2 = 0 := by
      have e : (r * r + 3) * (z.im : ZMod p) ^ 2 = (r * z.im) ^ 2 + 3 * (z.im : ZMod p) ^ 2 := by ring
      rw [e, hrb, neg_sq]; exact hN'
    rcases mul_eq_zero.mp h0 with h | h
    · push_cast; linear_combination h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hb
  let φ : ZE →+* ZMod p := Zsqrtd.lift ⟨r, hrr⟩
  have hφ : ∀ x : ZE, φ x = (x.re : ZMod p) + (x.im : ZMod p) * r := fun x => by
    simp [φ, Zsqrtd.lift_apply_apply]
  have hφz : φ z = 0 := by rw [hφ]; linear_combination hrb
  have hsz0 : star z ≠ 0 := by
    intro h; apply hz0; have := congrArg star h; simpa using this
  have key : ∀ x : ZE, φ x = 0 → z ∣ x := by
    intro x hx
    rw [hφ] at hx
    have hre0 : ((x * star z).re : ZMod p) = 0 := by
      rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
      push_cast
      have hT : ((x.re : ZMod p) * z.re + -3 * x.im * -(z.im : ZMod p)) * (z.im : ZMod p) = 0 := by
        linear_combination ((z.re : ZMod p) * z.im) * hx - ((z.re : ZMod p) * x.im) * hrb
          + (x.im : ZMod p) * hN'
      rcases mul_eq_zero.mp hT with h | h
      · exact h
      · exact absurd h hb
    have him0 : ((x * star z).im : ZMod p) = 0 := by
      rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]
      push_cast
      linear_combination (-(z.im : ZMod p)) * hx + (x.im : ZMod p) * hrb
    obtain ⟨c1, hc1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hre0
    obtain ⟨c2, hc2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp him0
    have hxt : x * star z = (z * ⟨c1, c2⟩) * star z := by
      rw [mul_comm z, mul_assoc, hzz]
      apply Zsqrtd.ext
      · rw [hc1]; simp [Zsqrtd.re_mul, mul_comm]
      · rw [hc2]; simp [Zsqrtd.im_mul, mul_comm]
    exact ⟨⟨c1, c2⟩, mul_right_cancel₀ hsz0 hxt⟩
  refine ⟨hz0, fun hu => ?_, fun a b hab => ?_⟩
  · have := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [Nz] at this
    have h1 : p = 1 := by simpa using this
    exact hp.one_lt.ne' h1
  · have h0 : φ (a * b) = 0 := by
      obtain ⟨c, hc⟩ := hab
      rw [hc, map_mul, hφz, zero_mul]
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (key a h)
    · exact Or.inr (key b h)

theorem eS_prime_unique {p : ℕ} (hp : p.Prime) {z z' : ZE}
    (hz : z ∈ eS p) (hz' : z' ∈ eS p) : z' = z ∨ z' = star z := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  obtain ⟨Nz', Dz'⟩ := eS_spec hz'
  have hpz : Prime z := prime_of_eS hp hz
  have hdiv : z ∣ z' * star z' := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz', ← Nz, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right z (star z)
  have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
  rcases hpz.dvd_or_dvd hdiv with ⟨w, hw⟩ | ⟨w, hw⟩
  · left
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := ne_unit_eq_one Dz (hw ▸ Dz') hnw
    rw [hw, this, mul_one]
  · right
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := ne_unit_eq_one Dz (hw ▸ ne_star Dz') hnw
    rw [this, mul_one] at hw
    rw [← hw, star_star]

lemma zE_ne_star {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) : z ≠ star z := by
  intro h
  have him : z.im = 0 := by
    have := congrArg Zsqrtd.im h
    rw [Zsqrtd.im_star] at this
    omega
  obtain ⟨Nz, -⟩ := eS_spec hz
  rw [Zsqrtd.norm_def, him] at Nz
  have hk : z.re.natAbs * z.re.natAbs = p := by
    have : z.re * z.re = (p : ℤ) := by linarith
    have h2 := congrArg Int.natAbs this
    rw [Int.natAbs_mul] at h2
    simpa using h2
  rw [← hk, Nat.prime_mul_iff] at hp
  rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)

theorem c36_prime_eq_two_re {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) :
    c36 p = 2 * z.re := by
  have hsub : eS p = {z, star z} := by
    ext w
    constructor
    · intro hw
      rcases eS_prime_unique hp hz hw with h | h <;> simp [h]
    · intro hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz
      · exact star_mem_eS hz
  rw [c36_eq_E, hsub, Finset.sum_pair (zE_ne_star hp hz), Zsqrtd.re_star]
  ring

theorem eS_ppow_form {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) :
    ∀ k : ℕ, ∀ w : ZE, w ∈ eS (p ^ k) → ∃ j m : ℕ, j + m = k ∧ w = z ^ j * star z ^ m := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  have hpz : Prime z := prime_of_eS hp hz
  have hzz : z * star z = ((p : ℤ) : ZE) := by rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro k
  induction k with
  | zero =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := eS_spec hw
    refine ⟨0, 0, rfl, ?_⟩
    have := ne_unit_eq_one ne_one (by simpa using Dw) (by simpa using Nw)
    simpa using this
  | succ k ih =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := eS_spec hw
    have hdiv : z ∣ w * star w := by
      rw [← Zsqrtd.norm_eq_mul_conj, Nw]
      push_cast
      rw [show (p : ZE) = ((p : ℤ) : ZE) from (Int.cast_natCast p).symm, ← hzz, mul_pow]
      exact Dvd.dvd.mul_right (dvd_pow_self z (Nat.succ_ne_zero k)) _
    have normcancel : ∀ v : ZE, Zsqrtd.norm (z * v) = ((p ^ (k + 1) : ℕ) : ℤ) →
        Zsqrtd.norm v = ((p ^ k : ℕ) : ℤ) := by
      intro v hv
      rw [Zsqrtd.norm_mul, Nz] at hv
      push_cast at hv ⊢
      apply mul_left_cancel₀ hp0
      rw [hv]; ring
    rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
    · have Dv : NE v := ne_div Dz (hv ▸ Dw)
      have Nv := normcancel v (hv ▸ Nw)
      obtain ⟨j, m, hjm, rfl⟩ := ih v (mem_eS_of Nv Dv)
      exact ⟨j + 1, m, by omega, by rw [hv]; ring⟩
    · have Dsw : NE (star w) := ne_star Dw
      have Dv : NE v := ne_div Dz (hv ▸ Dsw)
      have Nsw : Zsqrtd.norm (star w) = ((p ^ (k + 1) : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nw]
      have Nv := normcancel v (hv ▸ Nsw)
      have Nsv : Zsqrtd.norm (star v) = ((p ^ k : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nv]
      obtain ⟨j, m, hjm, hsv⟩ := ih (star v) (mem_eS_of Nsv (ne_star Dv))
      refine ⟨j, m + 1, by omega, ?_⟩
      have hw' : w = star z * star v := by
        have := congrArg star hv
        rw [star_star, star_mul'] at this
        rw [this]
      rw [hw', hsv]; ring

def powSumE (x y : ZE) (k : ℕ) : ZE :=
  ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)

lemma re_sumE (s : Finset ℕ) (f : ℕ → ZE) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

lemma ne_pow {z : ZE} (hz : NE z) (n : ℕ) : NE (z ^ n) := by
  induction n with
  | zero => simpa using ne_one
  | succ n ih => rw [pow_succ]; exact ne_mul ih hz

theorem towerE_inj {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    Set.InjOn (fun j => z ^ j * star z ^ (k - j)) (Finset.range (k + 1) : Set ℕ) := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  have hpz : Prime z := prime_of_eS hp hz
  have hz0 : z ≠ 0 := hpz.ne_zero
  have hsz0 : star z ≠ 0 := by
    intro h; apply hz0; have := congrArg star h; simpa using this
  have key : ∀ i j, i < j → j ≤ k → z ^ i * star z ^ (k - i) ≠ z ^ j * star z ^ (k - j) := by
    intro i j hij hjk heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have e1 : k - i = (k - (i + (d + 1))) + (d + 1) := by omega
    rw [e1, pow_add, pow_add] at heq
    have hc : z ^ i * star z ^ (k - (i + (d + 1))) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ hsz0)
    have heq2 : (z ^ i * star z ^ (k - (i + (d + 1)))) * star z ^ (d + 1)
        = (z ^ i * star z ^ (k - (i + (d + 1)))) * z ^ (d + 1) := by
      linear_combination heq
    have hpow := mul_left_cancel₀ hc heq2
    have hdvd : z ∣ star z := by
      apply hpz.dvd_of_dvd_pow (n := d + 1)
      rw [hpow]; exact dvd_pow_self z (Nat.succ_ne_zero d)
    obtain ⟨u, hu⟩ := hdvd
    have hnu : Zsqrtd.norm u = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul] at this
      have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have hu1 := ne_unit_eq_one Dz (hu ▸ ne_star Dz) hnu
    rw [hu1, mul_one] at hu
    exact zE_ne_star hp hz hu.symm
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j h (by omega))
  · exact h
  · exact absurd hij.symm (key j i h (by omega))

theorem eS_ppow_eq {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    eS (p ^ k) = (Finset.range (k + 1)).image (fun j => z ^ j * star z ^ (k - j)) := by
  obtain ⟨Nz, Dz⟩ := eS_spec hz
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨j, m, hjm, rfl⟩ := eS_ppow_form hp hz k w hw
    exact ⟨j, Finset.mem_range.mpr (by omega), by rw [show k - j = m by omega]⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    apply mem_eS_of
    · have hn : ∀ (x : ZE) (n : ℕ), Zsqrtd.norm (x ^ n) = (Zsqrtd.norm x) ^ n :=
        fun x n => map_pow Zsqrtd.normMonoidHom x n
      rw [Zsqrtd.norm_mul, hn, hn, Zsqrtd.norm_conj, Nz]
      push_cast
      rw [← pow_add, show j + (k - j) = k by omega]
    · exact ne_mul (ne_pow Dz j) (ne_pow (ne_star Dz) (k - j))

theorem c36_ppow_split {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    c36 (p ^ k) = (powSumE z (star z) k).re := by
  rw [c36_eq_E, eS_ppow_eq hp hz k, Finset.sum_image (towerE_inj hp hz k), powSumE, re_sumE]

lemma powSumE_succ (x y : ZE) (k : ℕ) :
    powSumE x y (k + 1) = x ^ (k + 1) + y * powSumE x y k := by
  unfold powSumE
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have : k + 1 - i = (k - i) + 1 := by omega
  rw [this, pow_succ]
  ring

lemma powSumE_rec (x y : ZE) (k : ℕ) :
    powSumE x y (k + 2) = (x + y) * powSumE x y (k + 1) - x * y * powSumE x y k := by
  rw [powSumE_succ x y (k + 1), powSumE_succ x y k]; ring

theorem c36_split_rec {p : ℕ} (hp : p.Prime) {z : ZE} (hz : z ∈ eS p) (k : ℕ) :
    c36 (p ^ (k + 2)) = c36 p * c36 (p ^ (k + 1)) - (p : ℤ) * c36 (p ^ k) := by
  obtain ⟨Nz, -⟩ := eS_spec hz
  have hsum : z + star z = ((2 * z.re : ℤ) : ZE) := by
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star] <;> ring
  have hprod : z * star z = ((p : ℤ) : ZE) := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hre : ∀ (c : ℤ) (X : ZE), ((c : ZE) * X).re = c * X.re := by
    intro c X; simp [Zsqrtd.re_mul]
  rw [c36_ppow_split hp hz, c36_ppow_split hp hz, c36_ppow_split hp hz, c36_prime_eq_two_re hp hz,
    powSumE_rec, hsum, hprod, Zsqrtd.re_sub, hre, hre]

theorem c36_rep_exists (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (h3 : p % 3 = 1) :
    ∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = p ∧ a % 3 = 1 := by
  obtain ⟨γ, hγ1, hinj, hsum⟩ := c36_exists_gen p
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 3 with hmdef
  have hm : p - 1 = 3 * m := by omega
  have hm0 : 0 < m := by omega
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hγ1
    exact zero_ne_one hγ1
  have hω3 : (γ ^ m) ^ 3 = 1 := by rw [← pow_mul, mul_comm, ← hm, hγ1]
  have hω1 : γ ^ m ≠ 1 := by
    intro h
    have := hinj m 0 (by omega) (by omega) (by rw [pow_zero]; exact h)
    omega
  set U : ℕ → ℤ := fun k => T36 p ((γ ^ k) ^ 2) with hU
  have hper : ∀ k, U (k + 3) = U k := by
    intro k
    simp only [hU]
    rw [show (γ ^ (k + 3)) ^ 2 = γ ^ 6 * (γ ^ k) ^ 2 by ring, T36_twist6 p _ γ hγ0]
  have hper2 : ∀ k, U (k + 3) ^ 2 = U k ^ 2 := fun k => by rw [hper]
  have e1 := hsum (fun s => T36 p (s ^ 2))
  rw [U36_sum p hp2, hm] at e1
  have e1' := c36_sum_period3 U hper m
  simp only [hU] at e1'
  rw [e1'] at e1
  have e2 := hsum (fun s => T36 p (s ^ 2) ^ 2)
  rw [U36_sq_sum p hp2 hω3 hω1, hm] at e2
  have e2' := c36_sum_period3 (fun k => U k ^ 2) hper2 m
  simp only [hU] at e2'
  rw [e2'] at e2
  have h00 : T36 p ((0 : ZMod p) ^ 2) = 0 := by
    rw [show (0 : ZMod p) ^ 2 = 0 by ring]; exact T36_zero p hp2
  simp only [h00, zero_add, pow_zero, one_pow, pow_one] at e1 e2
  set A := T36 p 1
  set B := T36 p (γ ^ 2)
  set C := T36 p ((γ ^ 2) ^ 2)
  have hpm : (p : ℤ) - 1 = 3 * m := by
    have : ((p - 1 : ℕ) : ℤ) = ((3 * m : ℕ) : ℤ) := by rw [hm]
    push_cast [Nat.cast_sub hp.out.one_le] at this; linarith
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  have s1 : A + B + C = 0 := by
    have : (m : ℤ) * (A + B + C) = m * 0 := by linarith
    exact mul_left_cancel₀ hmz this
  have s2 : A ^ 2 + B ^ 2 + C ^ 2 = 6 * p := by
    have : (m : ℤ) * (A ^ 2 + B ^ 2 + C ^ 2) = m * (6 * p) := by rw [hpm] at e2; linarith
    exact mul_left_cancel₀ hmz this
  have hC : C = -A - B := by linarith
  rw [hC] at s2
  have hq : A ^ 2 + A * B + B ^ 2 = 3 * p := by nlinarith
  have hA2 : A % 2 = 0 := T36_one_even p hp2 hω3 hω1
  obtain ⟨X, hX⟩ := T36_one_mod3 p γ hγ1 hsum m hm
  set a := -(A / 2) with ha
  have hAa : A = -2 * a := by omega
  have hkey : (B - a) ^ 2 + 3 * a ^ 2 = 3 * p := by rw [hAa] at hq; linear_combination hq
  have h3d : (3 : ℤ) ∣ (B - a) := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨(p : ℤ) - a ^ 2, by linear_combination hkey⟩
  obtain ⟨b, hb⟩ := h3d
  have hab : a ^ 2 + 3 * b ^ 2 = p := by
    rw [hb] at hkey
    have : (3 : ℤ) * (a ^ 2 + 3 * b ^ 2) = 3 * p := by linear_combination hkey
    exact mul_left_cancel₀ (by norm_num) this
  have ha3 : a % 3 = 1 := by omega
  exact ⟨a, b, hab, ha3⟩

theorem exists_eS_split {p : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) : ∃ z, z ∈ eS p := by
  haveI := Fact.mk hp
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  obtain ⟨a, b, hab, ha⟩ := c36_rep_exists p hp5 h1
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpar : (a + b) % 2 = 1 := by
    obtain ⟨k1, e1⟩ := Int.even_mul_pred_self a
    obtain ⟨k2, e2⟩ := Int.even_mul_pred_self b
    have : a + b = (p : ℤ) - 2 * b - 2 * k1 - 6 * k2 := by linear_combination hab - e1 - 3 * e2
    omega
  exact ⟨_, Finset.mem_image_of_mem toE ((mem_cS p (a, b)).mpr ⟨hab, ha, hpar⟩)⟩

theorem sum_im_eS (n : ℕ) : ∑ w ∈ eS n, w.im = 0 := by
  have h : ∑ w ∈ eS n, w.im = ∑ w ∈ eS n, (star w).im := by
    apply Finset.sum_nbij' star star
    · intro w hw; exact star_mem_eS hw
    · intro w hw; exact star_mem_eS hw
    · intro w _; simp
    · intro w _; simp
    · intro w _; simp
  simp only [Zsqrtd.im_star, Finset.sum_neg_distrib] at h
  linarith

theorem c36_mul_of_split {m n : ℕ} (hmn : Nat.Coprime m n)
    (hsurj : ∀ w ∈ eS (m * n), ∃ u ∈ eS m, ∃ v ∈ eS n, w = u * v) :
    c36 (m * n) = c36 m * c36 n := by
  have hset : eS (m * n) = (eS m ×ˢ eS n).image (fun uv => uv.1 * uv.2) := by
    ext w
    rw [Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hsurj w hw
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_product] at huv
      obtain ⟨Nu, Du⟩ := eS_spec huv.1
      obtain ⟨Nv, Dv⟩ := eS_spec huv.2
      apply mem_eS_of _ (ne_mul Du Dv)
      rw [Zsqrtd.norm_mul, Nu, Nv]; push_cast; ring
  have hinj : Set.InjOn (fun uv : ZE × ZE => uv.1 * uv.2) (eS m ×ˢ eS n : Finset _) := by
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at huv huv'
    obtain ⟨e1, e2⟩ := mul_injective_ne hmn huv.1 huv'.1 huv.2 huv'.2 h
    rw [e1, e2]
  rw [c36_eq_E, hset, Finset.sum_image hinj, Finset.sum_product, c36_eq_E, c36_eq_E,
    Finset.sum_mul_sum]
  have him := sum_im_eS n
  have hterm : ∀ u v : ZE, (u * v).re = u.re * v.re - 3 * (u.im * v.im) := by
    intro u v; rw [Zsqrtd.re_mul]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, him, mul_zero, Finset.sum_const_zero,
    sub_zero]

lemma ne_norm {w : ZE} (hD : NE w) : Zsqrtd.norm w % 2 = 1 ∧ Zsqrtd.norm w % 3 = 1 := by
  unfold NE N3 at hD
  obtain ⟨h3, h2⟩ := hD
  rw [normE]
  obtain ⟨s, hs⟩ : ∃ s, w.re = 3 * s + 1 := ⟨w.re / 3, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, w.re + w.im = 2 * u + 1 := ⟨(w.re + w.im) / 2, by omega⟩
  have e1 : w.re ^ 2 + 3 * w.im ^ 2 = 3 * (3 * s ^ 2 + 2 * s + w.im ^ 2) + 1 := by rw [hs]; ring
  have hre : w.re = 2 * u + 1 - w.im := by linarith
  have e2 : w.re ^ 2 + 3 * w.im ^ 2 = 2 * (2 * u ^ 2 + 2 * u - 2 * u * w.im - w.im + 2 * w.im ^ 2) + 1 := by
    rw [hre]; ring
  constructor
  · rw [e2]; omega
  · rw [e1]; omega

theorem eS_split : ∀ m n : ℕ, Nat.Coprime m n → ∀ w ∈ eS (m * n),
    ∃ u ∈ eS m, ∃ v ∈ eS n, w = u * v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n hmn w hw
  obtain ⟨Nw, Dw⟩ := eS_spec hw
  have hodd := (ne_norm Dw).1
  have hodd3 := (ne_norm Dw).2
  rw [Nw] at hodd hodd3
  have peel : ∀ (q : ℕ) (π w' : ZE), π ∈ eS q → q ∣ m → 1 < q → w = π * w' → NE w' →
      ∃ u ∈ eS m, ∃ v ∈ eS n, w = u * v := by
    intro q π w' hπ hqm hq1 hwe Dw'
    obtain ⟨Nπ, Dπ⟩ := eS_spec hπ
    obtain ⟨m', rfl⟩ := hqm
    have hm'0 : m' ≠ 0 := by rintro rfl; simp at hodd
    have hm'lt : m' < q * m' := by
      have : 0 < m' := Nat.pos_of_ne_zero hm'0
      nlinarith
    have Nw' : Zsqrtd.norm w' = ((m' * n : ℕ) : ℤ) := by
      have h := congrArg Zsqrtd.norm hwe
      rw [Zsqrtd.norm_mul, Nπ, Nw] at h
      push_cast at h ⊢
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      apply mul_left_cancel₀ hq0
      linear_combination -h
    obtain ⟨u', hu', v, hv, rfl⟩ :=
      ih m' hm'lt n (Nat.Coprime.coprime_mul_left hmn) w' (mem_eS_of Nw' Dw')
    obtain ⟨Nu', Du'⟩ := eS_spec hu'
    refine ⟨π * u', mem_eS_of ?_ (ne_mul Dπ Du'), v, hv, by rw [hwe]; ring⟩
    rw [Zsqrtd.norm_mul, Nπ, Nu']; push_cast; ring
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp at hodd
    · exact ⟨1, mem_eS_of (by simp) ne_one, w, by simpa using hw, by ring⟩
  · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    set p := m.minFac with hpdef
    have hmn2 : (m * n) % 2 = 1 := by omega
    have hmn3 : (m * n) % 3 = 1 := by omega
    have hp2 : p ≠ 2 := by
      intro h2
      have h2m : 2 ∣ m * n := Dvd.dvd.mul_right (h2 ▸ hpm) n
      omega
    have hp3 : p ≠ 3 := by
      intro h3
      have h3m : 3 ∣ m * n := Dvd.dvd.mul_right (h3 ▸ hpm) n
      omega
    have h13 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 this with h | h <;> omega
      omega
    rcases h13 with h1 | h3
    · obtain ⟨z, hz⟩ := exists_eS_split hp h1
      obtain ⟨Nz, Dz⟩ := eS_spec hz
      have hpz : Prime z := prime_of_eS hp hz
      have hzp : z ∣ ((p : ℤ) : ZE) :=
        ⟨star z, by rw [← Zsqrtd.norm_eq_mul_conj, Nz]⟩
      have hdiv : z ∣ w * star w := by
        rw [← Zsqrtd.norm_eq_mul_conj, Nw]
        obtain ⟨k, hk⟩ := hpm
        rw [hk]
        have : (((p * k * n : ℕ) : ℤ) : ZE) = ((p : ℤ) : ZE) * (((k * n : ℕ) : ℤ) : ZE) := by
          push_cast; ring
        rw [this]
        exact Dvd.dvd.mul_right hzp _
      rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact peel p z v hz hpm hp.one_lt hv (ne_div Dz (hv ▸ Dw))
      · have Dv : NE v := ne_div Dz (hv ▸ ne_star Dw)
        have hw' : w = star z * star v := by
          have := congrArg star hv
          rw [star_star, star_mul'] at this
          exact this
        exact peel p (star z) (star v) (star_mem_eS hz) hpm hp.one_lt hw' (ne_star Dv)
    · haveI := Fact.mk hp
      have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      have hsq : w.re ^ 2 + 3 * w.im ^ 2 = ((m * n : ℕ) : ℤ) := by rw [← Nw, normE]
      have hdvd : (p : ℤ) ∣ w.re ^ 2 + 3 * w.im ^ 2 := by
        rw [hsq]; obtain ⟨k, hk⟩ := hpm; rw [hk]; push_cast; exact ⟨k * n, by ring⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert3_dvd h3 hp2 hdvd
      set w0 : ZE := ⟨-a, -b⟩ with hw0
      set π : ZE := ⟨-(p : ℤ), 0⟩ with hπdef
      have hwe : w = π * w0 := by
        apply Zsqrtd.ext <;> simp [hπdef, hw0, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hb]
      have Dπ : NE π := by
        unfold NE N3; simp only [hπdef]; omega
      have Nπ : Zsqrtd.norm π = ((p ^ 2 : ℕ) : ℤ) := by
        rw [Zsqrtd.norm_def]; simp only [hπdef]; push_cast; ring
      have hp2m : p ^ 2 ∣ m := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) := by
          rw [← Nw, hwe, Zsqrtd.norm_mul, Nπ]; exact dvd_mul_right _ _
        have h2 : p ^ 2 ∣ m * n := Int.natCast_dvd_natCast.mp h1
        exact (Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpm hmn)).dvd_of_dvd_mul_right h2
      exact peel (p ^ 2) π w0 (mem_eS_of Nπ Dπ) hp2m (by nlinarith [hp.two_le]) hwe
        (ne_div Dπ (hwe ▸ Dw))

theorem c36_mul {m n : ℕ} (hmn : Nat.Coprime m n) : c36 (m * n) = c36 m * c36 n :=
  c36_mul_of_split hmn (eS_split m n hmn)

/-! TARGET 1 -/
def c36A : ArithmeticFunction ℤ := ⟨fun n => c36 n, c36_two_dvd (dvd_zero 2)⟩

theorem c36A_isMultiplicative : c36A.IsMultiplicative := by
  refine ⟨by show c36 1 = 1; exact c36_one, fun {m n} hmn => ?_⟩
  show c36 (m * n) = c36 m * c36 n
  exact c36_mul hmn

/-! TARGET 2 -/
theorem c36_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    c36A (p ^ (k + 2)) = c36A p * c36A (p ^ (k + 1)) -
      (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c36A (p ^ k) := by
  show c36 (p ^ (k + 2)) = c36 p * c36 (p ^ (k + 1)) -
      (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c36 (p ^ k)
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb]
    rcases hb with rfl | rfl
    · rw [c36_two_dvd (dvd_pow_self 2 (by omega)), c36_two_dvd (dvd_refl 2)]; ring
    · rw [c36_three_dvd (dvd_pow_self 3 (by omega)), c36_three_dvd (dvd_refl 3)]; ring
  · rw [if_neg hb]
    push_neg at hb
    have h13 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 this with h | h
        · omega
        · exact hb.2 h.symm
      omega
    rcases h13 with h1 | h3
    · obtain ⟨z, hz⟩ := exists_eS_split hp h1
      exact c36_split_rec hp hz k
    · haveI := Fact.mk hp
      rw [c36_inert_step h3 hb.1, c36_inert p h3]
      ring


/-- WEAK BSD FOR y^2 = x^3 + 1 (Cremona 36a1), NO HYPOTHESES. -/
theorem C36_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E :=
  C36_weakBSD_of_mult_rec c36A (fun n => rfl) c36A_isMultiplicative c36_rec

#print axioms C36_weakBSD
