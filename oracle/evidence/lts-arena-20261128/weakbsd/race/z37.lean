import FormalConjectures.Millennium.BSD
/-! /solve#4 step 15 (/jspace): the point count is invariant under a field isomorphism - transports
#Point(reduction over the residue field) to the count over ZMod p. -/
open WeierstrassCurve

theorem card_equation_map_ringEquiv {F G : Type*} [Field F] [Field G] (e : F ≃+* G)
    (W : WeierstrassCurve F) :
    Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : G × G // (W.map (e : F →+* G)).toAffine.Equation xy.1 xy.2} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) (fun xy => ?_)
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  exact (Affine.map_equation (W := W.toAffine) (f := (e : F →+* G)) e.injective xy.1 xy.2).symm

theorem card_point_eq_equation_succ {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (V : WeierstrassCurve K) [V.IsElliptic] :
    Nat.card V.toAffine.Point = Nat.card {xy : K × K // V.toAffine.Equation xy.1 xy.2} + 1 := by
  rw [Nat.card_congr V.toAffine.nonsingularPointEquiv]
  have : {xy : K × K // V.toAffine.Nonsingular xy.1 xy.2} ≃ {xy : K × K // V.toAffine.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => (V.toAffine.equation_iff_nonsingular).symm)
  change Nat.card (Option {xy : K × K // V.toAffine.Nonsingular xy.1 xy.2}) = _
  classical
  rw [Nat.card_congr this.optionCongr, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

theorem card_point_map_ringEquiv {F G : Type*} [Field F] [Field G] [Fintype F] [Fintype G]
    [DecidableEq F] [DecidableEq G] (e : F ≃+* G) (W : WeierstrassCurve F) [W.IsElliptic]
    [(W.map (e : F →+* G)).IsElliptic] :
    Nat.card W.toAffine.Point = Nat.card (W.map (e : F →+* G)).toAffine.Point := by
  rw [card_point_eq_equation_succ W, card_point_eq_equation_succ (W.map (e : F →+* G)),
    card_equation_map_ringEquiv e W]

#print axioms card_point_map_ringEquiv

/- /solve#4 step 16 (/thinkbigger): a finite field of prime cardinality p IS ZMod p (ring iso), so point counts
   over the residue field transport to ZMod p (with card_point_map_ringEquiv). -/
noncomputable def ringEquivZModOfCard {K : Type*} [Field K] [Fintype K] {p : ℕ} [hp : Fact p.Prime]
    (hK : Fintype.card K = p) : K ≃+* ZMod p :=
  haveI : CharP K p := charP_of_card_eq_prime hK
  (ZMod.ringEquiv K hK).symm

theorem card_point_eq_zmod {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [Fact p.Prime]
    (hK : Fintype.card K = p) (W : WeierstrassCurve K) [W.IsElliptic]
    [(W.map (ringEquivZModOfCard hK : K →+* ZMod p)).IsElliptic] :
    Nat.card W.toAffine.Point = Nat.card (W.map (ringEquivZModOfCard hK : K →+* ZMod p)).toAffine.Point :=
  card_point_map_ringEquiv (ringEquivZModOfCard hK) W

#print axioms card_point_eq_zmod
