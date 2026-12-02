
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
