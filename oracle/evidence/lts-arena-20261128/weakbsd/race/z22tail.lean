
/- /solve#4 step 4 (/thinkbigger): THE SPLIT-PRIME COEFFICIENT, unconditional. For every prime p ≡ 1 mod 4:
   hc p = p - #{(x,y) ∈ F_p² : y² = x³ - x}  (= the official a_p). -/
theorem card_point_eq_card_equation_add_one' {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  rw [Nat.card_congr W.nonsingularPointEquiv]
  have : {xy : F × F // W.Nonsingular xy.1 xy.2} ≃ {xy : F × F // W.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => (W.equation_iff_nonsingular).symm)
  change Nat.card (Option {xy : F × F // W.Nonsingular xy.1 xy.2}) = _
  classical
  rw [Nat.card_congr this.optionCongr, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

theorem hc_split_prime (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    hc p = (p : ℤ) - ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set S1 : ℤ := ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) with hS1
  have haff := card_affine_E32_jacobsthal p hp2
  rw [← hS1] at haff
  -- (1) two squares
  have hm1 : quadraticChar (ZMod p) (-1) = 1 := by
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
  obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one hch
  have h4 := jacobsthal_two_squares p hp2 hm1 hr
  have hS1eq : S p 1 = S1 := by simp [S, hS1]
  rw [hS1eq] at h4
  -- (2) even
  have he : Even S1 := jacobsthal_even p hp2
  -- (3) 8 | p + 1 + S1 via the point count
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hch
  haveI : (E32 (ZMod p)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : (E32 (ZMod p)).Δ = 64 := by
      simp [E32, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]; ring
    rw [hΔ, isUnit_iff_ne_zero, show (64 : ZMod p) = 2 ^ 6 by norm_num]
    exact pow_ne_zero _ h2
  have h8n := eight_dvd_card_points_zmod p hp4
  rw [card_point_eq_card_equation_add_one'] at h8n
  have hcount : Nat.card {xy : ZMod p × ZMod p // (E32 (ZMod p)).Equation xy.1 xy.2}
      = (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card := by
    have hiff : ∀ xy : ZMod p × ZMod p, (E32 (ZMod p)).Equation xy.1 xy.2 ↔ xy.2 ^ 2 = xy.1 ^ 3 - xy.1 := by
      intro xy
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [E32]; constructor <;> intro h <;> linear_combination h
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcount] at h8n
  have h8 : (8 : ℤ) ∣ (p : ℤ) + 1 + S1 := by
    have := Int.natCast_dvd_natCast.mpr h8n
    push_cast at this
    rw [haff] at this
    convert this using 1; ring
  rw [hc_split_from_jacobsthal hp.out h4 he h8, haff]
  ring

#print axioms hc_split_prime
