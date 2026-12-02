import FormalConjectures.Millennium.BSD

/-! /solve run 2 step 2 (/thinkbigger) shot: the counting bridge. On an elliptic curve over a finite
field, #Point = #(affine solutions of the equation) + 1 - so `decide` point counts (jspace5) are
exactly the `Nat.card ... Point` that the a_p bridge speaks about. -/

open WeierstrassCurve.Affine

theorem WeierstrassCurve.Affine.card_point_eq_card_equation_add_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  rw [Nat.card_congr W.nonsingularPointEquiv]
  have : {xy : F × F // W.Nonsingular xy.1 xy.2} ≃ {xy : F × F // W.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => (W.equation_iff_nonsingular).symm)
  change Nat.card (Option {xy : F × F // W.Nonsingular xy.1 xy.2}) = _
  classical
  rw [Nat.card_congr this.optionCongr, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

-- ===== copied from race lane s19.lean (race session f6e739f4, offered to import or copy) =====
/-! /solve step 13 (/kbk rapid r1): #{(x,y) ∈ F_p² : y² = x³ - x} = p for every prime p ≡ 3 mod 4
(so #E32(F_p) = p + 1 and a_p = 0, matching heckeCoeff_eq_zero_of_mod_four). -/
open Finset

#check @quadraticChar_card_sqrts
#check @quadraticChar_neg_one
#check @ZMod.χ₄_nat_three_mod_four

theorem charSum_E32_eq_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hch, ZMod.card p]
    exact ZMod.χ₄_nat_three_mod_four hp
  have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
      = ∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 - (-x)) :=
    (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun x => rfl)).symm
  have hT : ∀ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 - (-x))
      = - quadraticChar (ZMod p) (x ^ 3 - x) := by
    intro x
    have : (-x) ^ 3 - (-x) = (-1) * (x ^ 3 - x) := by ring
    rw [this, map_mul, hneg, neg_one_mul]
  rw [Finset.sum_congr rfl (fun x _ => hT x), Finset.sum_neg_distrib] at hS
  linarith

theorem card_affine_E32 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) = p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 - x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 - x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib,
    charSum_E32_eq_zero p hp]
  simp [ZMod.card]

/-! /solve run 2 step 16 (/thinkbigger): the curve-level point count for INFINITELY many primes.
For every prime p ≡ 3 mod 4, y² = x³ - x over F_p is elliptic and its Point type has exactly p + 1
elements - the quantity the a_p bridge reads - so a_p = 0 at all of them. -/

def E32p (p : ℕ) [Fact p.Prime] : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩

theorem E32p_isElliptic (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : (E32p p).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : (E32p p).Δ = 64 := by
    simp [E32p, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]; norm_num
  rw [hΔ, isUnit_iff_ne_zero]
  have h64 : ((64 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have h2 : p ∣ 2 ^ 6 := by simpa using hd
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 ((Fact.out : p.Prime).dvd_of_dvd_pow h2)
    omega
  simpa using h64

theorem E32p_card_point (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    haveI := E32p_isElliptic p hp
    Nat.card (E32p p).toAffine.Point = p + 1 := by
  haveI := E32p_isElliptic p hp
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one (W := (E32p p).toAffine)]
  have e : {xy : ZMod p × ZMod p // (E32p p).toAffine.Equation xy.1 xy.2} ≃
      {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} :=
    Equiv.subtypeEquivRight (fun xy => by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [E32p]
      constructor <;> intro h <;> linear_combination h)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := card_affine_E32 p hp
  omega
