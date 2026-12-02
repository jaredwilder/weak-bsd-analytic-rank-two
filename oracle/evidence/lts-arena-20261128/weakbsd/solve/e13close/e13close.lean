import FormalConjectures.Millennium.BSD

section FinBase

/-
Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H1: Mordell-Weil theorem over Q.
Credit: @nijv
Shorter version (2026-11-30, @palvimaki, agent claude-code, model glm-5.4): same theorem statement, same proof term.
This version removes 159 declarations that the final theorem does not use. The text of the kept lines is not changed.

Adapted from github.com/MichaelStollBayreuth/EllipticCurves (commit 2164fb57f067b75cd515029cddb2be50fd059983),
(c) 2026 Michael Stoll, Apache-2.0 (Mordell-Weil theorem, weak Mordell-Weil, Selmer groups);
plus the naive height and approximate parallelogram law for elliptic curves from Mathlib
(v4.36.0, (c) Michael Stoll and Mathlib contributors, Apache-2.0), backported to the Mathlib pin
as in proofs/EllipticCurveRank.WeierstrassCurve.thirtyone_le_rank_claudeAlpogeHowell31.lean.
-/

abbrev IsMulFG (M : Type*) [Group M] : Prop := Group.FG M
abbrev IsAddFG (M : Type*) [AddGroup M] : Prop := AddGroup.FG M

noncomputable def Ideal.ramIdxU {S : Type*} [CommRing S] (P : Ideal S) (R : Type*) [CommRing R]
    [Algebra R S] : ℕ := Ideal.ramificationIdx' (P.under R) P

instance numberFieldUnitsGroupFG (K : Type*) [Field K] [NumberField K] :
    Group.FG (NumberField.RingOfIntegers K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance

namespace WeierstrassCurve.Affine

section MLFormula
variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]


lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]


lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq


lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only


lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner


lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h


end MLFormula

namespace Point
section MLPoint
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]


lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]


lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]


lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]


end MLPoint
end Point

section MLQ
variable {F : Type*} [Field F] {W : Affine F}
lemma finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_setOf_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp

lemma finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_preimage_xRep x).union (Set.finite_singleton 0) |>.subset this


end MLQ
end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)


open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}


lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring


lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]


private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩


lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right, sym2x_neg_left] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field


end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Affine

open Height

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

section NaiveHeight


noncomputable def Point.mwHeight (P : W.Point) : ℝ :=
  logHeight P.xRep

lemma Point.mwHeight_eq_logHeight (P : W.Point) : P.mwHeight = logHeight P.xRep :=
  (rfl)

lemma Point.mwHeight_eq_logHeight₁ {P : W.Point} :
    P.mwHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [mwHeight, xRep]
  | some .. => simpa [mwHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.mwHeight_eq_logHeight, Q.mwHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.IsElliptic]


theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).mwHeight + (P - Q).mwHeight - 2 * (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]

end NaiveHeight

section Northcott

instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.mwHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.mwHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_preimage_xRep0
  exact Northcott.comp_of_finite_fibers ..

variable [Northcott (logHeight₁ (K := F))]


end Northcott

end WeierstrassCurve.Affine


section M0


section


section Group

variable {G H : Type*} [Group G] [Group H]


def MonoidHom.ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    G →* H :=
  .ofMapMulInv f fun x y ↦ by
    have (x : G) : f x⁻¹ = (f x)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv', ← mul_one (_ * _)]
      nth_rewrite 1 [← hf₁]
      exact hf _ _ _ <| by group
    rw [eq_mul_inv_iff_mul_eq, eq_comm, ← inv_mul_eq_one, ← mul_assoc, ← this]
    exact hf _ _ _ <| by group


lemma Subgroup.finite_comap_of_injective {f : G →* H} (hf : Function.Injective f)
    (S : Subgroup H) [Finite S] : Finite (S.comap f) :=
  .of_injective (fun x ↦ (⟨f x, x.2⟩ : S)) fun _ _ h ↦
    Subtype.ext <| hf <| congrArg Subtype.val h


instance Subgroup.instFinitePi {ι : Type*} [Finite ι] {G : ι → Type*} [(i : ι) → Group (G i)]
    {S : (i : ι) → Subgroup (G i)} [(i : ι) → Finite (S i)] :
    Finite (Subgroup.pi Set.univ S) :=
  .of_injective (fun x i ↦ (⟨x.1 i, x.2 i (Set.mem_univ i)⟩ : S i)) fun _ _ h ↦
    Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)

end Group

section Units

variable {α : Type*} [Monoid α]

lemma IsUnit.exists_pow_eq_unit_iff {a : α} (h : IsUnit a) (n : ℕ) :
    (∃ x, x ^ n = h.unit) ↔ ∃ x, x ^ n = a := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · simpa using congrArg Units.val hx
  · cases n with
    | zero => exact ⟨1, Units.ext (by simpa using hx)⟩
    | succ _ => exact ⟨(isUnit_pow_succ_iff.mp (hx ▸ h)).unit, Units.ext hx⟩


end Units

section modPow


abbrev Units.modPow (α : Type*) [CommMonoid α] (n : ℕ) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range


def QuotientGroup.congrRangePowMonoidHom {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e <| by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨e u, by simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e.symm u ^ n, ⟨_, rfl⟩, by simp⟩

namespace Units.modPow

variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}

open QuotientGroup

lemma unit_eq_one_iff (ha : IsUnit a) (n : ℕ) :
    (ha.unit : Units.modPow α n) = 1 ↔ ∃ z, z ^ n = a := by
  simp [IsUnit.exists_pow_eq_unit_iff]

lemma unit_mul_unit_mul_unit_eq_one_iff (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (n : ℕ) :
    (ha.unit : Units.modPow α n) * hb.unit * hc.unit = 1 ↔ ∃ z, z ^ n = a * b * c := by
  simp only [← mk_mul, ← IsUnit.unit_mul]
  exact unit_eq_one_iff ((ha.mul hb).mul hc) n

lemma mk_eq_one_iff {u : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = 1 ↔ ∃ w : αˣ, w ^ n = u := by
  simp

lemma mk_eq_mk_iff {u v : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = QuotientGroup.mk v ↔ ∃ w : αˣ, v = u * w ^ n := by
  simp only [QuotientGroup.eq, MonoidHom.mem_range, powMonoidHom_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩, fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩⟩


@[simp]
lemma pow_eq_one {n : ℕ} (m : Units.modPow α n) : m ^ n = 1 := by
  obtain ⟨u, rfl⟩ := mk'_surjective _ m
  rw [mk'_apply, ← mk_pow]
  exact (mk_eq_one_iff n).mpr ⟨u, rfl⟩


def congr (e : α ≃* β) (n : ℕ) : Units.modPow α n ≃* Units.modPow β n :=
  congrRangePowMonoidHom (Units.mapEquiv e) n


noncomputable def piEquiv {ι : Type*} (α : ι → Type*) [(i : ι) → CommMonoid (α i)] (n : ℕ) :
    Units.modPow ((i : ι) → α i) n ≃* ((i : ι) → Units.modPow (α i) n) :=
  (congrRangePowMonoidHom MulEquiv.piUnits n).trans <|
    mulEquivPiModRangePowMonoidHom (fun i ↦ (α i)ˣ) n


end Units.modPow

end modPow

section Ideal


end Ideal

section LinearAlgebra


end LinearAlgebra

section Valuation

open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b : L}


lemma Valuation.eq_one_of_mul_eq_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a * b) = 1) :
    v a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : Γ) = v a * v b := by rw [← map_mul, hab]
    _ ≤ v a * 1 := by gcongr
    _ = v a := mul_one _


lemma Valuation.map_eval_eq_of_one_lt {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (ht : 1 < v t) :
    v (p.eval t) = v t ^ p.natDegree := by
  set n := p.natDegree with hn
  have h0 : v t ≠ 0 := (zero_lt_one.trans ht).ne'
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have hlt : v (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < v (t ^ n) := by
    rw [map_pow]
    refine v.map_sum_lt (pow_ne_zero n h0) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    calc v (p.coeff i * t ^ i) ≤ 1 * v t ^ i := by
          rw [map_mul, map_pow]; gcongr; exact hcoeff i hi
      _ = v t ^ i := one_mul _
      _ < v t ^ n := pow_lt_pow_right₀ ht hi
  rw [heval, v.map_add_eq_of_lt_right hlt, map_pow]


lemma Valuation.le_one_of_root_monic {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (hdeg : p.natDegree ≠ 0)
    (heq : p.eval t = 0) :
    v t ≤ 1 := by
  by_contra! hlt
  have h := v.map_eval_eq_of_one_lt hp hcoeff hlt
  rw [heq, map_zero] at h
  exact (zero_lt_one.trans hlt).ne' (pow_eq_zero_iff hdeg |>.mp h.symm)

end Valuation

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h


lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)


lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]


lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {x : A} (hx : x ≠ 0) (k : ℕ) :
    k ≤ Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {x})).factors ↔
      x ∈ v.asIdeal ^ k := by
  rw [v.le_count_iff_le (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)) k,
    Ideal.span_singleton_le_iff_mem]


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]


lemma IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero (v : HeightOneSpectrum R)
    {n : ℕ} {u z : Kˣ} (h : v.valuation K (u : K) = v.valuation K (z : K) ^ n) :
    (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  have hu : v.valuationOfNeZero u = v.valuationOfNeZero z ^ n := by
    rw [valuationOfNeZero_eq_iff]
    push_cast
    rw [valuationOfNeZero_eq, h]
  exact ⟨Multiplicative.toAdd (v.valuationOfNeZero z), by rw [hu]; simp [toAdd_pow]⟩


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]


variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]


def IsDedekindDomain.HeightOneSpectrum.primesAbove (S : Set (HeightOneSpectrum R)) :
    Set (HeightOneSpectrum B) :=
  {w | ∃ v ∈ S, v.asIdeal = w.asIdeal.under R}


instance IsDedekindDomain.HeightOneSpectrum.instLiesOverUnder [Algebra.IsIntegral R B]
    (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (w.under R).asIdeal :=
  Ideal.over_under ..

lemma IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_iff [Algebra.IsIntegral R B]
    (S : Set (HeightOneSpectrum R)) (w : HeightOneSpectrum B) :
    w ∈ primesAbove R B S ↔ w.under R ∈ S := by
  refine ⟨fun ⟨v, hv, hva⟩ ↦ ?_, fun hw ↦ ⟨w.under R, hw, rfl⟩⟩
  rwa [show w.under R = v from HeightOneSpectrum.ext hva.symm]


lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_finite [Algebra.IsIntegral R B]
    [Module.IsTorsionFree R B] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (primesAbove R B S).Finite := by
  have hsub : primesAbove R B S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum B | w.asIdeal ∈ v.asIdeal.primesOver B} :=
    fun w ⟨v, hv, hva⟩ ↦ Set.mem_biUnion hv ⟨w.isPrime, ⟨hva⟩⟩
  refine (hS.biUnion fun v _ ↦ ?_).subset hsub
  have := v.isMaximal
  exact (IsDedekindDomain.primesOver_finite v.asIdeal B).preimage
    (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)


def IsDedekindDomain.selmerGroupAbove (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    (S : Set (HeightOneSpectrum R)) (n : ℕ) : Subgroup (Units.modPow L n) :=
  selmerGroup (R := B) (K := L) (S := HeightOneSpectrum.primesAbove R B S) (n := n)


namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]


variable {A}


end IsDiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]


variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]


end IsDedekindDomain.HeightOneSpectrum

end DedekindDomain

namespace Polynomial

variable {R : Type*} [CommRing R] {g : R[X]}


lemma Monic.resultant_congr_right (hg : g.Monic) {p : R[X]} {n₁ n₂ : ℕ}
    (h₁ : p.natDegree ≤ n₁) (h₂ : n₁ ≤ n₂) :
    g.resultant p g.natDegree n₂ = g.resultant p g.natDegree n₁ := by
  rw [← Nat.add_sub_cancel' h₂, resultant_add_right_deg _ _ _ _ _ h₁, hg.coeff_natDegree,
    one_pow, one_mul]


lemma Monic.resultant_deriv {f : R[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rw [Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg), hf.leadingCoeff, mul_one]

private lemma resultant_X_sub_C_add_mul_derivative (hdeg : 0 < g.natDegree) (x : R) :
    (X - C x).resultant (g + (X - C x) * derivative g) 1 g.natDegree = g.eval x := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [resultant_add_mul_right _ _ _ _ _ hd' (natDegree_X_sub_C_le x),
    resultant_X_sub_C_left _ _ _ le_rfl]

private lemma resultant_add_mul_derivative [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    g.resultant (g + (X - C x) * derivative g) g.natDegree g.natDegree =
      (-1) ^ g.natDegree * g.eval x *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [show g + (X - C x) * derivative g = (X - C x) * derivative g + g * 1 by ring,
    resultant_add_mul_right _ _ _ _ _ (by simp) le_rfl,
    hg.resultant_congr_right natDegree_mul_le (by rw [natDegree_X_sub_C]; lia),
    resultant_mul_right g (X - C x) (derivative g) g.natDegree le_rfl, natDegree_X_sub_C,
    resultant_X_sub_C_right _ _ _ le_rfl,
    ← hg.resultant_congr_right (n₂ := g.natDegree - 1) le_rfl (natDegree_derivative_le g)]


private lemma resultant_derivative_X_sub_C_mul [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).resultant (derivative ((X - C x) * g)) (g.natDegree + 1) g.natDegree =
      (-1) ^ g.natDegree * g.eval x ^ 2 *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hder : derivative ((X - C x) * g) = g + (X - C x) * derivative g := by
    simp [derivative_mul]
  have hDle : (g + (X - C x) * derivative g).natDegree ≤ g.natDegree := by
    have h := natDegree_derivative_le ((X - C x) * g)
    rw [hder, (monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C] at h
    lia
  have h := resultant_mul_left (X - C x) g (g + (X - C x) * derivative g) g.natDegree hDle
  rw [natDegree_X_sub_C, add_comm 1 g.natDegree, resultant_X_sub_C_add_mul_derivative hdeg x,
    resultant_add_mul_derivative hg hdeg x] at h
  rw [hder, h]; ring


theorem discr_X_sub_C_mul (hg : g.Monic) (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).discr = g.discr * g.eval x ^ 2 := by
  nontriviality R
  have hN : ((X - C x) * g).natDegree = g.natDegree + 1 := by
    rw [(monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C, add_comm]
  have h := ((monic_X_sub_C x).mul hg).resultant_deriv (by rw [hN]; lia)
  rw [hN, Nat.triangle_succ, pow_add, Nat.add_sub_cancel,
    resultant_derivative_X_sub_C_mul hg hdeg x, hg.resultant_deriv hdeg] at h
  refine (isUnit_neg_one.pow (g.natDegree * (g.natDegree - 1) / 2 + g.natDegree)).mul_left_cancel ?_
  linear_combination -h


section

variable [Nontrivial R] {q : R[X]} {n : ℕ}

lemma exists_eq_C_mul_X_sub_C_of_natDegree_le_one {p : R[X]} (hdeg : p.natDegree ≤ 1)
    {x : R} (hx : p.IsRoot x) :
    ∃ γ, p = C γ * (X - C x) := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  have h1 : (X - C x).leadingCoeff * q.leadingCoeff ≠ 0 := by
    rwa [(monic_X_sub_C x).leadingCoeff, one_mul, leadingCoeff_ne_zero]
  rw [natDegree_mul' h1, natDegree_X_sub_C] at hdeg
  refine ⟨q.coeff 0, ?_⟩
  nth_rw 1 [eq_C_of_natDegree_eq_zero (by lia : q.natDegree = 0), mul_comm]


lemma eq_zero_of_monic_dvd_of_degree_lt (hg : g.Monic) (hdvd : g ∣ q)
    (hq : q.degree < g.degree) : q = 0 :=
  ((modByMonic_eq_self_iff hg).mpr hq).symm.trans <| (modByMonic_eq_zero_iff_dvd hg).mpr hdvd


end

section Sylvester

open Module LinearMap LinearEquiv

variable [Nontrivial R] {p : R[X]} {n : ℕ}


end Sylvester


end Polynomial

open Polynomial LinearMap LinearEquiv

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}

@[simp]
lemma mk_modByMonic (hg : g.Monic) (q : R[X]) : mk g (q %ₘ g) = mk g q := by
  simpa using mk_leftInverse hg (mk g q)

lemma exists_degree_lt_mk_eq [Nontrivial R] (hg : g.Monic) (a : AdjoinRoot g) :
    ∃ p, p.degree < g.degree ∧ a = mk g p := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  exact ⟨q %ₘ g, degree_modByMonic_lt q hg, (mk_modByMonic hg q).symm⟩

lemma mk_eq_mk_iff_of_degree_lt [Nontrivial R] (hg : g.Monic) {p q : R[X]}
    (hp : p.degree < g.degree) (hq : q.degree < g.degree) :
    mk g p = mk g q ↔ p = q :=
  ⟨fun h ↦ sub_eq_zero.mp <| eq_zero_of_monic_dvd_of_degree_lt hg (mk_eq_mk.mp h) <|
    (degree_sub_le p q).trans_lt (max_lt hp hq), fun h ↦ h ▸ rfl⟩


section Map

variable {S : Type*} [CommRing S] (σ : R →+* S)


end Map

end AdjoinRoot


section EtaleDecomposition


open Polynomial UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}


abbrev Factors (f : K[X]) : Type _ := {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ f}

namespace Factors

lemma monic (p : f.Factors) : (p : K[X]).Monic := p.2.1

lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.2.2.1

lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.2.2.2


lemma separable (hf : f.Separable) (p : f.Factors) : (p : K[X]).Separable :=
  hf.of_dvd p.dvd


lemma mem_normalizedFactors_iff [DecidableEq K] (hf : f ≠ 0) {p : K[X]} :
    p ∈ normalizedFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂ ▸ monic_normalize h₁.ne_zero, h₁, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁.normalize_eq_self, h₃⟩⟩

lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp ↦ (mem_normalizedFactors_iff hf).mpr hp).injective


lemma isCoprime {p q : f.Factors} (hne : p ≠ q) : IsCoprime (p : K[X]) (q : K[X]) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mp <| Ideal.isCoprime_iff_sup_eq.mpr <|
    Ideal.IsMaximal.coprime_of_ne
      (PrincipalIdealRing.isMaximal_of_irreducible p.irreducible)
      (PrincipalIdealRing.isMaximal_of_irreducible q.irreducible)
      fun h ↦ hne <| Subtype.ext <| eq_of_monic_of_associated p.monic q.monic <|
        Ideal.span_singleton_eq_span_singleton.mp h

lemma isCoprime_span {p q : f.Factors} (hne : p ≠ q) :
    IsCoprime (Ideal.span {(p : K[X])}) (Ideal.span {(q : K[X])}) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime hne)

lemma associated_prod [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f) :
    Associated (∏ p : f.Factors, (p : K[X])) f := by
  classical
  
  have hprod : ∏ p : f.Factors, (p : K[X]) =
      ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun p ↦ by
        rw [Multiset.mem_toFinset, mem_normalizedFactors_iff hf]) _ _
      fun x ↦ by rw [Equiv.subtypeEquivRight_apply]
  have hcoe : ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) =
      ∏ p ∈ (normalizedFactors f).toFinset, p :=
    Finset.prod_coe_sort _ fun x ↦ x
  rw [hprod, hcoe, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hf).mp hsq),
    Multiset.map_id']
  exact prod_normalizedFactors hf


lemma span_eq_iInf_span (hf : f ≠ 0) (hsq : Squarefree f) :
    Ideal.span {f} = ⨅ p : f.Factors, Ideal.span {(p : K[X])} := by
  have : Fintype f.Factors := @Fintype.ofFinite _ (finite hf)
  rw [Ideal.iInf_span_singleton fun _ _ hpq ↦ isCoprime hpq]
  exact (Ideal.span_singleton_eq_span_singleton.mpr (associated_prod hf hsq)).symm


end Factors

end Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {f : K[X]}

instance instFactIrreducible (p : f.Factors) : Fact (Irreducible (p : K[X])) := ⟨p.irreducible⟩

instance instFiniteDimensional (p : f.Factors) : FiniteDimensional K (AdjoinRoot (p : K[X])) :=
  (powerBasis p.irreducible.ne_zero).finite

instance instNumberField [NumberField K] (p : f.Factors) :
    NumberField (AdjoinRoot (p : K[X])) :=
  .of_module_finite K _


lemma minpoly_root_factor (p : f.Factors) : minpoly K (root (p : K[X])) = (p : K[X]) := by
  rw [minpoly_root p.irreducible.ne_zero, p.monic.leadingCoeff, inv_one, map_one, mul_one]


open IntermediateField in

lemma isSeparable_of_separable (hf : f.Separable) (p : f.Factors) :
    Algebra.IsSeparable K (AdjoinRoot (p : K[X])) := by
  have hsep : IsSeparable K (root (p : K[X])) := by
    rw [IsSeparable, minpoly_root_factor p]
    exact p.separable hf
  have htop : K⟮root (p : K[X])⟯ = ⊤ :=
    adjoin_eq_top_of_algebra (F := K) (S := {root (p : K[X])}) adjoinRoot_eq_top
  have h := (isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot (p : K[X]))).2 hsep
  rw [htop] at h
  exact (isSeparable_top (F := K) (E := AdjoinRoot (p : K[X]))).mp h


noncomputable def equivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) → AdjoinRoot (p : K[X])) :=
  have : Finite f.Factors := Factors.finite hf
  AlgEquiv.ofRingEquiv (f :=
    (Ideal.quotEquivOfEq (Factors.span_eq_iInf_span hf hsq)).trans <|
      Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hpq ↦ Factors.isCoprime_span hpq)
    fun _ ↦ rfl


noncomputable def projFactor (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) :
    AdjoinRoot f →+* AdjoinRoot (p : K[X]) :=
  (Pi.evalRingHom _ p).comp (equivPiFactors hf hsq).toRingEquiv.toRingHom

@[simp]
lemma projFactor_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    projFactor hf hsq p (mk f q) = mk (p : K[X]) q :=
  rfl


noncomputable def modPowEquivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) :
    Units.modPow (AdjoinRoot f) n ≃*
      ((p : f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) n) :=
  (Units.modPow.congr (equivPiFactors hf hsq).toMulEquiv n).trans <|
    Units.modPow.piEquiv (fun p : f.Factors ↦ AdjoinRoot (p : K[X])) n


@[simp]
lemma modPowEquivPiFactors_unit (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) {a : AdjoinRoot f}
    (ha : IsUnit a) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (ha.unit : Units.modPow (AdjoinRoot f) n) p =
      ((ha.map (projFactor hf hsq p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) n) := by
  simp only [modPowEquivPiFactors, MulEquiv.trans_apply, Units.modPow.congr,
    QuotientGroup.congrRangePowMonoidHom, QuotientGroup.congr_mk, Units.modPow.piEquiv,
    QuotientGroup.mulEquivPiModRangePowMonoidHom_apply]
  exact congrArg _ (Units.ext rfl)


end AdjoinRoot

end EtaleDecomposition


section NumberField

open NumberField

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

instance Rat.instIsPrincipalIdealRingRingOfIntegers : IsPrincipalIdealRing (𝓞 ℚ) :=
  .of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) Rat.ringOfIntegersEquiv.symm.surjective


theorem isIntegralClosure_int_integralClosure :
    IsIntegralClosure (integralClosure (𝓞 K) L) ℤ L := by
  refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · exact ⟨⟨x, IsIntegral.tower_top (A := 𝓞 K) hx⟩, rfl⟩
  · have hyint : IsIntegral (𝓞 K) (y : L) := y.2
    have := isIntegral_trans (R := ℤ) (y : L) hyint
    rwa [show (y : L) = x from hy] at this

variable [NumberField K] [FiniteDimensional K L]


theorem NumberField.finite_classGroup_integralClosure :
    Finite (ClassGroup (integralClosure (𝓞 K) L)) := by
  have : NumberField L := .of_module_finite K L
  have := isIntegralClosure_int_integralClosure K L
  have := ClassGroup.fintypeOfAdmissibleOfFinite ℚ L
    (S := integralClosure (𝓞 K) L) AbsoluteValue.absIsAdmissible
  exact Finite.of_fintype _


theorem NumberField.fg_units_integralClosure :
    IsMulFG (integralClosure (𝓞 K) L)ˣ := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] (𝓞 L) :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  exact Group.fg_of_surjective (f := (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).toMonoidHom) (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).surjective


end NumberField


section Discriminant

open NumberField Module

variable {K : Type*} [Field K] [NumberField K]


end Discriminant

end
end M0
section M1


section


open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionalIdeal


section PrincipalIdeal

variable [IsDomain R]

lemma spanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]


lemma toPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, spanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩


lemma _root_.ClassGroup.mk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩


end PrincipalIdeal

variable [IsDedekindDomain R]


noncomputable def unitOfPrime (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] lemma coe_unitOfPrime (v : HeightOneSpectrum R) :
    ((unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal := rfl


noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)

@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl


noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e ↦ unitOfPrime v ^ e)

lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom]

lemma count_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]


lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K (Units.ne_zero I),
    ← finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  exact finprod_congr fun v ↦ by rw [h v]


theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring


theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, valuation_eq_exp_neg_count v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]


section NthRoot

variable (R K)


def nDivisible (n : ℕ) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right

variable {R K} in
lemma mem_nDivisible {n : ℕ} {I : (FractionalIdeal R⁰ K)ˣ} :
    I ∈ nDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K) :=
  Iff.rfl


noncomputable def nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:ℤ)) (by simp) (toFinsupp I))

lemma count_nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (nthRootFun R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [nthRootFun, count_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]


noncomputable def nthRootHom (n : ℕ) : nDivisible R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v ↦ by
    simp only [count_nthRootFun, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v ↦ by
    rw [count_nthRootFun, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_nthRootFun, count_nthRootFun, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]

variable {R K} in
@[simp] lemma nthRootHom_apply (n : ℕ) (I : nDivisible R K n) :
    nthRootHom R K n I = nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl


lemma nthRootHom_pow (n : ℕ) (I : nDivisible R K n) :
    (nthRootHom R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    count_nthRootFun, Int.mul_ediv_cancel' (I.2 v)]


end NthRoot


section NthRootClass


variable (R K)


def unitsNDivisible (n : ℕ) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (nDivisible R K n)

variable {R K} in
lemma mem_unitsNDivisible {n : ℕ} {u : Kˣ} :
    u ∈ unitsNDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (spanSingleton R⁰ (u : K)) := by
  rw [unitsNDivisible, Subgroup.mem_comap, mem_nDivisible]
  simp only [coe_toPrincipalIdeal]


def unitsNDivisibleToNDivisible (n : ℕ) :
    unitsNDivisible R K n →* nDivisible R K n :=
  (toPrincipalIdeal R K).restrict fun _ hx ↦ hx

@[simp] lemma coe_unitsNDivisibleToNDivisible (n : ℕ) (u : unitsNDivisible R K n) :
    (unitsNDivisibleToNDivisible R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl


noncomputable def nthRootClass (n : ℕ) : unitsNDivisible R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((nthRootHom R K n).comp (unitsNDivisibleToNDivisible R K n))

@[simp]
lemma nthRootClass_apply (n : ℕ) (u : unitsNDivisible R K n) :
    nthRootClass R K n u =
      ClassGroup.mk K (nthRootHom R K n (unitsNDivisibleToNDivisible R K n u)) :=
  rfl


lemma nthRootClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (u : unitsNDivisible R K n) :
    nthRootClass R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [nthRootClass_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · intro ⟨w, hw⟩
    
    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (toPrincipalIdeal_eq_one_iff _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩
    
    refine ⟨w, count_injective fun v ↦ ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (toPrincipalIdeal_eq_one_iff _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

end NthRootClass

end FractionalIdeal

end
end M1
section M2


section


open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors Classical

section DenomIdeal

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]


abbrev IsDedekindDomain.SInteger.denomIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff {x : K} {r : R} :
    r ∈ denomIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

end DenomIdeal

section IdealExtension

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [IsDedekindDomain R]


theorem Ideal.map_eq_top_of_inv_subset {A : Subalgebra R K} {I : Ideal R} (hI : I ≠ ⊥)
    (h : (((I : FractionalIdeal R⁰ K)⁻¹ : FractionalIdeal R⁰ K) : Set K) ⊆ A) :
    Ideal.map (algebraMap R A) I = ⊤ := by
  set M := Ideal.map (algebraMap R A) I
  have key : (1 : Submodule R K) ≤ (M.restrictScalars R).map A.val.toLinearMap := by
    rw [← FractionalIdeal.coe_one, ← mul_inv_cancel₀ (show ((I : FractionalIdeal R⁰ K)) ≠ 0 by simpa using hI),
      FractionalIdeal.coe_mul]
    refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    exact ⟨algebraMap R A a * ⟨y, h hy⟩, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha), rfl⟩
  exact (Ideal.eq_top_iff_one M).mpr (by simpa using Submodule.one_le.mp key)

end IdealExtension

namespace IsDedekindDomain.SInteger

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))


lemma toSubring_le_valuationSubring {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
  fun _ hx ↦ hx v hv


example : IsFractionRing (S.integer K) K := inferInstance


instance isIntegrallyClosed : IsIntegrallyClosed (S.integer K) := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  refine ⟨⟨x, fun v hv ↦ ?_⟩, rfl⟩
  
  set V := (v.valuation K).valuationSubring with hV
  let _ : Algebra (S.integer K) V :=
    (Subring.inclusion (toSubring_le_valuationSubring K S hv)).toAlgebra
  have _ : IsScalarTower (S.integer K) V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hx.tower_top (A := V))
  rw [← hy]
  exact y.property


lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)


lemma mem_integer_of_mem_inv {v : HeightOneSpectrum R} (hv : v ∈ S) {y : K}
    (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) : y ∈ S.integer K := by
  intro w hw
  obtain ⟨a, ha, haw⟩ := exists_mem_notMem (show w ≠ v by rintro rfl; exact hw hv)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2


lemma map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ :=
  Ideal.map_eq_top_of_inv_subset v.ne_bot fun _ hy ↦ mem_integer_of_mem_inv K S hv hy


lemma denomIdeal_not_le {x : K} (hx : x ∈ S.integer K) {w : HeightOneSpectrum R} (hw : w ∉ S) :
    ¬ denomIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x (hx w hw)
  refine fun hle ↦ d.property (hle ?_)
  rw [mem_denomIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩


lemma denomIdeal_ne_bot (x : K) : denomIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj R⁰ x
  refine fun h0 ↦ nonZeroDivisors.ne_zero hb ?_
  have : b ∈ denomIdeal K x := by rw [mem_denomIdeal_iff]; exact ⟨a, by rw [mul_comm]; exact hab⟩
  simpa [h0] using this


lemma map_denomIdeal_eq_top {x : K} (hx : x ∈ S.integer K) :
    Ideal.map (algebraMap R (S.integer K)) (denomIdeal K x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have h𝔭le : denomIdeal K x ≤ M.comap (algebraMap R (S.integer K)) :=
    (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
  have h𝔭ne : M.comap (algebraMap R (S.integer K)) ≠ ⊥ :=
    fun h0 ↦ denomIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ h𝔭le))
  have hprime : (M.comap (algebraMap R (S.integer K))).IsPrime := hM.isPrime.comap _
  have hwS : (⟨_, hprime, h𝔭ne⟩ : HeightOneSpectrum R) ∈ S :=
    by_contra fun hwn ↦ denomIdeal_not_le K S hx hwn h𝔭le
  have htop := map_asIdeal_eq_top K S hwS
  exact hM.ne_top (top_le_iff.mp (htop.ge.trans Ideal.map_comap_le))


theorem map_comap_eq (I : Ideal (S.integer K)) :
    Ideal.map (algebraMap R (S.integer K)) (I.comap (algebraMap R (S.integer K))) = I := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  set f := algebraMap R (S.integer K)
  set J := Ideal.map f (I.comap f)
  
  have key (d : R) (hd : d ∈ denomIdeal K (x : K)) : f d * x ∈ J := by
    obtain ⟨s, hs⟩ := (mem_denomIdeal_iff K).mp hd
    have hfx : f d * x = f s := Subtype.ext (by simpa [f] using hs)
    exact hfx ▸ Ideal.mem_map_of_mem f (show f s ∈ I from hfx ▸ I.mul_mem_left _ hx)
  
  have hsub : Ideal.map f (denomIdeal K (x : K)) ≤ J.colon {x} :=
    Ideal.map_le_iff_le_comap.mpr fun d hd ↦ Submodule.mem_colon_singleton.mpr (key d hd)
  simpa using hsub ((Ideal.eq_top_iff_one _).mp (map_denomIdeal_eq_top K S x.property))


instance isNoetherianRing : IsNoetherianRing (S.integer K) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I ↦ ?_
  rw [← map_comap_eq K S I]
  exact Ideal.FG.map (IsNoetherian.noetherian (R := R) (I.comap (algebraMap R (S.integer K))))
    (algebraMap R (S.integer K))


lemma comap_ne_bot {P : Ideal (S.integer K)} (hP : P ≠ ⊥) :
    P.comap (algebraMap R (S.integer K)) ≠ ⊥ := by
  intro h0
  exact hP (by rw [← map_comap_eq K S P, h0, Ideal.map_bot])


instance dimensionLEOne : Ring.DimensionLEOne (S.integer K) := by
  refine ⟨fun {P} hP hPp ↦ ?_⟩
  set f := algebraMap R (S.integer K) with hf
  
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPp.ne_top
  have hcP : P.comap f ≠ ⊥ := comap_ne_bot K S hP
  have hMne : M ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPM))
  have hcM : M.comap f ≠ ⊥ := comap_ne_bot K S hMne
  
  have hcPmax : (P.comap f).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hcP (hPp.comap f)
  have hcMprime : (M.comap f).IsPrime := hM.isPrime.comap f
  have heq : P.comap f = M.comap f :=
    hcPmax.eq_of_le hcMprime.ne_top (Ideal.comap_mono hPM)
  
  rwa [← map_comap_eq K S P, heq, map_comap_eq K S M]


instance isDedekindDomain : IsDedekindDomain (S.integer K) where


lemma map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  set i : S.integer K →+* (v.valuation K).valuationSubring :=
    Subring.inclusion (toSubring_le_valuationSubring K S hv)
  refine ne_top_of_le_ne_top (Ideal.comap_ne_top i (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
    (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
  exact (v.valuation K).mem_maximalIdeal_iff.mpr ((v.valuation_lt_one_iff_mem a).mpr ha)

lemma comap_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).comap (algebraMap R (S.integer K)) =
      v.asIdeal := by
  set f := algebraMap R (S.integer K) with hf
  refine (v.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  rw [Ne, Ideal.comap_eq_top_iff]
  exact map_asIdeal_ne_top K S hv

lemma isMaximal_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K) with hf
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f := (comap_map_asIdeal K S hv).ge.trans (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← map_comap_eq K S M, hceq] at hM


lemma map_asIdeal_ne_bot {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊥ := by
  intro h
  refine v.ne_bot ?_
  rw [← comap_map_asIdeal K S hv, h,
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))]


noncomputable def primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_map_asIdeal K S hv).isPrime
  ne_bot := map_asIdeal_ne_bot K S hv

@[simp] lemma primeOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (primeOfNotMem K S hv).asIdeal = Ideal.map (algebraMap R (S.integer K)) v.asIdeal :=
  rfl


noncomputable def primeBelow (P : HeightOneSpectrum (S.integer K)) : HeightOneSpectrum R where
  asIdeal := P.asIdeal.comap (algebraMap R (S.integer K))
  isPrime := P.isPrime.comap _
  ne_bot := comap_ne_bot K S P.ne_bot

@[simp] lemma primeBelow_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (primeBelow K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  rfl

lemma primeBelow_notMem (P : HeightOneSpectrum (S.integer K)) : primeBelow K S P ∉ S := by
  intro hv
  have h1 := map_asIdeal_eq_top K S hv
  rw [primeBelow_asIdeal, map_comap_eq] at h1
  exact P.isPrime.ne_top h1


noncomputable def heightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := primeOfNotMem K S v.property
  invFun P := ⟨primeBelow K S P, primeBelow_notMem K S P⟩
  left_inv v := Subtype.ext <| HeightOneSpectrum.ext <| comap_map_asIdeal K S v.property
  right_inv P := HeightOneSpectrum.ext <| map_comap_eq K S P.asIdeal


lemma comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K) with hf
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := map_asIdeal_ne_bot K S hv
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := map_comap_eq K S _
  rw [hassoc, Ideal.map_pow, Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]


lemma intValuationDef_map {v : HeightOneSpectrum R} (hv : v ∉ S) (a : R) :
    (primeOfNotMem K S hv).intValuationDef (algebraMap R (S.integer K) a) =
      v.intValuationDef a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hfa : algebraMap R (S.integer K) a ≠ 0 := fun h ↦ ha
    (FaithfulSMul.algebraMap_injective R (S.integer K)
      (h.trans (map_zero (algebraMap R (S.integer K))).symm))
  have hmem (k : ℕ) : a ∈ v.asIdeal ^ k ↔
      algebraMap R (S.integer K) a ∈ (primeOfNotMem K S hv).asIdeal ^ k := by
    rw [primeOfNotMem_asIdeal, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_pow K S hv]
  suffices h : Associates.count (Associates.mk (primeOfNotMem K S hv).asIdeal)
        (Associates.mk (Ideal.span {algebraMap R (S.integer K) a})).factors =
      Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {a})).factors by
    rw [v.intValuationDef_if_neg ha, (primeOfNotMem K S hv).intValuationDef_if_neg hfa, h]
  refine Nat.le_antisymm ?_ ?_
  · exact (v.le_count_iff ha _).mpr
      ((hmem _).mpr (((primeOfNotMem K S hv).le_count_iff hfa _).mp le_rfl))
  · exact ((primeOfNotMem K S hv).le_count_iff hfa _).mpr
      ((hmem _).mp ((v.le_count_iff ha _).mp le_rfl))


lemma valuation_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (heightOneSpectrumEquiv K S v).valuation K x = (v : HeightOneSpectrum R).valuation K x := by
  have hR (a : R) : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
      (v : HeightOneSpectrum R).valuation K (algebraMap R K a) := by
    have e1 : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
        (primeOfNotMem K S v.property).intValuationDef (algebraMap R (S.integer K) a) := by
      rw [IsScalarTower.algebraMap_apply R (S.integer K) K a,
        HeightOneSpectrum.valuation_of_algebraMap]; rfl
    rw [e1, intValuationDef_map K S v.property a, HeightOneSpectrum.valuation_of_algebraMap]; rfl
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, hR a, hR b]


instance : Module.IsTorsionFree R (S.integer K) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  exact FaithfulSMul.algebraMap_injective R (S.integer K)


lemma extendedHom_surjective :
    Function.Surjective (ClassGroup.extendedHom R (S.integer K)) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (S.integer K)) ≠ ⊥ := by
    have := I.2; rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  refine ⟨ClassGroup.mk0 ⟨(I : Ideal (S.integer K)).comap (algebraMap R (S.integer K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (comap_ne_bot K S hI)⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg _ (Subtype.ext (map_comap_eq K S _))


instance finite_classGroup [Finite (ClassGroup R)] : Finite (ClassGroup (S.integer K)) :=
  .of_surjective _ (extendedHom_surjective K S)


instance subsingleton_classGroup [Subsingleton (ClassGroup R)] :
    Subsingleton (ClassGroup (S.integer K)) :=
  (extendedHom_surjective K S).subsingleton


end IsDedekindDomain.SInteger

end
end M2
section M3


section


open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors


theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : IsMulFG G :=
  (GroupFG.iff_add_fg).mpr (Module.Finite.iff_addGroup_fg.mp h)


theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [IsMulFG G] (H : Subgroup G) :
    IsMulFG H :=
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)


theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : IsMulFG φ.ker) (hrange : IsMulFG φ.range) : IsMulFG G := by
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hker)
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hrange)
  
  obtain ⟨V, -, hVfin, hTV⟩ := (Set.exists_subset_image_finite_and (s := Set.univ)).mp
    ⟨T, fun t ht ↦ by simpa using hT.le (Subgroup.subset_closure ht), hTfin, subset_rfl⟩
  refine Group.fg_iff.mpr ⟨V ∪ S, ?_, hVfin.union hSfin⟩
  refine Subgroup.map_injective_of_ker_le φ
    (hS.ge.trans (Subgroup.closure_mono Set.subset_union_right)) le_top
    (le_antisymm (Subgroup.map_mono le_top) ?_)
  rw [← MonoidHom.range_eq_map, ← hT, MonoidHom.map_closure, Set.image_union]
  exact Subgroup.closure_mono (hTV.trans Set.subset_union_left)


namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]


variable (S : Set (HeightOneSpectrum R))


noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl


theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in

noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm


theorem fg_sUnit [IsMulFG Rˣ] (hS : S.Finite) : IsMulFG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective


section Rank

open Module


variable [Finite (ClassGroup R)]


end Rank


variable (S : Set (HeightOneSpectrum R)) (n : ℕ)


noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coe_sUnitToSelmer (x : S.unit K) :
    (sUnitToSelmer K S n x : Units.modPow K n) = QuotientGroup.mk (x : Kˣ) :=
  rfl


noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩


lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]


lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  rw [mem_unitsNDivisible, ← (SInteger.heightOneSpectrumEquiv K S).forall_congr_right,
    Subtype.forall]
  exact forall₂_congr fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      ← SInteger.valuationOfNeZero_heightOneSpectrumEquiv K S ⟨v, hv⟩,
      toAdd_valuationOfNeZero, Int.dvd_neg]


noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun u hu ↦ (mem_selmerGroup_iff_unitsNDivisible K S n u).mpr hu

@[simp] lemma coe_selmerGroupFromUnits (u : unitsNDivisible (S.integer K) K n) :
    (selmerGroupFromUnits K S n u : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) := rfl

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩


lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩


noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl


theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  simp only [MonoidHom.mem_range, Subtype.ext_iff, coe_sUnitToSelmer, coe_selmerGroupFromUnits,
    Units.modPow.mk_eq_mk_iff]
  refine (S.unitEquivUnitsInteger K).symm.toEquiv.exists_congr fun a ↦ exists_congr fun w ↦ ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, coe_unitEquivUnitsInteger_symm,
    eq_comm]


variable (R) in

theorem finite_selmerGroup [Finite (ClassGroup R)] [IsMulFG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker


section Etale

variable {ι : Type*} (L : ι → Type*) [(i : ι) → Field (L i)]
  (B : (i : ι) → Type*) [(i : ι) → CommRing (B i)] [(i : ι) → IsDedekindDomain (B i)]
  [(i : ι) → Algebra (B i) (L i)] [(i : ι) → IsFractionRing (B i) (L i)]
  (S : (i : ι) → Set (HeightOneSpectrum (B i))) (n : ℕ)


variable {A : Type*} [CommRing A]


end Etale


section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)


end NumberField

end IsDedekindDomain

end
end M3
section M4


section


namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)


lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field


lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field


lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h


namespace Point

variable [W.IsElliptic]


def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]


def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl


def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]


def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }


end Point

end WeierstrassCurve.Affine

end
end M4
section M5


section


section CommRing

variable {R : Type*} [CommRing R]


lemma sq_add_add_eq_mul_mul_of_mul_mul_eq_zero {a b c : R} (h : a * b * c = 0) :
    (a * b + a * c + b * c) ^ 2 = (b * c - a) * (a * c - b) * (a * b - c) := by
  linear_combination (a ^ 2 - a * b * c + 2 * a + b ^ 2 + 2 * b + c ^ 2 + 2 * c + 1) * h


lemma sq_add_mul_eq_mul_mul_of_mul_eq_zero {a b c d e : R} (had : a * d = 0)
    (h : b * c = d - e ^ 2 * a) : (d + e * a) ^ 2 = (d - a) * b * c := by
  grobner

end CommRing

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)


open Polynomial


noncomputable abbrev f : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

lemma natDegree_f : W.f.natDegree = 3 := by
  simp only [f]
  compute_degree!

lemma monic_f : W.f.Monic := by
  simp only [f]
  monicity!

lemma f_ne_zero : W.f ≠ 0 := W.monic_f.ne_zero

lemma degree_f : W.f.degree = 3 := by
  rw [degree_eq_natDegree W.f_ne_zero, natDegree_f]; rfl


lemma discr_f : W.f.discr = W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆
    - 27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three W.degree_f]
  simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num


lemma Δ_eq_discr_f [W.IsCharNeTwoNF] : W.Δ = 16 * W.f.discr := by
  rw [Δ_of_isCharNeTwoNF W, W.discr_f]; ring

lemma discr_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.discr ≠ 0 := fun h ↦
  W.isUnit_Δ.ne_zero (by rw [W.Δ_eq_discr_f, h, mul_zero])


protected lemma two_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : (2 : K) ≠ 0 := fun h2 ↦
  W.isUnit_Δ.ne_zero <| by rw [Δ_eq_discr_f]; grind [W.discr_f_ne_zero]

lemma derivative_f : derivative W.f = C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄ := by
  simp [f, C_ofNat]
  ring


lemma aeval_f_mul_add_aeval_derivative_f_mul_eq_discr {A : Type*} [CommRing A] [Algebra K A]
    (t : A) :
    aeval t W.f * ((18 * algebraMap K A W.a₄ - 6 * algebraMap K A W.a₂ ^ 2) * t
        + (15 * algebraMap K A W.a₂ * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₂ ^ 3
          - 27 * algebraMap K A W.a₆))
      + aeval t (derivative W.f) * ((2 * algebraMap K A W.a₂ ^ 2 - 6 * algebraMap K A W.a₄) * t ^ 2
        + (2 * algebraMap K A W.a₂ ^ 3 - 7 * algebraMap K A W.a₂ * algebraMap K A W.a₄
          + 9 * algebraMap K A W.a₆) * t
        + (algebraMap K A W.a₂ ^ 2 * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₄ ^ 2
          + 3 * algebraMap K A W.a₂ * algebraMap K A W.a₆)) = algebraMap K A W.f.discr := by
  rw [derivative_f, discr_f]
  simp only [f, map_add, map_mul, map_pow, map_sub, map_ofNat, aeval_C, aeval_X]
  ring

lemma separable_f [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.Separable := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr (X : K[X])
  simp only [aeval_X_left, AlgHom.id_apply, algebraMap_eq] at h
  obtain ⟨d, c, h⟩ : ∃ d c : K[X], W.f * d + derivative W.f * c = C W.f.discr := ⟨_, _, h⟩
  refine ⟨C W.f.discr⁻¹ * d, C W.f.discr⁻¹ * c, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm d, mul_comm c, h, ← C_mul,
    inv_mul_cancel₀ W.discr_f_ne_zero, C_1]

lemma squarefree_f [W.IsElliptic] [W.IsCharNeTwoNF] : Squarefree W.f :=
  (separable_f W).squarefree

lemma eval_f (x : K) : W.f.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by simp [f]

lemma map_eval_f {L : Type*} [CommRing L] [Algebra K L] (x : K) :
    algebraMap K L (W.f.eval x) = algebraMap K L x ^ 3 +
      algebraMap K L W.a₂ * algebraMap K L x ^ 2 +
      algebraMap K L W.a₄ * algebraMap K L x + algebraMap K L W.a₆ := by
  simp [f]

lemma equation_iff_eval_f_eq_sq [W.IsCharNeTwoNF] (x y : K) :
    W.Equation x y ↔ W.f.eval x = y ^ 2 := by
  rw [equation_iff x y, eq_comm]
  simp [f]

@[simp]
lemma negY_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x y : K) : W.negY x y = -y := by
  rw [negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  ring


lemma slope_self_of_isCharNeTwoNF [DecidableEq K] [W.IsCharNeTwoNF] {x y : K}
    (hy : y ≠ W.negY x y) :
    W.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / (2 * y) := by
  rw [slope_of_Y_ne rfl hy, negY_of_isCharNeTwoNF, a₁_of_isCharNeTwoNF, zero_mul, sub_zero,
    sub_neg_eq_add, ← two_mul]


lemma ne_zero_of_eval_f_ne_zero [W.IsCharNeTwoNF] {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) : y ≠ 0 :=
  fun h0 ↦ hx <| by simp [(equation_iff_eval_f_eq_sq W x y).mp h, h0]


noncomputable abbrev fCofactor (x : K) : K[X] :=
  X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)

lemma natDegree_fCofactor (x : K) : (W.fCofactor x).natDegree = 2 := by
  simp only [fCofactor]
  compute_degree!

lemma monic_fCofactor (x : K) : (W.fCofactor x).Monic := by
  simp only [fCofactor]
  monicity!

lemma eval_fCofactor_self (x : K) :
    (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
  simp [fCofactor]
  ring

lemma fCofactor_mul_eq (x : K) : W.fCofactor x * (X - C x) = W.f - C (W.f.eval x) := by
  simp [fCofactor, f]
  algebra


lemma C_sub_X_mul_eq_C_sub_fCofactor (x : K) :
    (C x - X) * (X + C (2 * x + W.a₂)) = C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) - W.fCofactor x := by
  simp only [fCofactor, C_eq_algebraMap]
  algebra

lemma f_eq_mul_of_eval_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.f = W.fCofactor x * (X - C x) := by
  simp [fCofactor_mul_eq, hx]

lemma discr_fCofactor (x : K) :
    (W.fCofactor x).discr = (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) := by
  have hdeg : (W.fCofactor x).degree = 2 := by
    rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, W.natDegree_fCofactor x]; rfl
  rw [discr_of_degree_eq_two hdeg]
  simp only [fCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num


lemma discr_f_eq_discr_fCofactor_mul_sq {x : K} (hx : W.f.eval x = 0) :
    W.f.discr = (W.fCofactor x).discr * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx, mul_comm]
  rw [discr_X_sub_C_mul (W.monic_fCofactor x) (by rw [W.natDegree_fCofactor]; norm_num) x,
    W.eval_fCofactor_self x]


private lemma f_dvd_of_fCofactor_dvd {x r s : K} (hx : W.f.eval x = 0) (hr : r ≠ 0)
    (hdvd : W.fCofactor x ∣ (C r * X + C s) ^ 2 - (C x - X)) :
    W.f ∣ (X - C (-s / r)) ^ 2 * (X - C x) - -(C (1 / r) * X + C (-x / r)) ^ 2 := by
  obtain ⟨q, hq⟩ := hdvd
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨C (r⁻¹ ^ 2) * q, ?_⟩
  rw [W.f_eq_mul_of_eval_eq_zero hx]
  simp only [div_eq_mul_inv, map_mul, map_neg, one_mul, map_pow]
  grobner


private lemma mk_sq_ne_mk_C_sub_X {g : K[X]} (hg : g.Monic) (hg2 : 2 ≤ g.natDegree) {q : K[X]}
    (hq : 2 * q.natDegree < g.natDegree) (x : K) :
    AdjoinRoot.mk g q ^ 2 ≠ AdjoinRoot.mk g (C x - X) := by
  have hx : (C x - X).natDegree = 1 := by compute_degree!
  rw [← map_pow, Ne, AdjoinRoot.mk_eq_mk_iff_of_degree_lt hg
    (degree_lt_degree (natDegree_pow_le.trans_lt hq)) (degree_lt_degree (by lia))]
  intro h
  have := congrArg natDegree h
  rw [natDegree_pow, hx] at this
  lia

lemma fCofactor_eq_of_f_eq {xP xQ xR : K} (hf : W.f = (X - C xP) * (X - C xQ) * (X - C xR)) :
    W.fCofactor xP = (X - C xQ) * (X - C xR) ∧ W.fCofactor xQ = (X - C xP) * (X - C xR) ∧
      W.fCofactor xR = (X - C xP) * (X - C xQ) := by
  have key {u v w : K} (h : W.f = (X - C u) * ((X - C v) * (X - C w))) :
      W.fCofactor u = (X - C v) * (X - C w) := by
    have h₀ : W.f.eval u = 0 := by rw [h]; simp
    refine mul_left_cancel₀ (X_sub_C_ne_zero u) ?_
    rw [← h, W.f_eq_mul_of_eval_eq_zero h₀, mul_comm]
  exact ⟨key <| by rw [hf]; ring, key <| by rw [hf]; ring, key <| by rw [hf]; ring⟩


lemma deriv_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr x
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply, hx, zero_mul, zero_add,
    derivative_f, eval_add, eval_mul, eval_C, eval_X, eval_pow] at h
  exact left_ne_zero_of_mul (h ▸ W.discr_f_ne_zero)


abbrev A : Type _ := AdjoinRoot W.f


lemma exists_mk_eq (a : W.A) :
    ∃ r s t, a = AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq W.monic_f a
  rw [degree_eq_natDegree W.monic_f.ne_zero, natDegree_f] at hp
  exact ⟨_, _, _, congrArg (AdjoinRoot.mk W.f) <|
    eq_quadratic_of_degree_le_two <| Order.lt_succ_iff.mp hp⟩

lemma exists_X_sub_C_mul_eq (r s t : K) (hr : r ≠ 0) :
    ∃ ξ l m, AdjoinRoot.mk W.f (X - C ξ) * AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) =
       AdjoinRoot.mk W.f (C l * X + C m) := by
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨s / r - W.a₂, t - W.a₄ * r - s ^ 2 / r + W.a₂ * s,
    -W.a₆ * r - t * s / r + W.a₂ * t, ?_⟩
  rw [← map_mul, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
  refine ⟨C r, ?_⟩
  simp only [f, div_eq_mul_inv, map_sub, map_add, map_mul, map_pow, map_neg]
  grobner


abbrev A' (x : K) : Type _ := AdjoinRoot (W.fCofactor x)

lemma exists_mk_eq' {x : K} (a : W.A' x) :
    ∃ r s, a = AdjoinRoot.mk (W.fCofactor x) (C r * X + C s) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq (W.monic_fCofactor x) a
  rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, natDegree_fCofactor] at hp
  exact ⟨_, _, congrArg (AdjoinRoot.mk (W.fCofactor x)) <|
    eq_X_add_C_of_natDegree_le_one <| natDegree_le_of_degree_le <| Order.lt_succ_iff.mp hp⟩


noncomputable def equivProdA' [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    W.A ≃+* K × W.A' x :=
  let eA : W.A ≃+* K[X] ⧸ (Ideal.span {X - C x} * Ideal.span {W.fCofactor x}) :=
    Ideal.quotEquivOfEq <| by
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm, ← W.f_eq_mul_of_eval_eq_zero hx]
  have H : IsCoprime (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr <|
      (W.f_eq_mul_of_eval_eq_zero hx ▸ separable_f W).isCoprime.symm
  eA.trans <|
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x})
      H).trans <|
    RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv x |>.toRingEquiv) (RingEquiv.refl _)

lemma equivProdA'_apply [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) (p : K[X]) :
    W.equivProdA' hx (AdjoinRoot.mk W.f p) = (p.eval x, AdjoinRoot.mk (W.fCofactor x) p) :=
  rfl


lemma isUnit_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p : K[X]} :
    IsUnit (AdjoinRoot.mk W.f p) ↔
      IsUnit (p.eval x) ∧ IsUnit (AdjoinRoot.mk (W.fCofactor x) p) := by
  let e := W.equivProdA' hx
  refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · have : IsUnit (e _) := e.toRingHom.isUnit_map H
    rwa [W.equivProdA'_apply hx, Prod.isUnit_iff] at this
  · have : IsUnit (eval x p, AdjoinRoot.mk (W.fCofactor x) p) := by rwa [Prod.isUnit_iff]
    have : IsUnit (e.symm _) := e.symm.toRingHom.isUnit_map this
    convert this
    rw [RingEquiv.eq_symm_apply, W.equivProdA'_apply hx]

variable {W}

lemma isUnit_mk_sub_X_of_eval_f_ne_zero {x : K} (h : W.f.eval x ≠ 0) :
    IsUnit <| AdjoinRoot.mk W.f (C x - X) := by
  refine .of_mul_eq_one (AdjoinRoot.mk W.f (C (W.f.eval x)⁻¹ * W.fCofactor x)) ?_
  rw [← map_mul, mul_left_comm,
    show (1 : W.A) = AdjoinRoot.mk W.f (1 - C (eval x W.f)⁻¹ * W.f) by simp]
  congr 1
  have h1 : (C x - X) * W.fCofactor x = C (W.f.eval x) - W.f := by
    linear_combination -W.fCofactor_mul_eq x
  rw [h1, mul_sub, ← C_mul, inv_mul_cancel₀ h, map_one]

section

variable [W.IsCharNeTwoNF]

lemma y_eq_zero_of_eval_f_eq_zero {x y : K} (h : W.Equation x y) (hf : W.f.eval x = 0) :
    y = 0 := by
  rwa [equation_iff_eval_f_eq_sq, hf, eq_comm, sq_eq_zero_iff] at h

variable [W.IsElliptic]

lemma isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero {x : K} (h : W.f.eval x = 0) :
    IsUnit <| AdjoinRoot.mk W.f <| C x - X + W.fCofactor x := by
  have H : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := deriv_f_ne_zero W h
  rw [isUnit_mk_iff W h, map_add, AdjoinRoot.mk_self, add_zero]
  refine ⟨?_, .of_mul_eq_one (AdjoinRoot.mk _
    (C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (X + C (2 * x + W.a₂)))) ?_⟩
  · simpa [isUnit_iff_ne_zero, W.eval_fCofactor_self] using H
  · rw [← map_mul, mul_left_comm, W.C_sub_X_mul_eq_C_sub_fCofactor, mul_sub, ← C_mul]
    simp [inv_mul_cancel₀ H]


end


abbrev M : Type _ := Units.modPow W.A 2

lemma M.sq_eq_one (m : W.M) : m ^ 2 = 1 := Units.modPow.pow_eq_one m

lemma M.mul_self (m : W.M) : m * m = 1 := by rw [← sq, sq_eq_one]


variable [DecidableEq K] [W.IsCharNeTwoNF]

section μ₀

variable [W.IsElliptic]


noncomputable def μX (x : K) : W.M :=
  if hx : W.f.eval x = 0
    then (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit
    else (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit

@[simp] lemma μX_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.μX x = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit := by
  simp only [μX, dif_pos hx]

@[simp] lemma μX_of_eval_f_ne_zero {x : K} (hx : W.f.eval x ≠ 0) :
    W.μX x = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit := by
  simp only [μX, dif_neg hx]


noncomputable def μ₀ : W.Point → W.M
  | 0 => 1
  | .some x _ _ => W.μX x

@[simp] lemma μ₀_zero : W.μ₀ 0 = 1 := rfl

@[simp] lemma μ₀_some {x y : K} (h : W.Nonsingular x y) : W.μ₀ (.some x y h) = W.μX x := rfl

end μ₀


lemma Point.exists_eq_f_sub_sq_of_add_add_eq_zero {xP yP xQ yQ xR yR : K}
    (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) :
    ∃ pol, (X - C xP) * (X - C xQ) * (X - C xR) = W.f - pol ^ 2 ∧ pol.natDegree ≤ 1 := by
  refine ⟨linePolynomial xP yP <| W.slope xP xQ yP yQ, ?_, ?_⟩
  · have hgeneric : ¬(xP = xQ ∧ yP = W.negY xQ yQ) := by
      by_contra H
      simp [add_of_Y_eq H.1 H.2] at hPQR
    have := addPolynomial_slope hP.1 hQ.1 hgeneric |>.symm
    rw [neg_eq_iff_eq_neg] at this
    convert this using 1
    · congr
      rw [add_eq_zero_iff_eq_neg, neg_some, add_some hgeneric] at hPQR
      grind
    · simp [addPolynomial, polynomial]
  · simp only [linePolynomial, natDegree_add_C]
    compute_degree

open Point in
private lemma xQ_ne_xP_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h : W.f.eval xP = 0) :
    xQ ≠ xP := by
  contrapose! hPQR
  rw! [hPQR] at hQ ⊢
  rw! [y_eq_zero_of_eval_f_eq_zero hP.1 h, y_eq_zero_of_eval_f_eq_zero hQ.1 h]
  rw [add_self_of_Y_eq <| by simp, zero_add]
  exact some_ne_zero hR

open Point in

private lemma f_eq_prod_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.f = (X - C xP) * (X - C xQ) * (X - C xR) := by
  have hPQ : xQ ≠ xP := xQ_ne_xP_of_eval_f_eq_zero hP hQ hR hPQR h₁
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  have hpol₀ : pol = 0 := by
    refine pol.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {xP, xQ} (fun x hx ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      apply_fun (·.eval x) at hpol
      rcases hx with rfl | rfl <;>
        rw [eval_sub, ‹eval x (f W) = 0›] at hpol <;>
        simpa using hpol
    · grind
  rwa [hpol₀, zero_pow two_ne_zero, sub_zero, eq_comm] at hpol


private lemma exists_pol_of_eq_two_smul {x y : K} (h : W.Nonsingular x y) {P : W.Point}
    (hP : Point.some x y h = 2 • P) :
    ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  match P with
  | 0 => simp at hP 
  | .some ξ η h' =>
    rw [← sub_eq_zero, sub_eq_add_neg, two_smul, neg_add, ← add_assoc, add_rotate,
      Point.neg_some] at hP
    have H : W.Nonsingular ξ (W.negY ξ η) := (nonsingular_neg ξ η).mpr h'
    obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero H H h hP
    rw [← sq] at hpol
    obtain ⟨l, m, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hpol₁
    exact ⟨_, _, _, hpol⟩

variable [W.IsElliptic]

section μ₀_helper_lemmas

open Point

lemma μ₀_mul_eq_one (P : W.Point) : W.μ₀ P * W.μ₀ (-P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => rw [Point.neg_some h, μ₀_some, μ₀_some, M.mul_self]

variable {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ)
  (hR : W.Nonsingular xR yR) (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0)

include hPQR

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  have hf := f_eq_prod_of_eval_f_eq_zero hP hQ hR hPQR h₁ h₂
  have h₃ : W.f.eval xR = 0 := by rw [hf]; simp
  obtain ⟨hfcP, hfcQ, hfcR⟩ := W.fCofactor_eq_of_f_eq hf
  rw [μX_of_eval_f_eq_zero h₁, μX_of_eval_f_eq_zero h₂, μX_of_eval_f_eq_zero h₃,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  simp only [hfcP, hfcQ, hfcR,
    show ∀ (a b c : K), C a - X + (X - C b) * (X - C c) =
      (X - C b) * (X - C c) - (X - C a) by intro a b c; ring]
  rw [map_sub, map_sub _ _ (X - C xQ), map_sub _ _ (X - C xR)]
  simp only [map_mul]
  rw [← sq_add_add_eq_mul_mul_of_mul_mul_eq_zero <| by rw [← map_mul, ← map_mul, ← hf]; simp]
  exact ⟨_, rfl⟩


private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne (h : W.f.eval xP = 0)
    (hQ₀ : W.f.eval xQ ≠ 0) (hR₀ : W.f.eval xR ≠ 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rw [μX_of_eval_f_eq_zero h, μX_of_eval_f_ne_zero hQ₀, μX_of_eval_f_ne_zero hR₀,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  obtain ⟨γ, rfl⟩ : ∃ γ, pol = C γ * (X - C xP) := by
    apply_fun (·.eval xP) at hpol
    rw [eval_sub, h] at hpol
    exact exists_eq_C_mul_X_sub_C_of_natDegree_le_one hpol₁ (by simpa using hpol)
  rw [W.f_eq_mul_of_eval_eq_zero h, mul_assoc, mul_comm (W.fCofactor _),
    show (C γ * (X - C xP)) ^ 2 = (X - C xP) * (C γ ^ 2 * (X - C xP)) by ring, ← mul_sub] at hpol
  replace hpol := mul_left_cancel₀ (X_sub_C_ne_zero xP) hpol
  simp only [← map_mul]
  rw [show (C xP - X + fCofactor W xP) * (C xQ - X) * (C xR - X) =
    (fCofactor W xP - (X - C xP)) * (X - C xQ) * (X - C xR) by ring, map_mul, map_mul, map_sub]
  rw [← sq_add_mul_eq_mul_mul_of_mul_eq_zero (e := AdjoinRoot.mk W.f (C γ)) ?H₁ ?H₂]
  case H₁ =>
    rw [← map_mul, mul_comm, ← f_eq_mul_of_eval_eq_zero W h]
    simp
  case H₂ => simp only [← map_mul, ← map_pow, ← map_sub, hpol]
  exact ⟨_, rfl⟩

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero (h : W.f.eval xP = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  by_cases hQ₀ : W.f.eval xQ = 0
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hQ hR hPQR h hQ₀
  by_cases hR₀ : W.f.eval xR = 0
  · rw [mul_right_comm]
    rw [add_right_comm] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hR hQ hPQR h hR₀
  exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne hP hQ hR hPQR h hQ₀ hR₀

lemma μX_mul_mul_eq_one : W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rcases eq_or_ne (W.f.eval xP) 0 with HP | HP
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero hP hQ hR hPQR HP
  rcases eq_or_ne (W.f.eval xQ) 0 with HQ | HQ
  · rw [mul_comm (W.μX xP)]
    rw [add_comm (Point.some xP ..)] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hQ hP hR hPQR HQ
  rcases eq_or_ne (W.f.eval xR) 0 with HR | HR
  · rw [mul_comm, ← mul_assoc]
    rw [add_comm, ← add_assoc] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hR hP hQ hPQR HR
  rw [μX_of_eval_f_ne_zero HP, μX_of_eval_f_ne_zero HQ, μX_of_eval_f_ne_zero HR,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  simp only [← map_mul, hpol, neg_sub,
    show (C xP - X) * (C xQ - X) * (C xR - X) = -((X - C xP) * (X - C xQ) * (X - C xR))
      by algebra]
  simp

end μ₀_helper_lemmas

lemma μ₀_mul_mul_eq_one_of_add_add_eq_zero {P Q R : W.Point} (hPQR : P + Q + R = 0) :
    μ₀ P * μ₀ Q * μ₀ R = 1 := by
  match P, Q, R with
  | 0, _, _ =>
    rw [zero_add, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, one_mul, hPQR, μ₀_mul_eq_one]
  | .some .., 0, _
  | .some .., .some .., 0 =>
    rw [add_zero, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, mul_one, hPQR, μ₀_mul_eq_one]
  | .some xP yP hP, .some xQ yQ hQ, .some xR yR hR =>
    simp only [μ₀_some]
    exact μX_mul_mul_eq_one hP hQ hR hPQR


noncomputable def μ : Multiplicative W.Point →* W.M :=
  .ofMapMulMulEqOne (f := μ₀ ∘ Multiplicative.toAdd) (by simp) fun P' Q' R' ↦ by
    simp_rw [← toAdd_eq_zero, toAdd_mul, Function.comp_apply]
    exact μ₀_mul_mul_eq_one_of_add_add_eq_zero

@[simp]
lemma μ_apply (P : W.Point) : μ (.ofAdd P) = μ₀ P := rfl

@[simp]
lemma μ₀_two_nsmul (P : W.Point) : W.μ₀ (2 • P) = 1 := by
  rw [← μ_apply, ofAdd_nsmul, map_pow, M.sq_eq_one]


private lemma exists_eq_two_smul_of_identities {x y ξ l m : K} (h : W.Nonsingular x y)
    (H₂ : x + 2 * ξ = l ^ 2 - W.a₂) (H₁ : 2 * x * ξ + ξ ^ 2 = W.a₄ - 2 * l * m)
    (H₀ : x * ξ ^ 2 = -W.a₆ + m ^ 2) :
    ∃ P, Point.some x y h = 2 • P := by
  
  have hy₀ : l * ξ + m ≠ 0 := fun h0 ↦ W.deriv_f_ne_zero (x := ξ)
    (by rw [eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀ + (l * ξ + m) * h0)
    (by linear_combination 2 * ξ * H₂ - H₁ + 2 * l * h0)
  have h2y : 2 * (l * ξ + m) ≠ 0 := mul_ne_zero W.two_ne_zero hy₀
  have hy : l * ξ + m ≠ W.negY ξ (l * ξ + m) :=
    sub_ne_zero.mp <| by rwa [negY_of_isCharNeTwoNF, sub_neg_eq_add, ← two_mul]
  have hsl : W.slope ξ ξ (l * ξ + m) (l * ξ + m) = l := by
    rw [W.slope_self_of_isCharNeTwoNF hy, div_eq_iff h2y]
    linear_combination 2 * ξ * H₂ - H₁
  let P : W.Point := .some ξ (l * ξ + m) <| equation_iff_nonsingular.mp <| by
    rw [equation_iff_eval_f_eq_sq, eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀
  suffices .some x y h = 2 • P ∨ .some x y h = 2 • (-P) from this.casesOn (⟨_, ·⟩) (⟨_, ·⟩)
  simp only [smul_neg, P, two_smul, Point.add_self_of_Y_ne hy, ← Point.X_eq_iff, hsl, addX,
    a₁_of_isCharNeTwoNF, zero_mul, add_zero]
  linear_combination H₂


lemma exists_eq_two_smul_iff {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  refine ⟨fun ⟨P, hP⟩ ↦ exists_pol_of_eq_two_smul h hP, fun ⟨ξ, l, m, H⟩ ↦ ?_⟩
  have H' : X ^ 3 - C (x + 2 * ξ) * X ^ 2 + C (2 * x * ξ + ξ ^ 2) * X - C (x * ξ ^ 2) =
      X ^ 3 - C (l ^ 2 - W.a₂) * X ^ 2 + C (W.a₄ - 2 * l * m) * X - C (-W.a₆ + m ^ 2) := by
    simp only [f] at H
    convert H using 1 <;> { simp only [C_eq_algebraMap]; algebra }
  replace H' n := congrArg (fun p ↦ p.coeff n) H'
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at H'
  exact exists_eq_two_smul_of_identities h (by simpa using congrArg (-·) (H' 2))
    (by simpa using H' 1) (by simpa using congrArg (-·) (H' 0))


lemma exists_eq_two_smul_iff' {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, AdjoinRoot.mk W.f ((X - C ξ) ^ 2 * (X - C x)) =
        AdjoinRoot.mk W.f (-(C l * X + C m) ^ 2) := by
  rw [exists_eq_two_smul_iff]
  refine ⟨fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩, fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩⟩
  · rw [H, map_sub, sub_eq_add_neg, map_neg, add_eq_right]
    simp
  · rw [AdjoinRoot.mk_eq_mk, sub_neg_eq_add] at H
    have hmon : ((X - C ξ) ^ 2 * (X - C x) + (C l * X + C m) ^ 2).Monic := by monicity!
    have hf := eq_of_dvd_of_natDegree_le_of_leadingCoeff H
      (by rw [natDegree_f]; compute_degree!) (by rw [W.monic_f.leadingCoeff, hmon.leadingCoeff])
    linear_combination -hf

section kernel

variable {x y : K} (h : W.Nonsingular x y)

include h

private lemma eq_two_smul_of_μ_eq_one_of_ne (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x ≠ 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_ne_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨r, s, t, rfl⟩ := W.exists_mk_eq z
  have hr : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz
    exact mk_sq_ne_mk_C_sub_X W.monic_f (by rw [natDegree_f]; norm_num)
      (by have := natDegree_linear_le (a := s) (b := t); rw [natDegree_f]; lia) x hz
  obtain ⟨ξ, l, m, H⟩ := W.exists_X_sub_C_mul_eq r s t hr
  rw [← map_mul] at H
  refine ⟨ξ, l, m, ?_⟩
  apply_fun (fun p ↦ AdjoinRoot.mk W.f (X - C ξ) ^ 2 * p) at hz
  rw [← neg_inj, eq_comm, ← map_pow, ← map_mul, ← map_neg] at hz
  conv_rhs at hz => rw [← map_pow, ← map_mul, ← mul_pow, map_pow, H, ← map_pow, ← map_neg]
  convert hz
  ring

private lemma eq_two_smul_of_μ_eq_one_of_eq (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x = 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_eq_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r, s, hrs⟩ := W.exists_mk_eq' (AdjoinRoot.mk (W.fCofactor x) p)
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz
  have hdvd : W.fCofactor x ∣ W.f := ⟨X - C x, W.f_eq_mul_of_eval_eq_zero hx⟩
  have hz' : AdjoinRoot.mk (W.fCofactor x) (p ^ 2) =
      AdjoinRoot.mk (W.fCofactor x) (C x - X + W.fCofactor x) :=
    AdjoinRoot.mk_eq_mk.mpr <| hdvd.trans hz
  rw [map_pow, hrs, map_add _ _ (fCofactor ..), AdjoinRoot.mk_self, add_zero] at hz'
  have hr₀ : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz'
    exact mk_sq_ne_mk_C_sub_X (W.monic_fCofactor x) (W.natDegree_fCofactor x).ge
      (by rw [natDegree_fCofactor, natDegree_C]; norm_num) x hz'
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz'
  exact ⟨-s / r, 1 / r, -x / r, AdjoinRoot.mk_eq_mk.mpr (W.f_dvd_of_fCofactor_dvd hx hr₀ hz')⟩

lemma eq_two_smul_of_μ_eq_one (hμ : (μ <| .ofAdd <| .some x y h) = 1) :
    ∃ P : W.Point, .some x y h = 2 • P := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · exact eq_two_smul_of_μ_eq_one_of_eq h hμ hx
  · exact eq_two_smul_of_μ_eq_one_of_ne h hμ hx

end kernel


lemma ker_μ_eq : (μ (W := W)).ker = (nsmulAddMonoidHom 2).range.toSubgroup := by
  ext P'
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [MonoidHom.mem_ker, μ_apply, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
    AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply]
  constructor
  · match P with
    | 0 => exact fun _ ↦ ⟨0, by simp⟩
    | .some x y h => exact fun hμ ↦ (eq_two_smul_of_μ_eq_one h hμ).imp fun Q hQ ↦ hQ.symm
  · rintro ⟨Q, rfl⟩
    exact μ₀_two_nsmul Q


lemma finite_index_range_nsmulAddMonoidHom_two_iff :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex ↔ Finite (μ (W := W)).range := by
  rw [← AddSubgroup.finiteIndex_toSubgroup_iff, ← ker_μ_eq,
    Equiv.finite_iff (QuotientGroup.quotientKerEquivRange (μ (W := W))).symm.toEquiv]
  exact Subgroup.finiteIndex_iff_finite_quotient

end WeierstrassCurve.Affine


section Cubic


open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t s a b c : L}

private lemma Valuation.map_cubic_deriv_le_one (ha : v a ≤ 1) (hb : v b ≤ 1) (ht : v t ≤ 1) :
    v (3 * t ^ 2 + 2 * a * t + b) ≤ 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  (3 * t' ^ 2 + 2 * a' * t' + b').prop

private lemma Valuation.map_cubic_deriv_eq_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {δ : L} (hδ : v δ = 1)
    (hmul : (3 * t ^ 2 + 2 * a * t + b) * ((2 * a ^ 2 - 6 * b) * t ^ 2
      + (2 * a ^ 3 - 7 * a * b + 9 * c) * t + (a ^ 2 * b - 4 * b ^ 2 + 3 * a * c)) = δ) :
    v (3 * t ^ 2 + 2 * a * t + b) = 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  let c' : v.integer := ⟨c, hc⟩
  v.eq_one_of_mul_eq_one (v.map_cubic_deriv_le_one ha hb ht)
    ((2 * a' ^ 2 - 6 * b') * t' ^ 2 + (2 * a' ^ 3 - 7 * a' * b' + 9 * c') * t'
      + (a' ^ 2 * b' - 4 * b' ^ 2 + 3 * a' * c')).prop (hmul ▸ hδ)

private lemma Valuation.map_cofactor_eq_one (ha : v a ≤ 1) (ht : v t ≤ 1) (hs : v s ≤ 1)
    (hlt : v (s - t) < 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1) :
    v (s ^ 2 + t * s + t ^ 2 + a * (s + t) + b) = 1 := by
  have h2t : v (s + 2 * t + a) ≤ 1 :=
    let t' : v.integer := ⟨t, ht⟩
    let a' : v.integer := ⟨a, ha⟩
    let s' : v.integer := ⟨s, hs⟩
    (s' + 2 * t' + a').prop
  have hlt' : v ((s - t) * (s + 2 * t + a)) < v (3 * t ^ 2 + 2 * a * t + b) := by
    rw [hderiv, map_mul]
    exact (mul_le_of_le_one_right' h2t).trans_lt hlt
  rw [show s ^ 2 + t * s + t ^ 2 + a * (s + t) + b
      = (s - t) * (s + 2 * t + a) + (3 * t ^ 2 + 2 * a * t + b) by ring,
    v.map_add_eq_of_lt_right hlt', hderiv]

private lemma Valuation.map_sub_eq_one_or_eq_map_sq (ha : v a ≤ 1) (ht : v t ≤ 1) {x y : L}
    (hx : v x ≤ 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1)
    (hfac : (x - t) * (x ^ 2 + t * x + t ^ 2 + a * (x + t) + b) = y ^ 2) :
    v (x - t) = 1 ∨ v (x - t) = v y ^ 2 := by
  by_cases h1 : v (x - t) = 1
  · exact .inl h1
  refine .inr ?_
  have hlt : v (x - t) < 1 := lt_of_le_of_ne ((v.map_sub x t).trans (max_le hx ht)) h1
  rw [← map_pow, ← hfac, map_mul, v.map_cofactor_eq_one ha ht hx hlt hderiv, mul_one]

variable [Nontrivial L]

private lemma cubic_coeff_le_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) :
    ∀ i < (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree,
      v ((X ^ 3 + C a * X ^ 2 + C b * X + C c).coeff i) ≤ 1 := by
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  intro i hi
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]

private lemma Valuation.map_cubic_of_one_lt (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : 1 < v t) :
    v (t ^ 3 + a * t ^ 2 + b * t + c) = v t ^ 3 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  have h := v.map_eval_eq_of_one_lt hp (cubic_coeff_le_one v ha hb hc) ht
  rw [hdeg] at h
  simpa using h

private lemma Valuation.le_one_of_root_cubic (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) :
    v t ≤ 1 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  refine v.le_one_of_root_monic hp (cubic_coeff_le_one v ha hb hc) (by rw [hdeg]; norm_num) ?_
  simpa using heq

private lemma Valuation.map_sub_add_cofactor_eq_one [NoZeroDivisors L] (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hs : s ^ 3 + a * s ^ 2 + b * s + c = 0) (ht : t ^ 3 + a * t ^ 2 + b * t + c = 0)
    (hderiv : v (3 * s ^ 2 + 2 * a * s + b) = 1) :
    v (s - t + (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b))) = 1 := by
  have hs1 : v s ≤ 1 := v.le_one_of_root_cubic ha hb hc hs
  have ht1 : v t ≤ 1 := v.le_one_of_root_cubic ha hb hc ht
  have hprod : (s - t) * (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b)) = 0 := by
    linear_combination hs - ht
  rcases mul_eq_zero.mp hprod with h0 | h0
  · 
    rw [h0, zero_add,
      show t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b) = 3 * s ^ 2 + 2 * a * s + b by
        linear_combination -(t + 2 * s + a) * h0, hderiv]
  · 
    rw [h0, add_zero]
    have h2t : v (2 * s + t + a) ≤ 1 :=
      let t' : v.integer := ⟨t, ht1⟩
      let a' : v.integer := ⟨a, ha⟩
      let s' : v.integer := ⟨s, hs1⟩
      (2 * s' + t' + a').prop
    refine v.eq_one_of_mul_eq_one ((v.map_sub s t).trans (max_le hs1 ht1)) h2t ?_
    rw [show (s - t) * (2 * s + t + a) = 3 * s ^ 2 + 2 * a * s + b by linear_combination -h0,
      hderiv]

end Cubic

section CubicField

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b c : L}

private lemma Valuation.map_sub_eq_map_div_sq (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {x y : L} (hx : 1 < v x) (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) :
    v (x - t) = v (y / x) ^ 2 := by
  have hx0 : v x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hval : v y ^ 2 = v x ^ 3 := by rw [← map_pow, heq, v.map_cubic_of_one_lt ha hb hc hx]
  rw [v.map_sub_eq_of_lt_left (ht.trans_lt hx), map_div₀, div_pow, hval, pow_succ,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0)]

end CubicField

namespace WeierstrassCurve

variable {K Γ : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ]


structure IsIntegralAt (W : WeierstrassCurve K) (v : Valuation K Γ) : Prop where
  a₁ : v W.a₁ ≤ 1
  a₂ : v W.a₂ ≤ 1
  a₃ : v W.a₃ ≤ 1
  a₄ : v W.a₄ ≤ 1
  a₆ : v W.a₆ ≤ 1


lemma isIntegralAt_of_isCharNeTwoNF {W : WeierstrassCurve K} [W.IsCharNeTwoNF] {v : Valuation K Γ}
    (ha₂ : v W.a₂ ≤ 1) (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1) : W.IsIntegralAt v :=
  ⟨by simp [a₁_of_isCharNeTwoNF], ha₂, by simp [a₃_of_isCharNeTwoNF], ha₄, ha₆⟩


end WeierstrassCurve

namespace WeierstrassCurve.Affine

open IsDedekindDomain Polynomial UniqueFactorizationMonoid


variable {K : Type*} [Field K] (W : Affine K)


def badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] :
    Set (HeightOneSpectrum R) :=
  {v | v.valuation K 2 ≠ 1} ∪ {v | v.valuation K W.Δ ≠ 1} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆


lemma finite_badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes R).Finite :=
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one W.two_ne_zero).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one W.isUnit_Δ.ne_zero)).union
      (HeightOneSpectrum.Support.finite R W.a₂)).union
        (HeightOneSpectrum.Support.finite R W.a₄)).union
          (HeightOneSpectrum.Support.finite R W.a₆)

section BadPrimes

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R}

lemma valuation_a₂_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma isIntegralAt_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    W.IsIntegralAt (v.valuation K) :=
  isIntegralAt_of_isCharNeTwoNF (W.valuation_a₂_le_one_of_notMem_badPrimes R hv)
    (W.valuation_a₄_le_one_of_notMem_badPrimes R hv)
    (W.valuation_a₆_le_one_of_notMem_badPrimes R hv)

lemma valuation_Δ_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.Δ = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inr hne))))

lemma valuation_two_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inl hne))))


lemma valuation_discr_eq_one_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    v.valuation K W.f.discr = 1 := by
  have h16 : v.valuation K 16 = 1 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num, map_pow,
      W.valuation_two_eq_one_of_notMem_badPrimes R hv, one_pow]
  have hΔ := W.valuation_Δ_eq_one_of_notMem_badPrimes R hv
  rwa [W.Δ_eq_discr_f, map_mul, h16, one_mul] at hΔ

end BadPrimes

section DerivativeUnit


open WithZero in
private lemma eq_one_of_le_one_of_exp_neg_one_le_sq {t : ℤᵐ⁰} (h1 : t ≤ 1)
    (h2 : exp (-1) ≤ t ^ 2) : t = 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at h2
  rw [← exp_log ht0] at h1 h2 ⊢
  rw [← exp_nsmul, two_nsmul] at h2
  rw [← exp_zero] at h1
  rw [exp_eq_one]
  have e1 := exp_le_exp.mp h1
  have e2 := exp_le_exp.mp h2
  omega

open WithZero in

lemma valuation_deriv_eval_eq_one {v : Valuation K ℤᵐ⁰} {x : K} (hx : W.f.eval x = 0)
    (hW : W.IsIntegralAt v) (hd : exp (-1) ≤ v W.f.discr) :
    v (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1 := by
  have hx1 : v x ≤ 1 := by
    rw [eval_f] at hx
    exact v.le_one_of_root_cubic hW.a₂ hW.a₄ hW.a₆ hx
  have hfx : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∈ v.integer :=
    add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx1 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) hW.a₂) hx1)) hW.a₄
  have hcd' : (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) ∈ v.integer :=
    sub_mem (pow_mem (add_mem hx1 hW.a₂) 2) (mul_mem (ofNat_mem _ 4)
      (add_mem (add_mem (pow_mem hx1 2) (mul_mem hW.a₂ hx1)) hW.a₄))
  have hcd : v (W.fCofactor x).discr ≤ 1 := by rw [W.discr_fCofactor x]; exact hcd'
  rw [W.discr_f_eq_discr_fCofactor_mul_sq hx, map_mul, map_pow] at hd
  exact eq_one_of_le_one_of_exp_neg_one_le_sq hfx (hd.trans (mul_le_of_le_one_left' hcd))

end DerivativeUnit

section RingOfIntegers

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]


noncomputable abbrev ringOfIntegersFactor (p : W.f.Factors) : Type _ :=
  integralClosure R (AdjoinRoot (p : K[X]))


instance isDedekindDomain_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsDedekindDomain (W.ringOfIntegersFactor R p) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isDedekindDomain R K (AdjoinRoot (p : K[X])) _


instance isFractionRing_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsFractionRing (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X])) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isFractionRing_of_finite_extension R K (AdjoinRoot (p : K[X])) _


instance instIsTorsionFreeRingOfIntegersFactor (p : W.f.Factors) :
    Module.IsTorsionFree R (W.ringOfIntegersFactor R p) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  have hinj : Function.Injective (algebraMap R (AdjoinRoot (p : K[X]))) := by
    rw [IsScalarTower.algebraMap_eq R K (AdjoinRoot (p : K[X]))]
    exact (algebraMap K (AdjoinRoot (p : K[X]))).injective.comp (IsFractionRing.injective R K)
  exact fun a b hab ↦ hinj (congrArg Subtype.val hab)


lemma valuation_algebraMap_eq [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) (z : K) :
    (w.under R).valuation K z ^ w.asIdeal.ramIdxU R =
      w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) :=
  HeightOneSpectrum.valuation_liesOver _ _ _ z


lemma valuation_algebraMap_le_one [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) {z : K}
    (hz : (w.under R).valuation K z ≤ 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) ≤ 1 := by
  rw [← W.valuation_algebraMap_eq R p w z]
  simpa using pow_le_pow_left' hz _


lemma under_notMem_of_notMem_primesAbove [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    {S : Set (HeightOneSpectrum R)} {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
    (hw : w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) : w.under R ∉ S :=
  fun hv ↦ hw ((HeightOneSpectrum.mem_primesAbove_iff R _ _ w).mpr hv)


lemma root_cubic_eq_zero (p : W.f.Factors) :
    AdjoinRoot.root (p : K[X]) ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ = 0 := by
  have hz : AdjoinRoot.mk (p : K[X]) W.f = 0 :=
    AdjoinRoot.mk_eq_zero.mpr p.dvd
  simpa [f, AdjoinRoot.algebraMap_eq] using hz


lemma deriv_root_mul_eq_discr_f (p : W.f.Factors) :
    (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄)
        * ((2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 - 6 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄) * AdjoinRoot.root (p : K[X]) ^ 2
          + (2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 3 - 7 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ + 9 * algebraMap K (AdjoinRoot (p : K[X])) W.a₆) * AdjoinRoot.root (p : K[X])
          + (algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ - 4 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ ^ 2 + 3 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₆)) =
      algebraMap K (AdjoinRoot (p : K[X])) W.f.discr := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr (AdjoinRoot.root (p : K[X]))
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero.mpr p.dvd, zero_mul,
    zero_add, derivative_f] at h
  simpa only [map_add, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    AdjoinRoot.algebraMap_eq] using h


lemma mk_fCofactor_eq (p : W.f.Factors) (x : K) :
    AdjoinRoot.mk (p : K[X]) (W.fCofactor x) =
      AdjoinRoot.root (p : K[X]) ^ 2 + (algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₂) * AdjoinRoot.root (p : K[X]) + (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) := by
  simp only [fCofactor, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← AdjoinRoot.algebraMap_eq]

variable [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
  {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
  (hW : W.IsIntegralAt ((w.under R).valuation K)) (hd : (w.under R).valuation K W.f.discr = 1)
  
  
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include hW in

lemma valuation_root_le_one : w.valuation (AdjoinRoot (p : K[X])) (AdjoinRoot.root (p : K[X])) ≤ 1 :=
  Valuation.le_one_of_root_cubic _
    (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄)
    (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.root_cubic_eq_zero p)


lemma valuation_algebraMap_eq_one {z : K} (hz : (w.under R).valuation K z = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) = 1 := by
  rw [← W.valuation_algebraMap_eq R p w z, hz, one_pow]


include hW hd in

lemma valuation_deriv_root_eq_one :
    w.valuation (AdjoinRoot (p : K[X])) (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1 :=
  Valuation.map_cubic_deriv_eq_one _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.valuation_root_le_one R p hW) (W.valuation_algebraMap_eq_one R p hd)
    (W.deriv_root_mul_eq_discr_f p)


include hW in

lemma valuation_projFactor_torsion_eq_one {x : K} (hx : W.f.eval x = 0)
    (hdx : (w.under R).valuation K (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x)) = 1 := by
  rw [W.mk_fCofactor_eq p x]
  refine Valuation.map_sub_add_cofactor_eq_one _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (by rw [← W.map_eval_f, hx, map_zero]) (W.root_cubic_eq_zero p) ?_
  simpa only [map_add, map_mul, map_pow, map_ofNat] using
    W.valuation_algebraMap_eq_one R p (w := w) hdx

end RingOfIntegers

section Core

variable [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (p : W.f.Factors)
  {x y : K} (h : W.Equation x y) (hx : W.f.eval x ≠ 0)
  (u : (AdjoinRoot (p : K[X]))ˣ)
  (hu : (u : AdjoinRoot (p : K[X])) =
    algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]))
  (w : HeightOneSpectrum (W.ringOfIntegersFactor R p))
  (hW : W.IsIntegralAt ((w.under R).valuation K))
  
  
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include h hx hu hW


lemma even_valuationOfNeZero_sub_root_of_one_lt
    (hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hx0 : algebraMap K (AdjoinRoot (p : K[X])) x ≠ 0 := (w.valuation (AdjoinRoot (p : K[X]))).ne_zero_iff.mp (zero_lt_one.trans hx').ne'
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hkey : w.valuation (AdjoinRoot (p : K[X])) u = w.valuation (AdjoinRoot (p : K[X])) (Units.mk0 _ (div_ne_zero hy0 hx0)) ^ 2 := by
    rw [hu, Units.val_mk0]
    exact Valuation.map_sub_eq_map_div_sq _ (W.valuation_algebraMap_le_one R p w hW.a₂)
      (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
      (W.valuation_root_le_one R p hW) hx' heq
  simpa using w.dvd_toAdd_valuationOfNeZero hkey

include hderiv in

lemma even_valuationOfNeZero_sub_root_of_le_one
    (hx' : w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x) ≤ 1) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hfac : (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X])) * (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + AdjoinRoot.root (p : K[X]) * algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]))
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 := by
    linear_combination -W.root_cubic_eq_zero p - heq
  rcases Valuation.map_sub_eq_one_or_eq_map_sq _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_root_le_one R p hW) hx' hderiv hfac with h1 | h1
  · simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1)
      (by rw [Units.val_one, map_one, one_pow, hu, h1])
  · simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := Units.mk0 _ hy0)
      (by simpa [hu] using h1)

include hderiv in

lemma even_valuationOfNeZero_sub_root :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  by_cases hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)
  · exact W.even_valuationOfNeZero_sub_root_of_one_lt R p h hx u hu w hW hx'
  · exact W.even_valuationOfNeZero_sub_root_of_le_one R p h hx u hu w hW hderiv
      (not_lt.mp hx')

end Core

section Selmer


variable [W.IsElliptic] [W.IsCharNeTwoNF]


lemma projFactor_mk_C_sub_X (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (AdjoinRoot.mk W.f (C x - X)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) := by
  rw [AdjoinRoot.projFactor_mk, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]


lemma projFactor_mk_C_sub_X_add_fCofactor (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p
        (AdjoinRoot.mk W.f (C x - X + W.fCofactor x)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x) := by
  rw [AdjoinRoot.projFactor_mk, map_add, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))


noncomputable def selmerGroupFactor (p : W.f.Factors) :
    Subgroup (Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  IsDedekindDomain.selmerGroupAbove R (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X])) S 2


noncomputable def selmerGroupPi :
    Subgroup ((p : W.f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  Subgroup.pi Set.univ (W.selmerGroupFactor R S)


noncomputable def selmerGroupA : Subgroup W.M :=
  (W.selmerGroupPi R S).comap
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).toMonoidHom

lemma mem_selmerGroupA_iff (m : W.M) :
    m ∈ W.selmerGroupA R S ↔ ∀ p : W.f.Factors,
      AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m p ∈
        W.selmerGroupFactor R S p := by
  simp [selmerGroupA, selmerGroupPi, Subgroup.mem_pi]


lemma mem_selmerGroupFactor_unit_iff (p : W.f.Factors) (u : (AdjoinRoot (p : K[X]))ˣ) :
    (QuotientGroup.mk u : Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p ↔
      ∀ w : HeightOneSpectrum (W.ringOfIntegersFactor R p),
        w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S →
          (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) :=
  forall₂_congr fun w _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff w 2 u


variable (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K)) (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1)

include hS hSd in

lemma mem_selmerGroupFactor_of_eval_f_ne_zero {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) (p : W.f.Factors) :
    (((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R p hw
  refine W.even_valuationOfNeZero_sub_root R p h hx _ ?_ w (hS _ hv)
    (W.valuation_deriv_root_eq_one R p (hS _ hv) (hSd _ hv))
  exact W.projFactor_mk_C_sub_X x p

include hS hSd in

lemma mem_selmerGroupFactor_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0)
    (p : W.f.Factors) :
    (((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R p hw
  set u := ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
    (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit with hudef
  have hd1 : WithZero.exp (-1 : ℤ) ≤ (w.under R).valuation K W.f.discr := by
    rw [hSd _ hv]
    exact (WithZero.exp_le_exp.mpr (by lia)).trans_eq WithZero.exp_zero
  have hval : w.valuation (AdjoinRoot (p : K[X])) (u : AdjoinRoot (p : K[X])) = 1 := by
    rw [hudef, IsUnit.unit_spec, W.projFactor_mk_C_sub_X_add_fCofactor x p]
    exact W.valuation_projFactor_torsion_eq_one R p (hS _ hv) hx
      (W.valuation_deriv_eval_eq_one hx (hS _ hv) hd1)
  simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1) (by simp [hval])

section

variable [DecidableEq K]

include hS hSd in

lemma μX_component_mem_selmerGroupFactor {x y : K} (h : W.Equation x y) (p : W.f.Factors) :
    AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 (W.μX x) p ∈
      W.selmerGroupFactor R S p := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_eq_zero R S hS hSd hx p
  · rw [μX_of_eval_f_ne_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_ne_zero R S hS hSd h hx p

include hS hSd in

theorem range_μ_le_selmerGroupA : (μ (W := W)).range ≤ W.selmerGroupA R S := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero]; exact one_mem _
  | .some x y h =>
    rw [μ₀_some, mem_selmerGroupA_iff]
    exact fun p ↦ W.μX_component_mem_selmerGroupFactor R S hS hSd h.1 p

end


section Step7

variable [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
  [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ]


theorem finite_selmerGroupFactor (hS : S.Finite) (p : W.f.Factors) :
    Finite (W.selmerGroupFactor R S p) :=
  finite_selmerGroup (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X]))
    (HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) 2
    (HeightOneSpectrum.primesAbove_finite R (W.ringOfIntegersFactor R p) hS)


theorem finite_selmerGroupA (hS : S.Finite) : Finite (W.selmerGroupA R S) := by
  have := Polynomial.Factors.finite W.f_ne_zero
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  have : Finite (W.selmerGroupPi R S) := Subgroup.instFinitePi
  exact Subgroup.finite_comap_of_injective
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (W.selmerGroupPi R S)

variable [DecidableEq K]

include R in

theorem finite_index_range_nsmulAddMonoidHom_two :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := by
  rw [finite_index_range_nsmulAddMonoidHom_two_iff]
  have := W.finite_selmerGroupA R (W.badPrimes R) (W.finite_badPrimes R)
  exact ((W.selmerGroupA R (W.badPrimes R) : Set W.M).toFinite.subset
    (W.range_μ_le_selmerGroupA R (W.badPrimes R)
      (fun _ hv ↦ W.isIntegralAt_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_discr_eq_one_of_notMem_badPrimes R hv))).to_subtype

end Step7

end Selmer

end WeierstrassCurve.Affine

end
end M5
section M6


section


namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F}

section Northcott

open Height

variable [AdmissibleAbsValues F] [Northcott (logHeight₁ (K := F))] [DecidableEq F]
  [W.toAffine.IsElliptic]


theorem fg_point (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] [W.IsCharNeTwoNF]
    [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.mwHeight := by
    rw [Point.mwHeight_eq_logHeight P]
    positivity
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (W.finite_index_range_nsmulAddMonoidHom_two R) H₂ hC


theorem fg_point_of_variableChange (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (C : VariableChange F) [(C • W).IsCharNeTwoNF]
    [(p : (C • W).toAffine.f.Factors) →
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor R p))]
    [(p : (C • W).toAffine.f.Factors) →
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have := fg_point (W := (C • W).toAffine) R
  exact AddGroup.fg_of_surjective (f := (Point.equivVariableChange W C).toAddMonoidHom)
    (Point.equivVariableChange W C).surjective

end Northcott

section NumberField

open _root_.NumberField

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F}
  [W.toAffine.IsElliptic]


theorem fg_point_of_numberField : IsAddFG W.Point := by
  have := invertibleOfNonzero (two_ne_zero (α := F))
  obtain ⟨C, hC⟩ := exists_variableChange_isCharNeTwoNF (W := W)
  have (p : (C • W).toAffine.f.Factors) :
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)) :=
    _root_.NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : Polynomial F))
  have (p : (C • W).toAffine.f.Factors) :
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    _root_.NumberField.fg_units_integralClosure F (AdjoinRoot (p : Polynomial F))
  exact fg_point_of_variableChange (𝓞 F) C

end NumberField

end WeierstrassCurve.Affine

end
end M6


/-- /solve#5 rank-1 lane: SORRY-FREE Mordell-Weil over Q (lefttosolve proof by @nijv, Stoll port),
ported into the arena BSD environment. -/
theorem mordell_weil_Q (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Module.Finite ℤ E.Point :=
  Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField



/-! /solve#6 step 2 (/thinkbigger): GAP B lower half, FULLY: finrank ℤ E5(ℚ) ≥ 1 for y² = x³ − 25x.
Doubling engine (2-adic) + Mathlib's group law + pigeonhole + sorry-free Mordell-Weil. -/
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem v2_four' : padicValRat 2 (4 : ℚ) = 2 := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, h2]; norm_num

theorem dbl_v2' (n x y : ℚ) (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (hv : padicValRat 2 x < 0) :
    padicValRat 2 (((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x) = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  set v := padicValRat 2 x
  have hid : ((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x = (x ^ 2 + n ^ 2) ^ 2 / (4 * y ^ 2) := by
    field_simp
    rw [h]; ring
  rw [hid]
  have hA : padicValRat 2 (x ^ 2) = 2 * v := by rw [padicValRat.pow]; push_cast; rfl
  have hB : padicValRat 2 (n ^ 2) = 0 := by rw [padicValRat.pow, hn]; norm_num
  have hAB0 : x ^ 2 + n ^ 2 ≠ 0 := by positivity
  have hAB : padicValRat 2 (x ^ 2 + n ^ 2) = 2 * v :=
    (padicValRat.add_eq_of_lt hAB0 (pow_ne_zero 2 hx0) (pow_ne_zero 2 hn0) (by rw [hA, hB]; linarith)).trans hA
  have hC : padicValRat 2 (x ^ 3) = 3 * v := by rw [padicValRat.pow]; push_cast; rfl
  have hD : padicValRat 2 (-(n ^ 2 * x)) = v := by
    rw [padicValRat.neg, padicValRat.mul (pow_ne_zero 2 hn0) hx0, hB, zero_add]
  have hy2 : padicValRat 2 (y ^ 2) = 3 * v := by
    rw [h, sub_eq_add_neg]
    have hne : x ^ 3 + -(n ^ 2 * x) ≠ 0 := by rw [← sub_eq_add_neg, ← h]; exact pow_ne_zero 2 hy
    exact (padicValRat.add_eq_of_lt hne (pow_ne_zero 3 hx0) (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hn0) hx0))
      (by rw [hC, hD]; linarith)).trans hC
  rw [padicValRat.div (pow_ne_zero 2 hAB0) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)),
    padicValRat.pow, hAB, padicValRat.mul (by norm_num) (pow_ne_zero 2 hy), v2_four', hy2]
  push_cast; ring

namespace E5R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -25, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -25, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := by unfold E; infer_instance

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 5 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E] at he
  linear_combination he

theorem v2_five : padicValRat 2 (5 : ℚ) = 0 := by
  rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 5 by norm_num)]

theorem slope_E (x y : ℚ) (hny : y ≠ E.negY x y) :
    E.slope x x y y = (3 * x ^ 2 - 5 ^ 2) / (2 * y) := by
  rw [Affine.slope_of_Y_ne rfl hny]
  simp only [E, Affine.negY]
  congr 1 <;> ring

theorem addX_E (x y : ℚ) (hny : y ≠ E.negY x y) :
    E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 5 ^ 2) / (2 * y)) ^ 2 - 2 * x := by
  rw [Affine.addX, slope_E x y hny]
  simp only [E]
  ring

/-- the 2-adic doubling step inside Mathlib's group law. -/
theorem dbl_step (x y : ℚ) (h : E.Nonsingular x y) (hv : padicValRat 2 x < 0) :
    ∃ (x' y' : ℚ) (h' : E.Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have he := eqn h
  have hy : y ≠ 0 := by
    rintro rfl
    have h3 : padicValRat 2 (x ^ 3) = padicValRat 2 (5 ^ 2 * x) := by
      have : x ^ 3 = 5 ^ 2 * x := by linear_combination -he
      rw [this]
    rw [padicValRat.pow, padicValRat.mul (by norm_num) hx0, padicValRat.pow, v2_five] at h3
    push_cast at h3; linarith
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  have hd := Point.add_self_of_Y_ne (h₁ := h) hny
  refine ⟨_, _, _, hd, ?_⟩
  rw [addX_E x y hny]
  exact dbl_v2' 5 x y (by norm_num) v2_five hy he hv

theorem P_ns : E.Nonsingular (-4) 6 := by
  rw [Affine.nonsingular_iff]
  refine ⟨by rw [Affine.equation_iff]; norm_num [E], ?_⟩
  left; norm_num [E]

/-- the base point P = (-4, 6). -/
noncomputable def P : E.Point := Point.some (-4) 6 P_ns

theorem v2_base : padicValRat 2 (1681 / 144 : ℚ) = -4 := by
  have h1681 : padicValRat 2 (1681 : ℚ) = 0 := by
    rw [show (1681 : ℚ) = ((1681 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 1681 by norm_num)]
  have h9 : padicValRat 2 (9 : ℚ) = 0 := by
    rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 9 by norm_num)]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (144 : ℚ) = 2 ^ 4 * 9 by norm_num, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h1681, h9, h2]
  norm_num

theorem chain (k : ℕ) : ∃ (x y : ℚ) (h : E.Nonsingular x y),
    (2 ^ (k + 1)) • P = Point.some x y h ∧ padicValRat 2 x = -4 - 2 * k := by
  induction k with
  | zero =>
    have hny : (6 : ℚ) ≠ E.negY (-4) 6 := by simp only [E, Affine.negY]; norm_num
    have hd := Point.add_self_of_Y_ne (h₁ := P_ns) hny
    refine ⟨_, _, _, by rw [pow_one, two_nsmul]; exact hd, ?_⟩
    rw [addX_E _ _ hny]
    norm_num
    exact v2_base
  | succ k ih =>
    obtain ⟨x, y, h, hk, hv⟩ := ih
    obtain ⟨x', y', h', hd, hv'⟩ := dbl_step x y h (by rw [hv]; push_cast; linarith)
    refine ⟨x', y', h', ?_, ?_⟩
    · rw [pow_succ, mul_nsmul, two_nsmul, hk, hd]
    · rw [hv', hv]; push_cast; ring

theorem not_torsion : ¬ IsOfFinAddOrder P := by
  intro hfin
  set N := addOrderOf P
  have hN : 0 < N := hfin.addOrderOf_pos
  -- pigeonhole on k ↦ 2^(k+1) mod N over k ∈ range (N+1)
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := Finset.range N) (f := fun k => 2 ^ (k + 1) % N)
    (by simp) (fun k _ => by simp [Nat.mod_lt _ hN])
  have hpt : (2 ^ (a + 1)) • P = (2 ^ (b + 1)) • P := by
    rw [← mod_addOrderOf_nsmul, ← mod_addOrderOf_nsmul (n := 2 ^ (b + 1))]
    exact congrArg (· • P) heq
  obtain ⟨xa, ya, ha', hka, hva⟩ := chain a
  obtain ⟨xb, yb, hb', hkb, hvb⟩ := chain b
  rw [hka, hkb] at hpt
  simp only [Point.some.injEq] at hpt
  rw [hpt.1] at hva
  rw [hva] at hvb
  have : (a : ℤ) = b := by linarith
  exact hab (by exact_mod_cast this)

/-- **GAP B, LOWER HALF: rank of y² = x³ − 25x is at least 1.** -/
theorem rank_pos : 1 ≤ Module.finrank ℤ E.Point := by
  haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
  by_contra h0
  push_neg at h0
  have h00 : Module.finrank ℤ E.Point = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h00
  obtain ⟨a, ha, haP⟩ := h00 P
  apply not_torsion
  exact (isOfFinAddOrder_iff_zsmul_eq_zero).2 ⟨a, ha, haP⟩

end E5R



/-! /solve#6 step 2: THE CLOSE for E_5, re-fired on the new lower bound. OPEN at exactly two gaps. -/
theorem weakBSD_of_order_eq_rank' (E : WeierstrassCurve.Affine ℚ) (r : ℕ)
    (hL : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = r)
    (hr : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨L, hc, ha, ho⟩ := hL
  refine ⟨L, hc, ?_⟩
  rw [ha.meromorphicOrderAt_eq, ho, hr]
  simp

/-- GAP B (remaining half): 2-descent along y² = x³ − 25x → y² = x³ + 100x gives rank ≤ 1. -/
theorem E5_rank_le_one : Module.finrank ℤ E5R.E.Point ≤ 1 := by
  sorry

/-- rank exactly one: lower half CLEAN (E5R.rank_pos), upper half = E5_rank_le_one. -/
theorem E5_rank_one' : Module.finrank ℤ E5R.E.Point = 1 :=
  le_antisymm E5_rank_le_one E5R.rank_pos

/-- GAP A (analytic lane). -/
theorem E5_analytic_order_one' :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E5R.E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = (1 : ℕ) := by
  sorry

/-- **THE CLOSE: weak BSD for y² = x³ − 25x (rank 1)** — OPEN exactly at GAP A and E5_rank_le_one. -/
theorem E5_weakBSD' : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E :=
  weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one' E5_rank_one'



/-! /solve#6 step 3 (/jspace): GAP B (rank ≤ 1) split into its two real pieces, each a general statement;
E5_rank_le_one is PROVED from them. -/

/-- (B1, general group theory) For a finitely generated abelian group, 2^rank · |M[2]| ≤ |M/2M|. -/
theorem two_pow_finrank_mul_card_le (M : Type*) [AddCommGroup M] [Module.Finite ℤ M]
    (T2 : Finset M) (hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0) :
    2 ^ Module.finrank ℤ M * T2.card ≤ Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
  sorry

/-- E5 has full rational 2-torsion: O, (0,0), (5,0), (-5,0). -/
theorem E5_two_torsion_card : ∃ T2 : Finset E5R.E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
  classical
  have hO : E5R.E.Nonsingular 0 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [E5R.E], ?_⟩
    left; norm_num [E5R.E]
  have h5 : E5R.E.Nonsingular 5 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [E5R.E], ?_⟩
    left; norm_num [E5R.E]
  have hm5 : E5R.E.Nonsingular (-5) 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [E5R.E], ?_⟩
    left; norm_num [E5R.E]
  have two_tors : ∀ (x : ℚ) (h : E5R.E.Nonsingular x 0), (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x 0 h) = 0 := by
    intro x h
    rw [two_zsmul]
    have hneg : -(WeierstrassCurve.Affine.Point.some x 0 h : E5R.E.Point) = WeierstrassCurve.Affine.Point.some x 0 h := by
      rw [WeierstrassCurve.Affine.Point.neg_some]; congr 1; simp [E5R.E, WeierstrassCurve.Affine.negY]
    nth_rewrite 2 [← hneg]
    exact add_neg_cancel _
  refine ⟨{0, .some 0 0 hO, .some 5 0 h5, .some (-5) 0 hm5}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals (try simp [WeierstrassCurve.Affine.Point.some.injEq])
    all_goals (try norm_num)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact zsmul_zero 2
    · exact two_tors 0 hO
    · exact two_tors 5 h5
    · exact two_tors (-5) hm5

/-- (B2, the 2-descent) |E5(ℚ)/2E5(ℚ)| ≤ 8. -/
theorem E5_descent_bound : Nat.card (E5R.E.Point ⧸ (zsmulAddGroupHom (α := E5R.E.Point) 2).range) ≤ 8 := by
  sorry

/-- **GAP B upper half, PROVED from B1 + B2 + the 2-torsion**: rank(E5) ≤ 1. -/
theorem E5_rank_le_one_of_parts : Module.finrank ℤ E5R.E.Point ≤ 1 := by
  haveI : Module.Finite ℤ E5R.E.Point := mordell_weil_Q E5R.E
  obtain ⟨T2, hc, ht⟩ := E5_two_torsion_card
  have h1 := two_pow_finrank_mul_card_le E5R.E.Point T2 ht
  rw [hc] at h1
  have h2 := h1.trans E5_descent_bound
  by_contra hr
  push_neg at hr
  have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E5R.E.Point := Nat.pow_le_pow_right (by norm_num) hr
  omega

/-- THE CLOSE (rank part now reduced to B1 + B2): rank(E5) = 1. -/
theorem E5_rank_one'' : Module.finrank ℤ E5R.E.Point = 1 :=
  le_antisymm E5_rank_le_one_of_parts E5R.rank_pos

theorem E5_weakBSD'' : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E :=
  weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one' E5_rank_one''



/-! /solve#6 step 8: THE HALVING LEMMA ON E5's POINTS (kernel direction of the 2-descent, B2):
if x = r1², x − 5 = r2², x + 5 = r3² then (r1², r1 r2 r3) is TWICE a rational point. -/
namespace E5R
open WeierstrassCurve WeierstrassCurve.Affine

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 5) (h3 : r3 ^ 2 = r1 ^ 2 + 5)
    (hns : E.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
  have h12 : r1 + r2 ≠ 0 := by
    intro h; have : r2 = -r1 := by linarith
    rw [this] at h2; nlinarith
  have h13 : r1 + r3 ≠ 0 := by
    intro h; have : r3 = -r1 := by linarith
    rw [this] at h3; nlinarith
  have h23 : r2 + r3 ≠ 0 := by
    intro h; have : r3 = -r2 := by linarith
    rw [this] at h3; nlinarith
  set xQ := r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3 with hxQ
  set yQ := (r1 + r2) * (r1 + r3) * (r2 + r3) with hyQdef
  have hyQ : yQ ≠ 0 := mul_ne_zero (mul_ne_zero h12 h13) h23
  -- Q on the curve: yQ² = xQ³ − 25 xQ
  have hcurve : yQ ^ 2 = xQ ^ 3 - 25 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 5)) * h2 + (xQ * (xQ - 5) + xQ * (r2 ^ 2 - (r1 ^ 2 - 5))) * h3
  have heq : E.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E]; linear_combination hcurve
  have hQ : E.Nonsingular xQ yQ := (E.equation_iff_nonsingular).1 heq
  -- the tangent slope at Q is r1 + r2 + r3
  have hslope : (3 * xQ ^ 2 - 25) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 5) * h2 + (-2 * xQ + 5 - (r2 ^ 2 - (r1 ^ 2 - 5))) * h3
  have hny : yQ ≠ E.negY xQ yQ := by
    simp only [E, Affine.negY]; intro h; apply hyQ; linarith
  refine ⟨Point.some xQ yQ hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hny]
  have hl : E.slope xQ xQ yQ yQ = r1 + r2 + r3 := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    rw [div_eq_iff (by intro h; apply hyQ; linarith)]
    linear_combination hslope
  congr 1
  · rw [Affine.addX, hl]; simp only [E, hxQ]
    first | linear_combination h2 + h3 | linear_combination -h2 - h3
  · rw [Affine.addY, Affine.negAddY, Affine.addX, hl]; simp only [E, Affine.negY, hxQ, hyQdef]
    first | linear_combination (-(r1 + r2 + r3)) * h2 + (-(r1 + r2 + r3)) * h3 | linear_combination (r1 + r2 + r3) * h2 + (r1 + r2 + r3) * h3

/-- B2 kernel direction: x, x−5, x+5 squares ⇒ P ∈ 2E. -/
theorem halve (x y : ℚ) (h : E.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 5) (hr3 : r3 ^ 2 = x + 5) :
    ∃ Q : E.Point, Q + Q = Point.some x y h := by
  have he := eqn h
  have hy2 : y ^ 2 = (r1 * r2 * r3) ^ 2 := by rw [he]; rw [mul_pow, mul_pow, hr1, hr2, hr3]; ring
  have hsq : y = r1 * r2 * r3 ∨ y = -(r1 * r2 * r3) := sq_eq_sq_iff_eq_or_eq_neg.1 hy2
  subst hr1
  rcases hsq with hy | hy
  · subst hy
    exact halve_core r1 r2 r3 (by rw [hr2]) (by rw [hr3]) h
  · have hy' : y = (-r1) * r2 * r3 := by rw [hy]; ring
    subst hy'
    have := halve_core (-r1) r2 r3 (by rw [hr2]; ring) (by rw [hr3]; ring) (by simpa using h)
    simpa using this

end E5R

/-! /solve#6 step 9 (/jspace): the 2-descent map is multiplicative along chords — VIETA, no case algebra.
For P1, P2 on y² = x³ − n²x (x1 ≠ x2) with chord slope λ and intercept ν, the third x-coordinate
x3 = λ² − x1 − x2 satisfies x1·x2·x3 = ν² and (x1−n)(x2−n)(x3−n) = (λn+ν)² — both SQUARES. -/

theorem chord_vieta (n x1 y1 x2 y2 : ℚ) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2) :
    let l := (y1 - y2) / (x1 - x2)
    let ν := y1 - l * x1
    let x3 := l ^ 2 - x1 - x2
    x1 * x2 * x3 = ν ^ 2 ∧ (x1 - n) * (x2 - n) * (x3 - n) = (l * n + ν) ^ 2 := by
  intro l ν x3
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  -- key: y2 = l*x2 + ν as well
  have hy2 : y2 = l * x2 + ν := by simp only [ν, l]; field_simp; ring
  -- the cubic minus the line square has roots x1, x2, x3
  have key : ∀ t : ℚ, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 = (t - x1) * (t - x2) * (t - x3) := by
    intro t
    -- compare coefficients: degree-2 coefficient gives x3; the rest from h1, h2
    have e1 : x1 ^ 3 - n ^ 2 * x1 - (l * x1 + ν) ^ 2 = 0 := by
      have : l * x1 + ν = y1 := by simp only [ν]; ring
      rw [this, ← h1]; ring
    have e2 : x2 ^ 3 - n ^ 2 * x2 - (l * x2 + ν) ^ 2 = 0 := by rw [← hy2, ← h2]; ring
    -- the polynomial P(t) - (t-x1)(t-x2)(t-x3) is of degree ≤ 1 (cubic and quadratic terms cancel)
    -- and vanishes at x1, x2 with x1 ≠ x2, hence identically
    have lin : ∀ t, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 - (t - x1) * (t - x2) * (t - x3) =
        (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * t + (-(ν ^ 2) + x1 * x2 * x3) := by
      intro t; simp only [x3]; ring
    have hA := lin x1
    have hB := lin x2
    rw [e1] at hA; rw [e2] at hB
    simp only [sub_self, mul_zero, zero_mul, sub_zero] at hA hB
    have hc : -(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0 := by
      have := hA.symm.trans hB
      have h' : (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
        linear_combination this
      rcases mul_eq_zero.mp h' with h | h
      · exact h
      · exact absurd h hd
    have hc0 : -(ν ^ 2) + x1 * x2 * x3 = 0 := by rw [hc, zero_mul, zero_add] at hA; linarith
    have := lin t
    rw [hc, hc0, zero_mul, zero_add] at this
    linarith
  constructor
  · have := key 0; ring_nf at this ⊢; linarith
  · have := key n; ring_nf at this ⊢; linarith



/-! /solve#6 step 9 (/jspace) shot: chord_vieta LIFTED to Mathlib points on E5 - the 2-descent map
δ(P) = (x, x-5) mod squares is multiplicative on every generic chord P1 + P2 (x1 ≠ x2). -/
namespace E5R
open WeierstrassCurve WeierstrassCurve.Affine

theorem chord_delta (x1 y1 x2 y2 : ℚ) (h1 : E.Nonsingular x1 y1) (h2 : E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x1 y1 h1 + Point.some x2 y2 h2 = Point.some x3 y3 h3 ∧
      (∃ s : ℚ, x1 * x2 * x3 = s ^ 2) ∧ (∃ t : ℚ, (x1 - 5) * (x2 - 5) * (x3 - 5) = t ^ 2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E.negY x2 y2) := fun h => hx h.1
  refine ⟨_, _, _, Point.add_some hxy, ?_⟩
  have hl : E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E.addX x1 x2 (E.slope x1 x2 y1 y2) =
      ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 5 x1 y1 x2 y2 hx (eqn h1) (eqn h2)
  exact ⟨⟨_, A⟩, ⟨_, B⟩⟩

end E5R

/-! /solve#6 step 6: B2's engine, PROVED in general: any descent homomorphism with kernel 2G and image in a
finite set S bounds |G/2G| ≤ |S|. E5's B2 is then exactly the existence of δ with |S| = 8. -/

theorem card_quot_two_le_of_descent {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (δ : G →+ H) (hker : δ.ker = (zsmulAddGroupHom (α := G) 2).range)
    (S : Finset H) (himg : ∀ g, δ g ∈ S) :
    Nat.card (G ⧸ (zsmulAddGroupHom (α := G) 2).range) ≤ S.card := by
  classical
  rw [← hker]
  -- G / ker δ ≃ range δ ⊆ S
  have e := QuotientAddGroup.quotientKerEquivRange δ
  rw [Nat.card_congr e.toEquiv]
  have hsub : (δ.range : Set H) ⊆ (S : Set H) := by
    rintro _ ⟨g, rfl⟩; exact himg g
  calc Nat.card δ.range = Nat.card (δ.range : Set H) := rfl
    _ ≤ Nat.card (S : Set H) := Nat.card_mono (S.finite_toSet) hsub
    _ = S.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]



/- /solve#6 step 9 shot AT THE CLOSE: B2 = E5_descent_bound, proved from the descent engine; the one
honest sorry is the precise remaining gap - the descent map δ (kernel 2E, image in 8 classes). -/

/-- GAP B2-core: the 2-descent map of E5. Pieces already CLEAN toward it: halve (ker ⊆ 2E direction),
chord_delta (multiplicative on generic chords). -/
theorem E5_descent_map : ∃ (H : Type) (_ : AddCommGroup H) (δ : E5R.E.Point →+ H),
    δ.ker = (zsmulAddGroupHom (α := E5R.E.Point) 2).range ∧
    ∃ S : Finset H, S.card = 8 ∧ ∀ g, δ g ∈ S := by
  sorry

theorem E5_descent_bound' :
    Nat.card (E5R.E.Point ⧸ (zsmulAddGroupHom (α := E5R.E.Point) 2).range) ≤ 8 := by
  obtain ⟨H, _, δ, hker, S, hS, himg⟩ := E5_descent_map
  exact hS ▸ card_quot_two_le_of_descent δ hker S himg



/- /solve#6 step 10 (/thinkbigger) shot at GAP B2, the converse kernel direction: 2E ⊆ ker δ.
Doubling any E5 point with y ≠ 0 lands on x3 with x3, x3 - 5, x3 + 5 ALL rational squares. -/
namespace E5R
open WeierstrassCurve WeierstrassCurve.Affine

theorem double_squares (x y : ℚ) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 25) / (2 * y)) ^ 2 ∧
      x3 - 5 = ((x ^ 2 - 10 * x - 25) / (2 * y)) ^ 2 ∧
      x3 + 5 = ((x ^ 2 + 10 * x - 25) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E.slope x x y y = (3 * x ^ 2 - 25) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    congr 1 <;> ring
  have hX : E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 25) / (2 * y)) ^ 2 - 2 * x := by
    rw [Affine.addX, hl]; simp [E]; ring
  rw [hX]
  have h2y : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  have gen : ∀ a b c : ℚ, a ^ 2 - 8 * x * y ^ 2 + 4 * c * y ^ 2 = b ^ 2 →
      (a / (2 * y)) ^ 2 - 2 * x + c = (b / (2 * y)) ^ 2 := by
    intro a b c hab
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 h2y)]
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    linear_combination hab
  refine ⟨?_, ?_, ?_⟩
  · have := gen (3 * x ^ 2 - 25) (x ^ 2 + 25) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 25) (x ^ 2 - 10 * x - 25) (-5)
      (by linear_combination (-(8 * x + 20)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 25) (x ^ 2 + 10 * x - 25) 5
      (by linear_combination (-(8 * x - 20)) * he)
    linear_combination this

end E5R



/- /solve#6 step 10 shot AT THE CLOSE (GAP B2 itself): E5_descent_bound from ONE sharper open core -
δ with kernel exactly 2E whose values are among 8 named classes f 0..f 7. Proved around the core. -/

/-- GAP B2-core (sharpened): pieces CLEAN toward it - halve (ker ⊆ 2E), double_squares (2E ⊆ ker,
y ≠ 0), chord_delta (δ multiplicative on generic chords). -/
theorem E5_descent_core : ∃ (H : Type) (_ : AddCommGroup H) (δ : E5R.E.Point →+ H) (f : Fin 8 → H),
    δ.ker = (zsmulAddGroupHom (α := E5R.E.Point) 2).range ∧ ∀ g, ∃ i, δ g = f i := by
  sorry

theorem E5_descent_bound_close :
    Nat.card (E5R.E.Point ⧸ (zsmulAddGroupHom (α := E5R.E.Point) 2).range) ≤ 8 := by
  classical
  obtain ⟨H, _, δ, f, hker, himg⟩ := E5_descent_core
  have hS : ∀ g, δ g ∈ Finset.univ.image f := by
    intro g; obtain ⟨i, hi⟩ := himg g; exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩
  calc _ ≤ (Finset.univ.image f).card := card_quot_two_le_of_descent δ hker _ hS
    _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
    _ = 8 := by simp


namespace B1
/-! /solve#6 step 4 (/thinkbigger): B1 — for every finitely generated abelian group M and every set T2 of
2-torsion elements, 2^rank(M) · |T2| ≤ |M / 2M|. Structure theorem + surjection + finite-group count. -/

theorem card_quot_two_eq_card_ker (N : Type*) [AddCommGroup N] [Finite N] :
    Nat.card (N ⧸ (zsmulAddGroupHom (α := N) 2).range) =
      Nat.card (zsmulAddGroupHom (α := N) 2).ker := by
  set f := zsmulAddGroupHom (α := N) 2
  have h1 : Nat.card N = Nat.card f.ker * Nat.card f.range := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker).trans (mul_comm _ _)
  have h2 : Nat.card N = Nat.card (N ⧸ f.range) * Nat.card f.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [h1] at h2
  exact (Nat.eq_of_mul_eq_mul_right hpos h2).symm

/-- the general bound, stated for an explicit decomposition M ≃ (Fin n →₀ ℤ) × N with N finite. -/
theorem two_pow_mul_card_le_of_equiv (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Finite N] (n : ℕ)
    (φ : M ≃+ (Fin n →₀ ℤ) × N) (T2 : Finset M) (hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0) :
    2 ^ n * T2.card ≤ Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
  classical
  set fN := zsmulAddGroupHom (α := N) 2
  -- target: (Fin n → ZMod 2) × (N ⧸ 2N)
  let red : (Fin n →₀ ℤ) →+ (Fin n → ZMod 2) :=
    { toFun := fun f i => (f i : ZMod 2), map_zero' := by ext; simp, map_add' := by intros; ext; simp }
  let g : M →+ (Fin n → ZMod 2) × (N ⧸ fN.range) :=
    AddMonoidHom.prod (red.comp ((AddMonoidHom.fst _ _).comp φ.toAddMonoidHom))
      ((QuotientAddGroup.mk' fN.range).comp ((AddMonoidHom.snd _ _).comp φ.toAddMonoidHom))
  have hkill : (zsmulAddGroupHom (α := M) 2).range ≤ g.ker := by
    rintro _ ⟨m, rfl⟩
    rw [AddMonoidHom.mem_ker, zsmulAddGroupHom_apply, map_zsmul]
    generalize g m = z
    obtain ⟨v, q⟩ := z
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      refine Prod.ext ?_ ?_
      · funext i
        simp [two_zsmul, CharTwo.add_self_eq_zero]
        try exact Or.inl (by decide)
      · show (2 : ℤ) • (QuotientAddGroup.mk y : N ⧸ fN.range) = 0
        rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨y, rfl⟩
  let gbar := QuotientAddGroup.lift _ g hkill
  have hsurj : Function.Surjective gbar := by
    rintro ⟨v, q⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective fN.range q
    let f0 : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun i => ((v i).val : ℤ))
    refine ⟨QuotientAddGroup.mk (φ.symm (f0, y)), ?_⟩
    simp only [gbar, QuotientAddGroup.lift_mk, g, AddMonoidHom.prod_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    ext i
    · simp [red, f0]
    · rfl
  have hcard1 : Nat.card ((Fin n → ZMod 2) × (N ⧸ fN.range)) ≤
      Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
    haveI : Finite (N ⧸ fN.range) := inferInstance
    haveI : Finite ((Fin n → ZMod 2) × (N ⧸ fN.range)) := inferInstance
    by_cases hfin : Finite (M ⧸ (zsmulAddGroupHom (α := M) 2).range)
    · exact Nat.card_le_card_of_surjective _ hsurj
    · exfalso
      apply hfin
      -- the quotient injects into the finite target
      refine Finite.of_injective gbar ?_
      rw [injective_iff_map_eq_zero]
      intro q hq
      induction q using QuotientAddGroup.induction_on with
      | H m =>
        rw [QuotientAddGroup.eq_zero_iff]
        have hg : g m = 0 := hq
        have hf : ∀ i, ((φ m).1 i : ZMod 2) = 0 := fun i => by
          have := congrArg (fun z => z.1 i) hg; simpa [g, red] using this
        have hy : (QuotientAddGroup.mk (φ m).2 : N ⧸ fN.range) = 0 := by
          have := congrArg Prod.snd hg; simpa [g] using this
        rw [QuotientAddGroup.eq_zero_iff] at hy
        obtain ⟨y', hy'⟩ := hy
        have hdiv : ∀ i, 2 ∣ (φ m).1 i := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (hf i)
        let f' : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun i => (φ m).1 i / 2)
        refine ⟨φ.symm (f', y'), ?_⟩
        apply φ.injective
        simp only [zsmulAddGroupHom_apply, map_zsmul, AddEquiv.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · ext i
          simp [f']
          exact Int.mul_ediv_cancel' (hdiv i)
        · simpa [fN] using hy'
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
    card_quot_two_eq_card_ker] at hcard1
  -- T2 injects into N[2]
  have hinj : T2.card ≤ Nat.card fN.ker := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun t => ⟨(φ t.1).2, ?_⟩) ?_
    · rw [AddMonoidHom.mem_ker]; simp only [fN, zsmulAddGroupHom_apply]
      have := congrArg Prod.snd (congrArg φ (hT2 t.1 t.2))
      simpa [map_zsmul] using this
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      simp only [Subtype.mk.injEq] at h
      apply Subtype.ext
      apply φ.injective
      have hf : ∀ s ∈ T2, (2 : ℤ) • (φ s).1 = 0 := fun s hs => by
        have := congrArg Prod.fst (congrArg φ (hT2 s hs)); simpa [map_zsmul] using this
      have h1 : (φ t).1 = 0 := by
        have := hf t ht; ext i; have := congrArg (· i) this; simp at this; omega
      have h2 : (φ t').1 = 0 := by
        have := hf t' ht'; ext i; have := congrArg (· i) this; simp at this; omega
      exact Prod.ext (h1.trans h2.symm) h
  calc 2 ^ n * T2.card ≤ 2 ^ n * Nat.card fN.ker := Nat.mul_le_mul_left _ hinj
    _ ≤ _ := hcard1



/-- **B1 (general)**: every finitely generated abelian group M and set T2 of 2-torsion elements satisfy
2^rank(M) · |T2| ≤ |M / 2M|. -/
theorem two_pow_finrank_mul_card_le (M : Type) [AddCommGroup M] [Module.Finite ℤ M]
    (T2 : Finset M) (hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0) :
    2 ^ Module.finrank ℤ M * T2.card ≤ Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
  obtain ⟨n, ι, hι, p, hp, e, ⟨φ⟩⟩ := Module.equiv_free_prod_directSum ℤ M
  set N := DirectSum ι fun i => ℤ ⧸ ℤ ∙ p i ^ e i
  haveI : ∀ i, Finite (ℤ ⧸ ℤ ∙ p i ^ e i) := fun i => by
    have hne : p i ^ e i ≠ 0 := pow_ne_zero _ (hp i).ne_zero
    haveI : NeZero (p i ^ e i).natAbs := ⟨Int.natAbs_ne_zero.mpr hne⟩
    exact Finite.of_equiv _ (Int.quotientSpanEquivZMod (p i ^ e i)).toEquiv.symm
  haveI : Finite N := Finite.of_equiv _ (DirectSum.linearEquivFunOnFintype ℤ ι _).toEquiv.symm
  have hN : Module.rank ℤ N = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    refine ⟨(Nat.card N : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
    rw [natCast_zsmul]; exact card_nsmul_eq_zero'
  have hrank : Module.finrank ℤ M = n := by
    set K := LinearMap.ker (LinearMap.fst ℤ (Fin n →₀ ℤ) N)
    have hK : Module.rank ℤ K = 0 := by
      refine (rank_eq_zero_iff (R := ℤ) (M := K)).mpr ?_
      rintro ⟨⟨a, b⟩, hab⟩
      have ha : a = 0 := hab
      subst ha
      refine ⟨(Nat.card N : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
      apply Subtype.ext
      simp only [SetLike.val_smul, Submodule.coe_zero, Prod.smul_mk, smul_zero, Prod.mk_eq_zero, true_and]
      rw [natCast_zsmul]; exact card_nsmul_eq_zero'
    have hq := rank_quotient_add_rank_of_isDomain K
    rw [hK, add_zero,
      ((LinearMap.fst ℤ (Fin n →₀ ℤ) N).quotKerEquivOfSurjective LinearMap.fst_surjective).rank_eq,
      rank_finsupp_self] at hq
    rw [Module.finrank, φ.rank_eq, ← hq]
    simp
  rw [hrank]
  exact two_pow_mul_card_le_of_equiv M N n φ.toAddEquiv T2 hT2



end B1

/- /solve#6 step 10 shot AT THE FROZEN CLOSE: WeakBSD for E5, routed through the PROVED B1 (B1.*, no stub),
the PROVED descent engine and rank_pos. Exactly two honest sorries remain under it:
GAP A = E5_analytic_order_one' (L side, third session) and GAP B2 = E5_descent_core. -/

theorem E5_rank_le_one_close : Module.finrank ℤ E5R.E.Point ≤ 1 := by
  haveI : Module.Finite ℤ E5R.E.Point := mordell_weil_Q E5R.E
  obtain ⟨T2, hc, ht⟩ := E5_two_torsion_card
  have h1 := B1.two_pow_finrank_mul_card_le E5R.E.Point T2 ht
  rw [hc] at h1
  have h2 := h1.trans E5_descent_bound_close
  by_contra hr
  push_neg at hr
  have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E5R.E.Point := Nat.pow_le_pow_right (by norm_num) hr
  omega

theorem E5_weakBSD_close : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E :=
  weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one'
    (le_antisymm E5_rank_le_one_close E5R.rank_pos)



/- /solve#6 step 11 shot AT GAP B2 ITSELF: E5_descent_core with δ BUILT (the real 2-descent map into
(ℚˣ/ℚˣ²)², torsion values filled in) and the 8 classes NAMED (generated by δ(0,0), δ(5,0), δ(-4,6)).
Three honest sorries remain, each the precise sub-gap. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E5R.E.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-25) else sq x, if x = 5 then sq 50 else sq (x - 5))

-- GAP B2.1: δ is a homomorphism (generic chords: chord_delta CLEAN; doubling: double_squares CLEAN).
/-- GAP B2.1a (the square-class step): x1 x2 x3 and (x1-5)(x2-5)(x3-5) squares ⇒ δ adds. -/
theorem δ_chord_classes (x1 y1 x2 y2 x3 y3 : ℚ) (h1 : E5R.E.Nonsingular x1 y1)
    (h2 : E5R.E.Nonsingular x2 y2) (h3 : E5R.E.Nonsingular x3 y3)
    (hs : ∃ s : ℚ, x1 * x2 * x3 = s ^ 2) (ht : ∃ t : ℚ, (x1 - 5) * (x2 - 5) * (x3 - 5) = t ^ 2) :
    δfun (.some x3 y3 h3) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  sorry

theorem δ_add (P Q : E5R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + Q) = δfun 0 + δfun Q
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (_ + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases hx : x1 = x2
  · -- GAP B2.1b: doubling (double_squares CLEAN) and inverse pairs P + (-P) = 0
    sorry
  · obtain ⟨x3, y3, h3, hsum, hs, ht⟩ := E5R.chord_delta x1 y1 x2 y2 h1 h2 hx
    rw [hsum]
    exact δ_chord_classes x1 y1 x2 y2 x3 y3 h1 h2 h3 hs ht

noncomputable def δ : E5R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add

/-- GAP B2.2: ker δ = 2E (⊇: double_squares CLEAN; ⊆: halve CLEAN, plus torsion bookkeeping). -/
theorem δ_ker : δ.ker = (zsmulAddGroupHom (α := E5R.E.Point) 2).range := by
  sorry

noncomputable def f (i : Fin 8) : Q2 × Q2 :=
  (i.val % 2) • (sq (-1), sq (-5)) + (i.val / 2 % 2) • (sq 5, sq 2) + (i.val / 4) • (sq (-1), sq (-1))

/-- GAP B2.3: the image lies in the 8 named classes (sign cut: congruent_sign_obstruction CLEAN;
2-adic and 5-adic cuts open). -/
theorem δ_image (g : E5R.E.Point) : ∃ i, δ g = f i := by
  sorry

end E5D

theorem E5_descent_core_built : ∃ (H : Type) (_ : AddCommGroup H) (δ : E5R.E.Point →+ H) (f : Fin 8 → H),
    δ.ker = (zsmulAddGroupHom (α := E5R.E.Point) 2).range ∧ ∀ g, ∃ i, δ g = f i :=
  ⟨_, inferInstance, E5D.δ, E5D.f, E5D.δ_ker, E5D.δ_image⟩



/- /solve#6 step 13 kbk r1: GAP B2.1a attacked - square-class arithmetic of δ (generic case). -/
namespace E5D

theorem sq_mul (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq (a * b) = sq a + sq b := by
  unfold sq
  rw [dif_neg (mul_ne_zero ha hb), dif_neg ha, dif_neg hb, ← ofMul_mul, ← QuotientGroup.mk_mul]
  congr 2
  ext; simp

theorem sq_pow_two (s : ℚ) (hs : s ≠ 0) : sq (s ^ 2) = 0 := by
  unfold sq
  rw [dif_neg (pow_ne_zero 2 hs)]
  show Additive.ofMul _ = Additive.ofMul 1
  congr 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 s hs, by ext; simp⟩

theorem sq_self_add (a : ℚ) (ha : a ≠ 0) : sq a + sq a = 0 := by
  rw [← sq_mul a a ha ha, ← pow_two]; exact sq_pow_two a ha

/-- the generic chord step of δ in one coordinate: abc = s² ⇒ [c] = [a] + [b]. -/
theorem sq_chord (a b c s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a * b * c = s ^ 2) :
    sq c = sq a + sq b := by
  have hs : s ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
    rcases h with (h | h) | h <;> contradiction
  have h0 : sq a + sq b + sq c = 0 := by
    rw [← sq_mul a b ha hb, ← sq_mul (a * b) c (mul_ne_zero ha hb) hc, h]
    exact sq_pow_two s hs
  have hab := sq_self_add a ha
  have hbb := sq_self_add b hb
  have hsum : sq a + sq b + (sq a + sq b) = 0 := by
    calc sq a + sq b + (sq a + sq b) = (sq a + sq a) + (sq b + sq b) := by abel
      _ = 0 := by rw [hab, hbb, add_zero]
  calc sq c = -(sq a + sq b) := eq_neg_of_add_eq_zero_right h0
    _ = sq a + sq b := neg_eq_of_add_eq_zero_right hsum

end E5D



/- /solve#6 step 14 shot at GAP B2.1a: δ_chord_classes PROVED on every chord avoiding x ∈ {0, 5};
the single honest sorry left is the torsion-touching chords. -/
namespace E5D

theorem δ_chord_classes' (x1 y1 x2 y2 x3 y3 : ℚ) (h1 : E5R.E.Nonsingular x1 y1)
    (h2 : E5R.E.Nonsingular x2 y2) (h3 : E5R.E.Nonsingular x3 y3)
    (hs : ∃ s : ℚ, x1 * x2 * x3 = s ^ 2) (ht : ∃ t : ℚ, (x1 - 5) * (x2 - 5) * (x3 - 5) = t ^ 2) :
    δfun (.some x3 y3 h3) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hg : x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x1 ≠ 5 ∧ x2 ≠ 5 ∧ x3 ≠ 5
  · obtain ⟨a1, a2, a3, b1, b2, b3⟩ := hg
    obtain ⟨s, hs⟩ := hs
    obtain ⟨t, ht⟩ := ht
    simp only [δfun, if_neg a1, if_neg a2, if_neg a3, if_neg b1, if_neg b2, if_neg b3, Prod.mk_add_mk]
    exact Prod.ext (sq_chord _ _ _ s a1 a2 a3 hs)
      (sq_chord _ _ _ t (sub_ne_zero.2 b1) (sub_ne_zero.2 b2) (sub_ne_zero.2 b3) ht)
  · -- GAP B2.1a-torsion: a chord through x ∈ {0, 5} (uses the -25 / 50 substitutes)
    sorry

end E5D



/- /solve#6 step 15 (/jspace) shot at GAP B2.1b: δ on the EQUAL-x case - doubling and inverse pairs. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine

theorem five_not_square (r : ℚ) : r ^ 2 ≠ 5 := by
  intro h
  have : IsSquare (5 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  first
  | (rw [Rat.isSquare_iff]; decide)
  | (rw [Rat.isSquare_iff]; norm_num)
  | (intro hs
     have hirr := Nat.prime_five.irrational_sqrt
     obtain ⟨q, hq⟩ := hs
     apply hirr
     refine ⟨|q|, ?_⟩
     rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
     congr 1
     have : ((5 : ℚ) : ℝ) = ((q * q : ℚ) : ℝ) := by rw [hq]
     push_cast at this ⊢; rw [this]; ring)
  | sorry

theorem δ_self (x y : ℚ) (h : E5R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx5 : x ≠ 5) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx5, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx5))

/-- doubling: δ(2P) = 0 = δP + δP (generic x). -/
theorem δ_double (x y : ℚ) (h : E5R.E.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx5 : x ≠ 5) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx5]
  obtain ⟨x3, y3, h3, hsum, e0, e5, -⟩ := E5R.double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n5 : x3 ≠ 5 := by
    intro h5; rw [e0] at h5; exact five_not_square _ h5
  have n5' : x3 - 5 ≠ 0 := sub_ne_zero.2 n5
  simp only [δfun, if_neg n0, if_neg n5]
  have z0 : (x ^ 2 + 25) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z5 : (x ^ 2 - 10 * x - 25) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e5; simp at e5; exact n5' e5
  rw [e5, e0, sq_pow_two _ z0, sq_pow_two _ z5]; rfl

/-- inverse pair: δ(P + (-P)) = δ 0 = 0 = δP + δ(-P) (generic x). -/
theorem δ_neg_pair (x y : ℚ) (h : E5R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx5 : x ≠ 5) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx5, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx5))).symm

end E5D




/- /solve#6 step 16 (/thinkbigger) shot at GAP B2.1: δ_add WIRED for every pair of affine points with
x ∉ {0, 5} - chords, doubling, inverse pairs. Honest sorries left: y = 0 doubling (2-torsion), and the
chord third point landing on x ∈ {0, 5} (inside δ_chord_classes'). -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_affine (x1 y1 x2 y2 : ℚ) (h1 : E5R.E.Nonsingular x1 y1) (h2 : E5R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a5 : x1 ≠ 5) (b0 : x2 ≠ 0) (b5 : x2 ≠ 5) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E5R.eqn h1
    have e2 := E5R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E5R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a5).symm
      · exact δ_double x1 y2 h1 hy0 a0 a5
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E5R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E5R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a5
  · obtain ⟨x3, y3, h3, hsum, hs, ht⟩ := E5R.chord_delta x1 y1 x2 y2 h1 h2 hx
    rw [hsum]
    exact δ_chord_classes' x1 y1 x2 y2 x3 y3 h1 h2 h3 hs ht

end E5D



/- /solve#6 step 17 (/jspace) shot at the last δ_add sorry (chord third point = (0,0)):
the class identity δ(0,0) = δ(P1) + δ(P2) when x1·x2 = -25 (Vieta through the origin). -/
namespace E5D

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha5 : a ≠ 5) (hb5 : b ≠ 5)
    (hab : a * b = -25) (ht : (a - 5) * (b - 5) * (-5) = t ^ 2) :
    ((sq (-25), sq (-5)) : Q2 × Q2) = (sq a, sq (a - 5)) + (sq b, sq (b - 5)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-25) 25 ha hb (by norm_num) ?_) ?_
  · show a * b * (-25) = 25 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha5) (sub_ne_zero.2 hb5) (by norm_num) ht

end E5D



/- /solve#6 step 19 kbk r1: the (5,0) chord class identity (twin of δ_origin_classes):
(x1-5)(x2-5) = 50 (n_chord_vieta, n = 5) ⇒ δ(5,0) = (sq 5, sq 50) = δP1 + δP2. -/
namespace E5D

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha5 : a ≠ 5) (hb5 : b ≠ 5)
    (hab : (a - 5) * (b - 5) = 50) (hs : a * b * 5 = s ^ 2) :
    ((sq 5, sq 50) : Q2 × Q2) = (sq a, sq (a - 5)) + (sq b, sq (b - 5)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 5 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 50 50 (sub_ne_zero.2 ha5) (sub_ne_zero.2 hb5) (by norm_num)
    (by rw [hab]; norm_num)

end E5D



/- /solve#6 step 19 GENERAL shot at GAP B2.1 for EVERY congruent curve y² = x³ − n²x over ℚ:
the 2-descent map x ↦ ([x], [x − n]) is additive on every generic chord. -/
namespace E5D

theorem congruent_delta_chord (n x1 y1 x2 y2 : ℚ) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (a0 : x1 ≠ 0) (b0 : x2 ≠ 0) (an : x1 ≠ n) (bn : x2 ≠ n)
    (c0 : ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 ≠ 0)
    (cn : ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 ≠ n) :
    ((sq (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2),
      sq (((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 - n)) : Q2 × Q2) =
      (sq x1, sq (x1 - n)) + (sq x2, sq (x2 - n)) := by
  obtain ⟨A, B⟩ := chord_vieta n x1 y1 x2 y2 hx h1 h2
  rw [Prod.mk_add_mk]
  exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
    (sq_chord _ _ _ _ (sub_ne_zero.2 an) (sub_ne_zero.2 bn) (sub_ne_zero.2 cn) B)

end E5D



/- /solve#6 step 19 shot AT THE FROZEN CLOSE with every piece banked this step in the build:
WeakBSD for E5 = GAP A (E5_analytic_order_one') + GAP B2 (E5D.δ_add / δ_ker / δ_image torsion cases).
B1, Mordell-Weil, rank_pos, the descent engine, chord/doubling/inverse cases of δ are kernel-proved. -/
theorem E5_weakBSD_final : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E := by
  have hrank : Module.finrank ℤ E5R.E.Point = 1 := by
    apply le_antisymm _ E5R.rank_pos
    haveI : Module.Finite ℤ E5R.E.Point := mordell_weil_Q E5R.E
    obtain ⟨T2, hc, ht⟩ := E5_two_torsion_card
    have h1 := B1.two_pow_finrank_mul_card_le E5R.E.Point T2 ht
    rw [hc] at h1
    have h2 := h1.trans E5_descent_bound_close
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E5R.E.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  exact weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one' hrank



/- /solve#6 step 19 GENERAL CLOSE: weak BSD for ANY elliptic curve over ℚ from (analytic order 1) +
(a non-torsion point gives rank ≥ 1) + (four 2-torsion points) + (2-descent bound |E/2E| ≤ 8).
E5 is the instance; the two inputs it still owes are GAP A and GAP B2. -/
theorem weakBSD_rank_one_of_descent (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hL : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = 1) (hpos : 1 ≤ Module.finrank ℤ E.Point)
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hdesc : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 8) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hrank : Module.finrank ℤ E.Point = 1 := by
    apply le_antisymm _ hpos
    haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
    have h1 := B1.two_pow_finrank_mul_card_le E.Point T2 ht
    rw [hT] at h1
    have h2 := h1.trans hdesc
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  exact weakBSD_of_order_eq_rank' E 1 hL hrank

/-! /solve#6 step 17 GENERAL shot at GAP B2.1a-torsion (every congruent curve, every field): a line through
the 2-torsion point (0,0) meets y² = x³ − n²x again at x1, x2 with x1·x2 = −n² - the Vieta step that,
with δ_origin_classes (CLEAN), closes the origin-chord case of δ_add. -/

theorem origin_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * x2 = y2 * x1) : x1 * x2 = -n ^ 2 := by
  set l := y1 / x1 with hl
  have hy1 : y1 = l * x1 := by rw [hl]; field_simp
  have hy2 : y2 = l * x2 := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hx1]; linear_combination -hcol
  have q1 : x1 ^ 2 - l ^ 2 * x1 - n ^ 2 = 0 := by
    have : x1 * (x1 ^ 2 - l ^ 2 * x1 - n ^ 2) = 0 := by rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx1
    · exact h
  have q2 : x2 ^ 2 - l ^ 2 * x2 - n ^ 2 = 0 := by
    have : x2 * (x2 ^ 2 - l ^ 2 * x2 - n ^ 2) = 0 := by rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx2
    · exact h
  have hsum : l ^ 2 = x1 + x2 := by
    have : (x1 - x2) * (x1 + x2 - l ^ 2) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination -h
  rw [hsum] at q1
  linear_combination -q1

/-! /solve#6 step 18 GENERAL shot at GAP B2.1a-torsion, the (n,0) twin: a line through (n,0) meets
y² = x³ − n²x again at x1, x2 with (x1 − n)(x2 − n) = 2n² (every congruent curve, every field). -/

theorem n_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ n) (hx2 : x2 ≠ n)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * (x2 - n) = y2 * (x1 - n)) : (x1 - n) * (x2 - n) = 2 * n ^ 2 := by
  have d1 : x1 - n ≠ 0 := sub_ne_zero.2 hx1
  have d2 : x2 - n ≠ 0 := sub_ne_zero.2 hx2
  set l := y1 / (x1 - n) with hl
  have hy1 : y1 = l * (x1 - n) := by rw [hl]; field_simp
  have hy2 : y2 = l * (x2 - n) := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff d1]; linear_combination -hcol
  have q1 : (x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2 = 0 := by
    have : (x1 - n) * ((x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2) = 0 := by
      rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d1
    · exact h
  have q2 : (x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2 = 0 := by
    have : (x2 - n) * ((x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2) = 0 := by
      rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d2
    · exact h
  have hsum : 3 * n - l ^ 2 = -((x1 - n) + (x2 - n)) := by
    have : (x1 - x2) * ((x1 - n) + (x2 - n) + (3 * n - l ^ 2)) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination h
  rw [hsum] at q1
  linear_combination -q1



/- /solve#6 step 19 r2: δ_add CLOSED for every pair of affine points with x ∉ {0, 5}, INCLUDING chords
whose third point is the 2-torsion point (0,0) or (5,0). No sorry. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δfun_some (x y : ℚ) (h : E5R.E.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-25) else sq x, if x = 5 then sq 50 else sq (x - 5)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E5R.E.Nonsingular x1 y1) (h2 : E5R.E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a5 : x1 ≠ 5) (b0 : x2 ≠ 0) (b5 : x2 ≠ 5) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E5R.E.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E5R.E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E5R.E.addX x1 x2 (E5R.E.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E5R.E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 5 x1 y1 x2 y2 hx (E5R.eqn h1) (E5R.eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a5, if_neg b0, if_neg b5, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c5 : x3 ≠ 5 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c5]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 5 x1 y1 x2 y2 hx a0 b0 (E5R.eqn h1) (E5R.eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 5 + (y1 - l * x1)) a0 b0 a5 b5 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c5 : x3 = 5
    · rw [if_neg c0, if_pos c5, c5]
      rw [c5] at A B
      have hν : l * 5 + (y1 - l * x1) = 0 := by
        have : (l * 5 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 5) = y2 * (x1 - 5) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 5 x1 y1 x2 y2 hx a5 b5 (E5R.eqn h1) (E5R.eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a5 b5 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c5]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a5) (sub_ne_zero.2 b5) (sub_ne_zero.2 c5) B)

end E5D



/- /solve#6 step 21 (/winner) push: δ_add with the 2-torsion point T0 = (0,0) as a summand
(P generic, y ≠ 0): P + T0 = (-25/x, ·) and δ(P + T0) = δP + δT0. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_origin (x y : ℚ) (h : E5R.E.Nonsingular x y) (h0 : E5R.E.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a5 : x ≠ 5) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := E5R.eqn h
  have am5 : x ≠ -5 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E5R.E.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E5R.E.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E5R.E.addX x 0 (E5R.E.slope x 0 y 0) = -25 / x := by
    rw [Affine.addX, hl]; simp [E5R.E]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-25 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c5 : (-25 / x : ℚ) ≠ 5 := by
    intro hc; apply am5; field_simp at hc; linarith
  have c5' : (-25 / x : ℚ) - 5 ≠ 0 := sub_ne_zero.2 c5
  rw [if_neg c0, if_neg c5, if_neg a0, if_neg a5, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 5),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-25) _ 25 a0 (by norm_num) c0 ?_) ?_
  · show x * (-25) * (-25 / x) = 25 ^ 2
    field_simp
  · show sq (-25 / x - 5) = sq (x - 5) + sq (0 - 5)
    rw [show (0 : ℚ) - 5 = -5 by norm_num]
    refine sq_chord (x - 5) (-5) _ (5 * y / x) (sub_ne_zero.2 a5) (by norm_num) c5' ?_
    field_simp
    linear_combination (-5) * he

end E5D

/-! COWBOY R1 (GAP B2.3, δ_image core): on y² = x³ − n²x with x = m/e in lowest terms, the cleared
equation Y² = e·m·(m−ne)·(m+ne) forces e to be a perfect square (every congruent curve). -/

theorem den_is_square (m e n Y : ℤ) (he : 0 < e) (hco : IsCoprime e m)
    (h : Y ^ 2 = e * (m * (m - n * e) * (m + n * e))) : ∃ a : ℤ, e = a ^ 2 := by
  have c1 : IsCoprime e (m - n * e) := by
    rw [show m - n * e = m + e * (-n) by ring]; exact hco.add_mul_left_right (-n)
  have c2 : IsCoprime e (m + n * e) := by
    rw [show m + n * e = m + e * n by ring]; exact hco.add_mul_left_right n
  have hc : IsCoprime e (m * (m - n * e) * (m + n * e)) := (hco.mul_right c1).mul_right c2
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h.symm
  · exact ⟨a, ha⟩
  · exfalso
    have : -a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
    omega

/-! COWBOY R3 (GAP B2.3, δ_image second coordinate): the generic square-class engine, and its use for
x − n: if (m−ne)·(m(m+ne)) = W², m, e coprime, then m − ne = ± g·s² with g ∣ 2n². -/

theorem square_class_of_mul (u V W K : ℤ) (hu : u ≠ 0) (h : W ^ 2 = u * V)
    (hdiv : ∀ g : ℤ, g ∣ u → g ∣ V → g ∣ K) :
    ∃ g s : ℤ, g ∣ K ∧ (u = g * s ^ 2 ∨ u = -(g * s ^ 2)) := by
  have hpos : 0 < Int.gcd u V := Int.gcd_pos_of_ne_zero_left V hu
  obtain ⟨g, m1, R1, hg, hgcd, hm1, hR1⟩ := Int.exists_gcd_one' hpos
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hgu : (g : ℤ) ∣ u := ⟨m1, by rw [hm1]; ring⟩
  have hgV : (g : ℤ) ∣ V := ⟨R1, by rw [hR1]; ring⟩
  have hgK := hdiv g hgu hgV
  have hW : W ^ 2 = (g : ℤ) ^ 2 * (m1 * R1) := by rw [h, hm1, hR1]; ring
  have hgW : (g : ℤ) ∣ W := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨m1 * R1, hW⟩
  obtain ⟨w, hw⟩ := hgW
  have hmR : m1 * R1 = w ^ 2 := by
    have : (g : ℤ) ^ 2 * (m1 * R1) = (g : ℤ) ^ 2 * w ^ 2 := by rw [← hW, hw]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) this
  obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hgcd hmR
  · exact ⟨g, s, hgK, Or.inl (by rw [hm1, hs]; ring)⟩
  · exact ⟨g, s, hgK, Or.inr (by rw [hm1, hs]; ring)⟩

theorem second_class (m n e W : ℤ) (hu : m - n * e ≠ 0) (hco : IsCoprime m e)
    (h : W ^ 2 = (m - n * e) * (m * (m + n * e))) :
    ∃ g s : ℤ, g ∣ 2 * n ^ 2 ∧ (m - n * e = g * s ^ 2 ∨ m - n * e = -(g * s ^ 2)) := by
  refine square_class_of_mul _ _ W _ hu h ?_
  intro g h1 h2
  have hce : IsCoprime (m - n * e) e := by
    rw [show m - n * e = m + (-n) * e by ring]
    exact (IsCoprime.add_mul_right_left_iff).2 hco
  have hge : IsCoprime g e := by
    obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
  have hd : g ∣ 2 * n ^ 2 * e ^ 2 := by
    have : 2 * n ^ 2 * e ^ 2 = m * (m + n * e) - (m - n * e) * (m + 2 * n * e) := by ring
    rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
  exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right hd

/-! COWBOY R4 (GAP B2.3, the cut that makes |image| ≤ 15): the conic u² − 2v² = 5 has NO rational
point (5-adic descent: 2 is not a square mod 5). Kills the class (1, 2) of the 2-descent of E5. -/

theorem mod5_key : ∀ a b : ZMod 5, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem no_int_sol : ∀ (k : ℕ) (U V W : ℤ), W.natAbs = k → U ^ 2 - 2 * V ^ 2 = 5 * W ^ 2 → W = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W hk h
    by_contra hW
    have hz : ((U : ZMod 5)) ^ 2 = 2 * ((V : ZMod 5)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 5)) h
      push_cast at this
      have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
      simp only [Int.cast_ofNat] at h5
      rw [show ((5 : ZMod 5)) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this
    obtain ⟨hU, hV⟩ := mod5_key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = 5 * (U1 ^ 2 - 2 * V1 ^ 2) := by
      have h' : (5 : ℤ) * W ^ 2 = 5 * (5 * (U1 ^ 2 - 2 * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have h5W : (5 : ℤ) ∣ W := by
      have : (5 : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := h5W
    have h3 : U1 ^ 2 - 2 * V1 ^ 2 = 5 * W1 ^ 2 := by
      have h' : (5 : ℤ) * (U1 ^ 2 - 2 * V1 ^ 2) = 5 * (5 * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    have hlt : W1.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have : W1.natAbs ≠ 0 := by
        intro h0; apply hW; rw [Int.natAbs_eq_zero.1 h0]; ring
      simp; omega
    have := ih _ hlt U1 V1 W1 rfl h3
    apply hW; rw [this]; ring

theorem no_rat_conic (u v : ℚ) : u ^ 2 - 2 * v ^ 2 ≠ 5 := by
  intro h
  set d : ℤ := (u.den : ℤ) * v.den with hd
  have hd0 : (d : ℚ) ≠ 0 := by rw [hd]; push_cast; exact mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)
  have hu : u * d = (u.num * v.den : ℤ) := by
    rw [hd]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hv : v * d = (v.num * u.den : ℤ) := by
    rw [hd]; push_cast; rw [mul_comm (u.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have key : ((u.num * v.den : ℤ) : ℚ) ^ 2 - 2 * ((v.num * u.den : ℤ) : ℚ) ^ 2 = 5 * (d : ℚ) ^ 2 := by
    rw [← hu, ← hv]; linear_combination (d : ℚ) ^ 2 * h
  have keyZ : (u.num * v.den) ^ 2 - 2 * (v.num * u.den) ^ 2 = 5 * d ^ 2 := by exact_mod_cast key
  have := no_int_sol _ _ _ d rfl keyZ
  exact hd0 (by rw [this]; simp)



/- COWBOY R5 (GAP B2.3 on E5 itself): every affine point with y ≠ 0 has x = g·r² with g ∣ 25 and
x − 5 = g'·r'² with g' ∣ 50 (num/den clearing + den_is_square + square_class_of_mul). -/
namespace E5Img

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 25 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 5 * x.den) * (x.num + 5 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 25 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 5 * x.den) * (x.num + 5 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 5 * x.den) * (x.num + 5 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem first_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 25 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 5 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - 5 * e) * (m + 5 * e))) Z 25 hm0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 5 * e) * (m + 5 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 25 * e ^ 2 := by
        have : 25 * e ^ 2 = m * m - (m - 5 * e) * (m + 5 * e) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 m) h3
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hm0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp

theorem second_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 50 ∧ ∃ r : ℚ, r ≠ 0 ∧ x - 5 = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 5 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  have hu0 : m - 5 * e ≠ 0 := by
    intro h0
    have hx5 : x = 5 := by
      rw [hxe]; have : (m : ℚ) = 5 * e := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    apply hy; have : y ^ 2 = 0 := by rw [h, hx5]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul (m - 5 * e) (e * (m * (m + 5 * e))) Z 50 hu0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 5 * e) e := by
        rw [show m - 5 * e = m + (-5) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 5 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 50 * e ^ 2 := by
        have : 50 * e ^ 2 = m * (m + 5 * e) - (m - 5 * e) * (m + 10 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hu0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hx5e : x - 5 = ((m - 5 * e : ℤ) : ℚ) / e := by
    rw [hxe]; push_cast; field_simp
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx5e, h', hea]; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx5e, h', hea]; push_cast; field_simp

end E5Img



/- COWBOY R6: δ_IMAGE - every δ(P) lies in an explicit 15-element set S (sign cut + the conic cut). -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

theorem sq25 : sq (25 : ℚ) = sq 1 := by
  rw [show (25 : ℚ) = 1 * 5 ^ 2 by norm_num, sq_scale 1 5 one_ne_zero (by norm_num)]
theorem sqm25 : sq (-25 : ℚ) = sq (-1) := by
  rw [show (-25 : ℚ) = -1 * 5 ^ 2 by norm_num, sq_scale (-1) 5 (by norm_num) (by norm_num)]
theorem sq50 : sq (50 : ℚ) = sq 2 := by
  rw [show (50 : ℚ) = 2 * 5 ^ 2 by norm_num, sq_scale 2 5 (by norm_num) (by norm_num)]
theorem sqm50 : sq (-50 : ℚ) = sq (-2) := by
  rw [show (-50 : ℚ) = -2 * 5 ^ 2 by norm_num, sq_scale (-2) 5 (by norm_num) (by norm_num)]

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 1, sq 5), (sq 1, sq 10), (sq 5, sq 1), (sq 5, sq 2), (sq 5, sq 5), (sq 5, sq 10),
   (sq (-1), sq (-1)), (sq (-1), sq (-2)), (sq (-1), sq (-5)), (sq (-1), sq (-10)),
   (sq (-5), sq (-1)), (sq (-5), sq (-2)), (sq (-5), sq (-5)), (sq (-5), sq (-10))].toFinset

theorem S_card : S.card ≤ 15 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

theorem div25 (g : ℤ) (hg : g ∣ 25) : g = 1 ∨ g = -1 ∨ g = 5 ∨ g = -5 ∨ g = 25 ∨ g = -25 := by
  have hb : g.natAbs ≤ 25 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -25 ≤ g := by omega
  have h2 : g ≤ 25 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

theorem div50 (g : ℤ) (hg : g ∣ 50) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 ∨ g = 5 ∨ g = -5 ∨ g = 10 ∨
    g = -10 ∨ g = 25 ∨ g = -25 ∨ g = 50 ∨ g = -50 := by
  have hb : g.natAbs ≤ 50 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -50 ≤ g := by omega
  have h2 : g ≤ 50 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 4000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 5)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx5 : x ≠ 5 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hprod : 0 ≤ x * (x - 5) * (x + 5) := by nlinarith [sq_nonneg y]
  have hA : 0 < x → 0 < x - 5 := by
    intro hx; by_contra hc; push_neg at hc
    have : x - 5 < 0 := lt_of_le_of_ne hc (sub_ne_zero.2 hx5)
    have h1 : x * (x - 5) < 0 := mul_neg_of_pos_of_neg hx this
    have h2 : x * (x - 5) * (x + 5) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  have hB : 0 < x - 5 → 0 < x := by intro h; linarith
  obtain ⟨g1, hg1, r1, hr1, hx1⟩ := E5Img.first_coord x y he hy
  obtain ⟨g2, hg2, r2, hr2, hx2⟩ := E5Img.second_coord x y he hy
  have p1 : 0 < r1 ^ 2 := by positivity
  have p2 : 0 < r2 ^ 2 := by positivity
  have g10 : (g1 : ℚ) ≠ 0 := by
    have : g1 ≠ 0 := by rintro rfl; norm_num at hg1
    exact_mod_cast this
  have g20 : (g2 : ℚ) ≠ 0 := by
    have : g2 ≠ 0 := by rintro rfl; norm_num at hg2
    exact_mod_cast this
  rw [hx2, hx1, sq_scale _ _ g10 hr1, sq_scale _ _ g20 hr2]
  rcases div25 g1 hg1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases div50 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  push_cast at hx1 hx2 ⊢ <;>
  first
  | (simp only [sq25, sqm25, sq50, sqm50, S]; simp; done)
  | (exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith)
  | (exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith)
  | (exfalso; exact no_rat_conic r1 r2 (by linarith))
  | (exfalso; exact no_rat_conic (5 * r1) r2 (by linarith))
  | (exfalso; exact no_rat_conic r1 (5 * r2) (by linarith))
  | (exfalso; exact no_rat_conic (5 * r1) (5 * r2) (by linarith))

end E5D



/- COWBOY R7: GAP B2 CLOSED - δ is a homomorphism on ALL of E5(ℚ), ker δ = 2E, image ⊆ S (15),
hence |E5/2E5| ≤ 15, rank ≤ 1, rank = 1. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem G_two (w : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) : w * w = 1 := by
  induction w using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, by simp [pow_two]⟩

theorem Q2_two (z : Q2) : z + z = 0 := G_two (Additive.toMul z)

theorem Q2P_two (z : Q2 × Q2) : z + z = 0 := Prod.ext (Q2_two _) (Q2_two _)

theorem sq_zero_imp (q : ℚ) (hq : q ≠ 0) (h : sq q = 0) : ∃ r : ℚ, r ≠ 0 ∧ q = r ^ 2 := by
  unfold sq at h
  rw [dif_neg hq] at h
  have h1 : (QuotientGroup.mk (Units.mk0 q hq) : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) = 1 := h
  rw [QuotientGroup.eq_one_iff] at h1
  obtain ⟨u, hu⟩ := h1
  refine ⟨(u : ℚ), u.ne_zero, ?_⟩
  have := congrArg Units.val hu
  simp at this
  rw [← this]

theorem sq_neg_ne (q : ℚ) (hq : q < 0) : sq q ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp q hq.ne h
  nlinarith [sq_nonneg r]

theorem sq_five_ne : sq (5 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 5 (by norm_num) h
  exact five_not_square r hr.symm

/-- the product rule on explicit nonzero numerals -/
theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E5R.E.negY x 0 = 0 := by simp [E5R.E, Affine.negY]

/-- addition of two points with y = 0 and different x: the third 2-torsion point (x3 = -x1-x2). -/
theorem add_tors (x1 x2 : ℚ) (h1 : E5R.E.Nonsingular x1 0) (h2 : E5R.E.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-25) else sq (-x1 - x2),
       if -x1 - x2 = 5 then sq 50 else sq (-x1 - x2 - 5)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E5R.E.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E5R.E.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E5R.E.addX x1 x2 (E5R.E.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E5R.E]
  rw [hX]

end E5D


/- COWBOY R8: δ is a homomorphism on all of E5(ℚ); ker = 2E; image ⊆ S; GAP B2 CLOSED. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E5R.E.Nonsingular x 0) : x = 0 ∨ x = 5 ∨ x = -5 := by
  have he := E5R.eqn h
  have : x * (x - 5) * (x + 5) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x05 (x y : ℚ) (h : E5R.E.Nonsingular x y) (hx : x = 0 ∨ x = 5) : y = 0 := by
  have he := E5R.eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E5R.E.Nonsingular x1 y1) (h2 : E5R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a5 : x1 ≠ 5) (b0 : x2 ≠ 0) (b5 : x2 ≠ 5) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E5R.eqn h1
    have e2 := E5R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E5R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a5).symm
      · exact δ_double x1 y2 h1 hy0 a0 a5
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E5R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E5R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a5
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a5 b0 b5

theorem δ_add_P_T5 (x y : ℚ) (h : E5R.E.Nonsingular x y) (h5 : E5R.E.Nonsingular 5 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a5 : x ≠ 5) :
    δfun (.some x y h + .some 5 0 h5) = δfun (.some x y h) + δfun (.some 5 0 h5) := by
  have he := E5R.eqn h
  have am5 : x ≠ -5 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d5 : x - 5 ≠ 0 := sub_ne_zero.2 a5
  have p5 : x + 5 ≠ 0 := by intro h'; apply am5; linarith
  have hxy : ¬(x = 5 ∧ y = E5R.E.negY 5 0) := fun h' => a5 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E5R.E.slope x 5 y 0 = (y - 0) / (x - 5) := Affine.slope_of_X_ne a5
  have hX : E5R.E.addX x 5 (E5R.E.slope x 5 y 0) = 5 * (x + 5) / (x - 5) := by
    rw [Affine.addX, hl]; simp [E5R.E]
    rw [div_pow, eq_div_iff d5]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 5) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 5)) * he
  rw [hX]
  have c0 : 5 * (x + 5) / (x - 5) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p5) d5
  have c5' : 5 * (x + 5) / (x - 5) - 5 = 50 / (x - 5) := by field_simp; ring
  have c5 : 5 * (x + 5) / (x - 5) ≠ 5 := by
    intro hc; have : 50 / (x - 5) = 0 := by rw [← c5', hc]; ring
    exact (div_ne_zero (by norm_num) d5) this
  rw [if_neg c0, if_neg c5, if_neg a0, if_neg a5, if_neg (by norm_num : (5 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c5']
  refine Prod.ext (sq_chord x 5 _ (5 * y / (x - 5)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 5) 50 _ 50 d5 (by norm_num) (div_ne_zero (by norm_num) d5) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-25 * (x - 5)) * he
    | linear_combination (-25) * he
  · field_simp

theorem δ_add_T0 (P : E5R.E.Point) (h0 : E5R.E.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x05 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx5 : x = 5
  · subst hx5
    have := y_of_x05 5 y h (Or.inr rfl); subst this
    rw [add_tors 5 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-5) = sq 5 + sq (-25)
      rw [sqm 5 (-25) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-5) _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-10) = sq 50 + sq (-5)
      rw [sqm 50 (-5) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-10) _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm5 : x = -5 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx5 | exact h'
    subst hm5
    rw [add_tors (-5) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq 5 = sq (-5) + sq (-25)
      rw [sqm (-5) (-25) (by norm_num) (by norm_num)]
      exact (sq_eq_of 5 _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 50 = sq (-10) + sq (-5)
      rw [sqm (-10) (-5) (by norm_num) (by norm_num)]
      exact (sq_eq_of 50 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx5

theorem δ_add_T5 (P : E5R.E.Point) (h5 : E5R.E.Nonsingular 5 0) :
    δfun (P + .some 5 0 h5) = δfun P + δfun (.some 5 0 h5) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x05 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 5 h h5 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-5) = sq (-25) + sq 5
      rw [sqm (-25) 5 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-5) _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-10) = sq (-5) + sq 50
      rw [sqm (-5) 50 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-10) _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx5 : x = 5
  · subst hx5
    have := y_of_x05 5 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 5).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm5 : x = -5 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx5 | exact h'
    subst hm5
    rw [add_tors (-5) 5 h h5 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-25) = sq (-5) + sq 5
      rw [sqm (-5) 5 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-25) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-5) = sq (-10) + sq 50
      rw [sqm (-10) 50 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-5) _ 10 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T5 x y h h5 hy hx0 hx5

theorem δ_add_all (P Q : E5R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x05 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b5 : x2 = 5
  · subst b5; have := y_of_x05 5 y2 h2 (Or.inr rfl); subst this; exact δ_add_T5 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x05 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a5 : x1 = 5
  · subst a5; have := y_of_x05 5 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T5, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a5 b0 b5

noncomputable def δh : E5R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E5R.E.Point) 2).range := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hP
    change δfun P = 0 at hP
    rcases P with _ | @⟨x, y, h⟩
    · exact ⟨0, by rw [zsmulAddGroupHom_apply, zsmul_zero]; rfl⟩
    rw [δfun_some] at hP
    have h1 := congrArg Prod.fst hP
    have h2 := congrArg Prod.snd hP
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    by_cases hx0 : x = 0
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-25) (by norm_num))
    by_cases hx5 : x = 5
    · rw [if_neg hx0, hx5] at h1; exact absurd h1 sq_five_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx5] at h2
    by_cases hy : y = 0
    · subst hy
      have hm5 : x = -5 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx5 | exact h'
      rw [hm5] at h1; exact absurd h1 (sq_neg_ne (-5) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 5) (sub_ne_zero.2 hx5) h2
    have he := E5R.eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 5 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := E5R.halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E5R.E.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]; norm_num; rw [sqm25]; simp [S]
  by_cases hx5 : x = 5
  · rw [if_neg hx0, if_pos hx5, hx5, sq50]; simp [S]
  rw [if_neg hx0, if_neg hx5]
  by_cases hy : y = 0
  · subst hy
    have hm5 : x = -5 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx5 | exact h'
    rw [hm5]; norm_num; simp [S]
  exact image_generic x y (by have := E5R.eqn h; linear_combination this) hy

end E5D

/-- GAP B2 CLOSED: |E5(ℚ)/2E5(ℚ)| ≤ 15. -/
theorem E5_descent_bound15 :
    Nat.card (E5R.E.Point ⧸ (zsmulAddGroupHom (α := E5R.E.Point) 2).range) ≤ 15 :=
  (card_quot_two_le_of_descent E5D.δh E5D.δh_ker E5D.S E5D.δh_img).trans E5D.S_card

/-- rank(E5) = 1, sorry-free. -/
theorem E5_rank_one_final : Module.finrank ℤ E5R.E.Point = 1 := by
  apply le_antisymm _ E5R.rank_pos
  haveI : Module.Finite ℤ E5R.E.Point := mordell_weil_Q E5R.E
  obtain ⟨T2, hc, ht⟩ := E5_two_torsion_card
  have h1 := B1.two_pow_finrank_mul_card_le E5R.E.Point T2 ht
  rw [hc] at h1
  have h2 := h1.trans E5_descent_bound15
  by_contra hr
  push_neg at hr
  have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E5R.E.Point := Nat.pow_le_pow_right (by norm_num) hr
  omega

/-- WEAK BSD for E5: the only input left is GAP A (analytic order 1). -/
theorem E5_weakBSD_B2 : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E :=
  weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one' E5_rank_one_final

#print axioms E5_rank_one_final
#print axioms E5_weakBSD_B2
/-! /solve step 5 (/jspace): the CM twist-family kernel assembled into a WeakFEPair of weight 2 (k = 2, eps = 1,
f0 = g0 = 0), and its completed L-function entire. -/
open HurwitzZeta Filter Asymptotics

lemma exp_neg_isBigO_one' {p : ℝ} (hp : 0 < p) :
    (fun x : ℝ => Real.exp (-p * x)) =O[atTop] (fun _ => (1 : ℝ)) :=
  (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))).isBigO_one ℝ

lemma bounded_of_sub_exp {h : ℝ → ℝ} {c p : ℝ} (hp : 0 < p)
    (H : (fun x => h x - c) =O[atTop] fun x => Real.exp (-p * x)) : h =O[atTop] (fun _ => (1 : ℝ)) := by
  have := (H.trans (exp_neg_isBigO_one' hp)).add (isBigO_const_const c one_ne_zero atTop)
  simpa using this

lemma decay_mul {u v : ℝ → ℝ} (hu : u =O[atTop] (fun _ => (1 : ℝ))) {q : ℝ} (hq : 0 < q)
    (hv : v =O[atTop] fun x => Real.exp (-q * x)) (r : ℝ) :
    (fun x => ((u x * v x : ℝ) : ℂ) - 0) =O[atTop] fun x => x ^ r := by
  have huv : (fun x => u x * v x) =O[atTop] fun x => Real.exp (-q * x) := by simpa using hu.mul hv
  have h := huv.trans (isLittleO_exp_neg_mul_rpow_atTop hq r).isBigO
  simp only [sub_zero]
  exact (isBigO_norm_left.mp (by simpa [Complex.norm_real] using h.norm_left))

noncomputable def cmFEPair (a b : UnitAddCircle) : WeakFEPair ℂ where
  f x := ((evenKernel a x * oddKernel b x : ℝ) : ℂ)
  g x := ((cosKernel a x * sinKernel b x : ℝ) : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_evenKernel a).mul (continuousOn_oddKernel b))).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_cosKernel a).mul (continuousOn_sinKernel b))).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    simp only [one_mul]
    rw [evenKernel_functional_equation, oddKernel_functional_equation, one_div_one_div]
    have h1 : (1 / x) ^ ((1 : ℝ) / 2) * (1 / x) ^ ((3 : ℝ) / 2) = (x ^ (2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add (by positivity), Real.div_rpow zero_le_one hx'.le, Real.one_rpow,
        one_div]; norm_num
    have h2 : (0 : ℝ) < (1 / x) ^ ((1 : ℝ) / 2) := by positivity
    have h3 : (0 : ℝ) < (1 / x) ^ ((3 : ℝ) / 2) := by positivity
    have h4 : (0 : ℝ) < x ^ (2 : ℝ) := by positivity
    push_cast
    have : (1 / (1 / x) ^ ((1 : ℝ) / 2) * cosKernel a x) * (1 / (1 / x) ^ ((3 : ℝ) / 2) * sinKernel b x)
        = x ^ (2 : ℝ) * (cosKernel a x * sinKernel b x) := by
      have e : 1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2)) = x ^ (2 : ℝ) := by
        rw [div_mul_div_comm, one_mul, h1, one_div, inv_inv]
      calc _ = (1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2))) * (cosKernel a x * sinKernel b x) := by ring
        _ = _ := by rw [e]
    rw [smul_eq_mul]
    exact_mod_cast this
  hf_top r := by
    obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub a
    obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel b
    exact decay_mul (bounded_of_sub_exp hp hE) hq hO r
  hg_top r := by
    obtain ⟨p, hp, hC⟩ := isBigO_atTop_cosKernel_sub a
    obtain ⟨q, hq, hS⟩ := isBigO_atTop_sinKernel b
    exact decay_mul (bounded_of_sub_exp hp hC) hq hS r

/-- The completed CM L-function of the twist family is entire: no pole anywhere, s = 1 included. -/
theorem cmFEPair_differentiable (a b : UnitAddCircle) (s : ℂ) :
    DifferentiableAt ℂ (cmFEPair a b).Λ s :=
  (cmFEPair a b).differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)

/-- Functional equation of the completed CM L-function: Λ(2 - s) = Λ_symm(s), root number +1. -/
theorem cmFEPair_feq (a b : UnitAddCircle) (s : ℂ) :
    (cmFEPair a b).Λ (2 - s) = (cmFEPair a b).symm.Λ s := by
  have := (cmFEPair a b).functional_equation s
  simpa [cmFEPair] using this
/-! /solve#2 step 10 (/thinkbigger): the PAIR-DOMINATION lemma behind η³ > 0 (no triple product):
for every j and every y ≥ 1/16, (4j+1) e^{-π(4j+1)² y} > (4j+3) e^{-π(4j+3)² y}. -/

lemma exp_pi_half_gt_three : (3 : ℝ) < Real.exp (Real.pi / 2) := by
  have h1 : (3 : ℝ) < 1 + Real.pi / 2 + (Real.pi / 2) ^ 2 / 2 := by nlinarith [Real.pi_gt_three]
  have h2 : 1 + Real.pi / 2 + (Real.pi / 2) ^ 2 / 2 ≤ Real.exp (Real.pi / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    linarith
  linarith

theorem pair_domination (j : ℕ) {y : ℝ} (hy : 1 / 16 ≤ y) :
    ((4 * j + 3 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * j + 3 : ℕ) : ℝ) ^ 2 * y)
      < ((4 * j + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * j + 1 : ℕ) : ℝ) ^ 2 * y) := by
  push_cast
  set a : ℝ := 4 * j + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  -- e^{-π(a+2)² y} = e^{-π a² y} · e^{-4π(a+1) y}
  have hsplit : Real.exp (-Real.pi * (a + 2) ^ 2 * y)
      = Real.exp (-Real.pi * a ^ 2 * y) * Real.exp (-(4 * Real.pi * (a + 1) * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : Real.exp (Real.pi / 2) ≤ Real.exp (4 * Real.pi * (a + 1) * y) := by
    apply Real.exp_le_exp.mpr
    have h2 : (2 : ℝ) ≤ a + 1 := by linarith
    have hp := Real.pi_pos
    have h8 : 1 / 8 ≤ (a + 1) * y := by nlinarith
    have h9 := mul_le_mul_of_nonneg_left h8 (le_of_lt (by positivity : (0 : ℝ) < 4 * Real.pi))
    have e : 4 * Real.pi * (a + 1) * y = 4 * Real.pi * ((a + 1) * y) := by ring
    rw [e]; linarith
  have hratio : (a + 2) * Real.exp (-(4 * Real.pi * (a + 1) * y)) < a := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have h3 := exp_pi_half_gt_three
    have : a + 2 ≤ 3 * a := by linarith
    nlinarith [Real.exp_pos (Real.pi / 2)]
  have hpos := Real.exp_pos (-Real.pi * a ^ 2 * y)
  rw [show (4 * (j : ℝ) + 3) = a + 2 by rw [ha]; ring, hsplit]
  calc (a + 2) * (Real.exp (-Real.pi * a ^ 2 * y) * Real.exp (-(4 * Real.pi * (a + 1) * y)))
      = ((a + 2) * Real.exp (-(4 * Real.pi * (a + 1) * y))) * Real.exp (-Real.pi * a ^ 2 * y) := by ring
    _ < a * Real.exp (-Real.pi * a ^ 2 * y) := mul_lt_mul_of_pos_right hratio hpos
/-! /solve#2 step 12 (/thinkbigger): REAL form of the dual odd kernel at a = 1/4:
sinKernel (1/4) t = Σ_n n·sin(π n / 2)·e^{-π n² t}. -/
open HurwitzZeta

theorem sinKernel_quarter_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (n : ℝ) * Real.sin (Real.pi * n / 2) * Real.exp (-Real.pi * n ^ 2 * t))
      (sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t) := by
  have h := (hasSum_int_sinKernel (1 / 4) ht).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  convert h using 1
  funext n
  have e : 2 * ↑Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) * (n : ℂ) = ((Real.pi * n / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im, Complex.neg_im,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_im]
  ring

/-! /solve#2 step 13 (/kbk rapid r1): sinKernel (1/4) t > 0 for every t ≥ 1/16 (blocks of four = pair_domination). -/
open HurwitzZeta Filter

noncomputable def gq (t : ℝ) (m : ℕ) : ℝ := (m : ℝ) * Real.sin (Real.pi * m / 2) * Real.exp (-Real.pi * (m : ℝ) ^ 2 * t)

lemma sin_quarter (k : ℕ) (r : ℕ) : Real.sin (Real.pi * ((4 * k + r : ℕ) : ℝ) / 2) = Real.sin (Real.pi * r / 2) := by
  have : Real.pi * ((4 * k + r : ℕ) : ℝ) / 2 = Real.pi * r / 2 + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [this, Real.sin_add_int_mul_two_pi]

lemma gq0 (t : ℝ) (k : ℕ) : gq t (4 * k) = 0 := by
  unfold gq
  have : Real.sin (Real.pi * ((4 * k : ℕ) : ℝ) / 2) = 0 := by
    rw [show Real.pi * ((4 * k : ℕ) : ℝ) / 2 = ((2 * k : ℕ) : ℤ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  rw [this]; ring
lemma gq2 (t : ℝ) (k : ℕ) : gq t (4 * k + 2) = 0 := by
  unfold gq; rw [sin_quarter k 2]
  rw [show Real.pi * ((2 : ℕ) : ℝ) / 2 = Real.pi by push_cast; ring, Real.sin_pi]; ring
lemma gq1 (t : ℝ) (k : ℕ) : gq t (4 * k + 1) = ((4 * k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * k + 1 : ℕ) : ℝ) ^ 2 * t) := by
  unfold gq; rw [sin_quarter k 1]
  rw [show Real.pi * ((1 : ℕ) : ℝ) / 2 = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]; ring
lemma gq3 (t : ℝ) (k : ℕ) : gq t (4 * k + 3) = -(((4 * k + 3 : ℕ) : ℝ) * Real.exp (-Real.pi * ((4 * k + 3 : ℕ) : ℝ) ^ 2 * t)) := by
  unfold gq; rw [sin_quarter k 3]
  rw [show Real.pi * ((3 : ℕ) : ℝ) / 2 = Real.pi / 2 + Real.pi by push_cast; ring, Real.sin_add_pi,
    Real.sin_pi_div_two]; ring

lemma blk {t : ℝ} (ht : 1 / 16 ≤ t) (i : ℕ) :
    0 < (gq t (4 * i + 3) + gq t (4 * i + 3 + 1)) + (gq t (4 * i + 2) + gq t (4 * i + 2 + 1))
      + (gq t (4 * i + 1) + gq t (4 * i + 1 + 1)) + (gq t (4 * i) + gq t (4 * i + 1)) := by
  rw [show 4 * i + 3 + 1 = 4 * (i + 1) by ring, show 4 * i + 2 + 1 = 4 * i + 3 by ring,
    show 4 * i + 1 + 1 = 4 * i + 2 by ring, gq0, gq0, gq2, gq1, gq3]
  have hd := pair_domination i ht
  push_cast at hd ⊢
  linarith

theorem sinKernel_quarter_pos {t : ℝ} (ht : 1 / 16 ≤ t) : 0 < sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t := by
  have ht0 : 0 < t := by linarith
  have h := (sinKernel_quarter_hasSum ht0).nat_add_neg_add_one
  have hp : ∀ j : ℕ, ((j : ℤ) : ℝ) * Real.sin (Real.pi * ((j : ℤ) : ℝ) / 2) * Real.exp (-Real.pi * ((j : ℤ) : ℝ) ^ 2 * t)
      + ((-((j : ℤ) + 1) : ℤ) : ℝ) * Real.sin (Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) / 2)
          * Real.exp (-Real.pi * ((-((j : ℤ) + 1) : ℤ) : ℝ) ^ 2 * t) = gq t j + gq t (j + 1) := by
    intro j; unfold gq; push_cast
    rw [show Real.pi * -((j : ℝ) + 1) / 2 = -(Real.pi * ((j : ℝ) + 1) / 2) by ring, Real.sin_neg]; ring
  simp_rw [hp] at h
  have hpart : ∀ K : ℕ, (∑ n ∈ Finset.range 4, (gq t n + gq t (n + 1)))
      ≤ ∑ n ∈ Finset.range (4 * (K + 1)), (gq t n + gq t (n + 1)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      set f : ℕ → ℝ := fun n => gq t n + gq t (n + 1) with hf
      set m := 4 * (K + 1) with hm
      have e : ∑ n ∈ Finset.range (4 * (K + 1 + 1)), f n
          = ∑ n ∈ Finset.range m, f n + (f m + f (m + 1) + f (m + 2) + f (m + 3)) := by
        rw [show 4 * (K + 1 + 1) = m + 3 + 1 by omega, Finset.sum_range_succ _ (m + 3),
          Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m]
        ring
      rw [e]
      have hb := blk ht (K + 1)
      have : 0 < f m + f (m + 1) + f (m + 2) + f (m + 3) := by
        simp only [hf, hm]
        rw [show 4 * (K + 1) + 2 + 1 = 4 * (K + 1) + 3 by ring, show 4 * (K + 1) + 1 + 1 = 4 * (K + 1) + 2 by ring] at hb ⊢
        linarith
      linarith
  have h0 : 0 < ∑ n ∈ Finset.range 4, (gq t n + gq t (n + 1)) := by
    have := blk ht 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at *
    norm_num at this ⊢
    linarith
  have hmono : Tendsto (fun K : ℕ => 4 * (K + 1)) atTop atTop :=
    tendsto_atTop_mono (fun K => show id K ≤ 4 * (K + 1) by simp only [id]; omega) tendsto_id
  have htend := h.tendsto_sum_nat.comp hmono
  have hge : (∑ n ∈ Finset.range 4, (gq t n + gq t (n + 1))) ≤ sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t :=
    ge_of_tendsto htend (Eventually.of_forall (fun K => hpart K))
  linarith

/-! /solve#2 step 11 (/impossible): η³ half of Λ(1) > 0 for E32 - oddKernel (1/4) x > 0 for every x ≥ 1, by
pairing n = j with n = -j-1 in the ℤ-sum and pair_domination at y = x/16. -/
open HurwitzZeta
#check @HasSum.nat_add_neg_add_one

theorem oddKernel_quarter_pos {x : ℝ} (hx : 1 ≤ x) : 0 < oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  have hx0 : 0 < x := by linarith
  have h := hasSum_int_oddKernel (1 / 4) hx0
  have hp := h.nat_add_neg_add_one
  have hy : (1 : ℝ) / 16 ≤ x / 16 := by linarith
  -- each paired term is positive
  have hterm : ∀ j : ℕ, 0 < ((j : ℤ) + (1 / 4 : ℝ)) * Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 4) ^ 2 * x)
      + (((-(j + 1 : ℤ)) : ℝ) + 1 / 4) * Real.exp (-Real.pi * (((-(j + 1 : ℤ)) : ℤ) + (1 / 4 : ℝ)) ^ 2 * x) := by
    intro j
    have hd := pair_domination j hy
    push_cast at hd ⊢
    have e1 : ((j : ℝ) + 1 / 4) * Real.exp (-Real.pi * ((j : ℝ) + 1 / 4) ^ 2 * x)
        = (4 * j + 1) / 4 * Real.exp (-Real.pi * (4 * j + 1) ^ 2 * (x / 16)) := by
      congr 1 <;> [ring; (congr 1; ring)]
    have e2 : (-((j : ℝ) + 1) + 1 / 4) * Real.exp (-Real.pi * (-((j : ℝ) + 1) + 1 / 4) ^ 2 * x)
        = -((4 * j + 3) / 4 * Real.exp (-Real.pi * (4 * j + 3) ^ 2 * (x / 16))) := by
      rw [show (-((j : ℝ) + 1) + 1 / 4) = -((4 * j + 3) / 4) by ring, neg_mul]
      congr 2; congr 1; ring
    rw [e1, e2]
    linarith
  rw [← hp.tsum_eq]
  refine lt_of_lt_of_le ?_ (hp.summable.le_tsum 0 (fun j _ => ?_))
  · have := hterm 0; push_cast at this ⊢; linarith
  · have := (hterm j).le; push_cast at this ⊢; linarith
/-! /solve#2 step 8 (/thinkbigger): two-regime positivity for L(E32,1) ≠ 0. Dual half:
cosKernel 0 y - cosKernel (1/2) y = Σ_n (1 - (-1)^n) e^{-π n² y} > 0 for every y > 0. -/
open HurwitzZeta

lemma phase_half (n : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * ↑n) = ((-1 : ℝ) ^ n : ℝ) := by
  rw [show 2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) = n * (↑Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  push_cast; rfl

theorem cos_diff_hasSum {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => (1 - (-1 : ℝ) ^ n) * Real.exp (-Real.pi * n ^ 2 * y))
      (cosKernel ((0 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y) := by
  rw [← Complex.hasSum_ofReal]
  have := (hasSum_int_cosKernel 0 hy).sub (hasSum_int_cosKernel (1 / 2) hy)
  have hf : (fun n : ℤ => (((1 - (-1 : ℝ) ^ n) * Real.exp (-Real.pi * n ^ 2 * y) : ℝ) : ℂ)) =
      fun b : ℤ => Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℝ) : ℂ) * ↑b) * ↑(Real.exp (-Real.pi * ↑b ^ 2 * y)) -
        Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * ↑b) * ↑(Real.exp (-Real.pi * ↑b ^ 2 * y)) := by
    funext n
    rw [phase_half]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    push_cast; ring
  have hv : (((cosKernel ((0 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y) : ℝ) : ℂ) =
      ↑(cosKernel ((0 : ℝ) : UnitAddCircle) y) - ↑(cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y) := by push_cast; rfl
  rw [hf, hv]; exact this

theorem cos_diff_pos {y : ℝ} (hy : 0 < y) :
    0 < cosKernel ((0 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y := by
  have h := cos_diff_hasSum hy
  have hnn : ∀ n : ℤ, 0 ≤ (1 - (-1 : ℝ) ^ n) * Real.exp (-Real.pi * n ^ 2 * y) := by
    intro n
    apply mul_nonneg _ (Real.exp_pos _).le
    rcases Int.even_or_odd n with he | ho
    · rw [he.neg_one_zpow]; norm_num
    · rw [ho.neg_one_zpow]; norm_num
  have h1 : 0 < (1 - (-1 : ℝ) ^ (1 : ℤ)) * Real.exp (-Real.pi * ((1 : ℤ) : ℝ) ^ 2 * y) := by
    apply mul_pos _ (Real.exp_pos _); norm_num
  rw [← h.tsum_eq]
  exact h1.trans_le (h.summable.le_tsum 1 (fun n _ => hnn n))

/-! /solve#2 step 9 (/jspace): the θ₄ factor of the E32 kernel is positive for EVERY x > 0, via the even functional
equation and cos_diff_pos (no triple product, no tail bound). -/
theorem even_diff_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((0 : ℝ) : UnitAddCircle) x - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x := by
  rw [evenKernel_functional_equation, evenKernel_functional_equation, ← mul_sub]
  exact mul_pos (by positivity) (cos_diff_pos (by positivity))

/-- odd symmetry: the second lattice's odd factor is minus the first's. -/
theorem oddKernel_neg_quarter (x : ℝ) :
    oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) x = - oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  have := oddKernel_neg ((1 / 4 : ℝ) : UnitAddCircle) x
  simpa using this

/-! /solve#2 step 14 (/thinkbigger): the FULL two-lattice kernel of y² = x³ - x is positive at every x > 0. -/

theorem oddKernel_quarter_pos_all {x : ℝ} (hx : 0 < x) : 0 < oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  rcases le_or_gt 1 x with h | h
  · exact oddKernel_quarter_pos h
  · rw [oddKernel_functional_equation]
    have h1 : 1 < 1 / x := by rw [lt_div_iff₀ hx]; linarith
    exact mul_pos (by positivity) (sinKernel_quarter_pos (by linarith))

/-- the E32 kernel (lattices (0, 1/4) and (1/2, -1/4)) is strictly positive for every x > 0. -/
theorem E32_kernel_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((0 : ℝ) : UnitAddCircle) x * oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x
      + evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x * oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) x := by
  rw [oddKernel_neg_quarter]
  have := mul_pos (oddKernel_quarter_pos_all hx) (even_diff_pos hx)
  linarith

/-! /solve#2 step 15 (/jspace): Λ_E32(1) > 0. Each cmFEPair is STRONG (f₀ = g₀ = 0), so Λ(s) = mellin f s for all s;
at s = 1 the sum of the two lattice pairs is ∫₀^∞ (E32 kernel) > 0. -/
open MeasureTheory Set

lemma cmFEPair_strong (a b : UnitAddCircle) : IsStrongFEPair (cmFEPair a b) := ⟨rfl, rfl⟩

/-- the real E32 kernel -/
noncomputable def E32K (x : ℝ) : ℝ :=
  evenKernel ((0 : ℝ) : UnitAddCircle) x * oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x
    + evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x * oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) x

theorem Lambda_E32_one :
    (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).Λ 1
      + (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).Λ 1
      = ((∫ x in Ioi (0 : ℝ), E32K x : ℝ) : ℂ) ∧ 0 < ∫ x in Ioi (0 : ℝ), E32K x := by
  have h1 := (cmFEPair_strong ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).hasMellin 1
  have h2 := (cmFEPair_strong ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).hasMellin 1
  -- at s = 1 the Mellin weight t^(s-1) is 1 on (0, ∞)
  have hw : ∀ (F : ℝ → ℂ), mellin F 1 = ∫ x in Ioi (0 : ℝ), F x := by
    intro F; unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp
  have hc1 : IntegrableOn (fun x => (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).f x) (Ioi 0) := by
    have := h1.1; unfold MellinConvergent at this
    refine this.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hc2 : IntegrableOn (fun x => (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).f x) (Ioi 0) := by
    have := h2.1; unfold MellinConvergent at this
    refine this.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hsum : (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).Λ 1
      + (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).Λ 1
      = ∫ x in Ioi (0 : ℝ), ((E32K x : ℝ) : ℂ) := by
    rw [← h1.2, ← h2.2, hw, hw, ← integral_add hc1 hc2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [cmFEPair, E32K]; push_cast; ring
  have hint : IntegrableOn E32K (Ioi 0) := by
    have : IntegrableOn (fun x => ((E32K x : ℝ) : ℂ)) (Ioi 0) := by
      refine (hc1.add hc2).congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, cmFEPair, E32K]; push_cast; ring
    exact this.re
  refine ⟨by rw [hsum, integral_complex_ofReal], ?_⟩
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := E32K) (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun x hx => (E32_kernel_pos hx).le)) hint).mpr ?_
  have : Function.support E32K ∩ Ioi 0 = Ioi 0 := by
    ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨(E32_kernel_pos h).ne', h⟩⟩
  rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-! /solve#2 step 16 (/thinkbigger): ORDER 0 AT s = 1 for the completed E32 L-function, and for any normalization
L = Λ·G with G analytic and nonzero at 1. -/
#check @AnalyticAt.meromorphicOrderAt_eq
#check @Complex.differentiable_one_div_Gamma

/-- order 0 for an analytic function that does not vanish at the point -/
theorem meromorphicOrderAt_eq_zero_of_analytic {L : ℂ → ℂ} {z : ℂ} (hL : AnalyticAt ℂ L z) (hz : L z ≠ 0) :
    meromorphicOrderAt L z = 0 := by
  first
  | exact (meromorphicOrderAt_eq_zero_iff hL.meromorphicAt).mpr hz
  | (rw [hL.meromorphicOrderAt_eq]; simp [hL.analyticOrderAt_eq_zero.mpr hz])

/-- the completed E32 L-function -/
noncomputable def LambdaE32 (s : ℂ) : ℂ :=
  (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).Λ s
    + (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).Λ s

theorem LambdaE32_differentiable : Differentiable ℂ LambdaE32 := fun s =>
  (cmFEPair_differentiable _ _ s).add (cmFEPair_differentiable _ _ s)

theorem LambdaE32_one_ne_zero : LambdaE32 1 ≠ 0 := by
  obtain ⟨h, hpos⟩ := Lambda_E32_one
  unfold LambdaE32; rw [h]
  exact_mod_cast hpos.ne'

/-- ORDER 0 at s = 1 for Λ_E32 -/
theorem LambdaE32_order_one : meromorphicOrderAt LambdaE32 1 = 0 :=
  meromorphicOrderAt_eq_zero_of_analytic (LambdaE32_differentiable.analyticAt 1) LambdaE32_one_ne_zero

/-- ORDER 0 at s = 1 for every normalization L = Λ_E32 · G with G analytic and nonzero at 1 -/
theorem normalized_order_one {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) :
    meromorphicOrderAt (fun s => LambdaE32 s * G s) 1 = 0 :=
  meromorphicOrderAt_eq_zero_of_analytic ((LambdaE32_differentiable.analyticAt 1).mul hG)
    (mul_ne_zero LambdaE32_one_ne_zero hG1)

/-! /solve run 3 step 4 (/thinkbigger): stop proving ring identities, build the DESCENT FRAME itself.
A minus-Fermat solution exists ⇒ a minimal one (least |x|) exists. This is the induction spine every
branch of the descent plugs into. -/

def FermatMinus (x y z : ℤ) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 - y ^ 4 = z ^ 2

def FermatMinus.Minimal (x y z : ℤ) : Prop :=
  FermatMinus x y z ∧ ∀ x1 y1 z1 : ℤ, FermatMinus x1 y1 z1 → x.natAbs ≤ x1.natAbs

theorem FermatMinus.exists_minimal {x y z : ℤ} (h : FermatMinus x y z) :
    ∃ x0 y0 z0, FermatMinus.Minimal x0 y0 z0 := by
  classical
  let S : Set ℕ := {n | ∃ x1 y1 z1 : ℤ, FermatMinus x1 y1 z1 ∧ x1.natAbs = n}
  have hS : S.Nonempty := ⟨x.natAbs, x, y, z, h, rfl⟩
  obtain ⟨x0, y0, z0, h0, hx0⟩ := Nat.sInf_mem hS
  refine ⟨x0, y0, z0, h0, fun x1 y1 z1 h1 => ?_⟩
  rw [hx0]
  exact Nat.sInf_le ⟨x1, y1, z1, h1, rfl⟩

/-- The close of the descent, stated: no minimal solution exists ⇒ no solution at all. -/
theorem not_fermatMinus_of_no_minimal (hno : ∀ x y z, ¬ FermatMinus.Minimal x y z)
    {x y z : ℤ} : ¬ FermatMinus x y z := fun h => by
  obtain ⟨a, b, c, hm⟩ := FermatMinus.exists_minimal h
  exact hno a b c hm

/-! /solve run 3 step 5 (/jspace): descent rung 1 - a minimal solution is coprime. -/
theorem FermatMinus.coprime_of_minimal {x y z : ℤ} (hm : FermatMinus.Minimal x y z) :
    Int.gcd x y = 1 := by
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  by_contra hne
  have hp : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left y hx
  have hn1 : 1 < Int.gcd x y := by omega
  obtain ⟨a, hax⟩ := Int.gcd_dvd_left x y
  obtain ⟨b, hby⟩ := Int.gcd_dvd_right x y
  generalize hdef : ((Int.gcd x y : ℕ) : ℤ) = d at hax hby
  have hd1 : 1 < d := by rw [← hdef]; exact_mod_cast hn1
  have hd0 : 0 < d := by omega
  subst hax hby
  have h4 : (d ^ 2) ^ 2 ∣ z ^ 2 := ⟨a ^ 4 - b ^ 4, by rw [← h]; ring⟩
  obtain ⟨c, rfl⟩ : d ^ 2 ∣ z := (Int.pow_dvd_pow_iff two_ne_zero).1 h4
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hb : b ≠ 0 := by rintro rfl; simp at hy
  have hc : c ≠ 0 := by rintro rfl; simp at hz
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero _ hd0.ne'
  have hsol : a ^ 4 - b ^ 4 = c ^ 2 := by
    apply mul_left_cancel₀ hd4
    linear_combination h
  have hle := hmin a b c ⟨ha, hb, hc, hsol⟩
  rw [Int.natAbs_mul] at hle
  have hdn : 1 < d.natAbs := by omega
  have han : 0 < a.natAbs := Int.natAbs_pos.2 ha
  nlinarith

/-! /solve run 3 step 7 kbk round 1: the triple (y², z, x²) of a coprime minus-Fermat solution is
PRIMITIVE - gcd(y², z) = 1 - the exact hypothesis PythagoreanTriple.coprime_classification' needs. -/

theorem minus_fermat_primitive {x y z : ℤ} (hc : Int.gcd x y = 1) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    Int.gcd (y ^ 2) z = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one] at hc ⊢
  have h1 : IsCoprime (y ^ 2) (x ^ 4) := (hc.symm.pow (m := 2) (n := 4))
  have h2 : IsCoprime (y ^ 2) (x ^ 4 + y ^ 2 * (-(y ^ 2))) := h1.add_mul_left_right _
  have h3 : x ^ 4 + y ^ 2 * (-(y ^ 2)) = z ^ 2 := by linear_combination h
  rw [h3] at h2
  exact IsCoprime.of_mul_right_left (by simpa [sq] using h2)

/-! /solve run 3 step 8 (/thinkbigger): the DESCENT STEP itself, branch y odd. Mathlib's coprime
classification on the primitive triple (y², z, x²) gives m, n with y² = m² - n², x² = m² + n², and then
(xy)² = m⁴ - n⁴: a NEW minus-Fermat solution (m, n, xy). -/

theorem minus_fermat_descend_y_odd {x y z : ℤ} (hc : Int.gcd (y ^ 2) z = 1)
    (hy : y ^ 2 % 2 = 1) (hx : x ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ m n : ℤ, y ^ 2 = m ^ 2 - n ^ 2 ∧ x ^ 2 = m ^ 2 + n ^ 2 ∧
      m ^ 4 - n ^ 4 = (x * y) ^ 2 := by
  have hp : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination -h
  have hpos : 0 < x ^ 2 := by positivity
  obtain ⟨m, n, h1, -, h3, -⟩ := hp.coprime_classification' hc hy hpos
  refine ⟨m, n, h1, h3, ?_⟩
  have : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
  rw [this, h1, h3]; ring

/-! /solve run 3 step 9 (/jspace): the size measure question from step 8 RESOLVED - |x| works.
x² = m² + n² with n ≠ 0 forces m² < x², hence |m| < |x|. And n = 0 is impossible because it gives
z = 0. So the y-odd descent strictly shrinks |x|. -/

theorem descent_size {x m n : ℤ} (h3 : x ^ 2 = m ^ 2 + n ^ 2) (hn : n ≠ 0) :
    m.natAbs < x.natAbs := by
  have hn2 : 0 < n ^ 2 := by positivity
  have hlt : m ^ 2 < x ^ 2 := by linarith
  by_contra hc
  push_neg at hc
  have hle : (x.natAbs : ℤ) ^ 2 ≤ (m.natAbs : ℤ) ^ 2 := by
    have := Nat.pow_le_pow_left hc 2
    exact_mod_cast this
  rw [Int.natAbs_sq, Int.natAbs_sq] at hle
  linarith

theorem descent_n_ne_zero {x y z m n : ℤ} (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2)
    (h1 : y ^ 2 = m ^ 2 - n ^ 2) (h3 : x ^ 2 = m ^ 2 + n ^ 2) : n ≠ 0 := by
  rintro rfl
  have hx : x ^ 4 = (m ^ 2) ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h3]; ring
  have hy : y ^ 4 = (m ^ 2) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, h1]; ring
  have : z ^ 2 = 0 := by rw [← h, hx, hy]; ring
  exact hz (pow_eq_zero_iff two_ne_zero |>.1 this)

/-! /solve run 3 step 10 (/thinkbigger): the y-odd branch ASSEMBLED - a minimal minus-Fermat solution
cannot have y odd. -/
theorem FermatMinus.minimal_y_even {x y z : ℤ} (hm : FermatMinus.Minimal x y z) : y % 2 = 0 := by
  have hc := FermatMinus.coprime_of_minimal hm
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  by_contra hodd
  have hy1 : y % 2 = 1 := by omega
  have hy2 : y ^ 2 % 2 = 1 := by
    have : Odd y := Int.odd_iff.mpr hy1
    exact Int.odd_iff.mp (this.pow)
  obtain ⟨m, n, h1, h3, h4⟩ :=
    minus_fermat_descend_y_odd (minus_fermat_primitive hc h) hy2 hx h
  have hn := descent_n_ne_zero hz h h1 h3
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg n]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hle := hmin m n (x * y) ⟨hm0, hn, hxy, h4⟩
  have hlt := descent_size h3 hn
  omega

/-! /solve run 3 step 11 (/impossible): the y-even wall. Rung: classify (z, y², x²) with z odd. -/

theorem minus_fermat_classify_y_even {x y z : ℤ} (hc : Int.gcd z (y ^ 2) = 1) (hz : z % 2 = 1)
    (hx : x ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ m n : ℤ, z = m ^ 2 - n ^ 2 ∧ y ^ 2 = 2 * m * n ∧ x ^ 2 = m ^ 2 + n ^ 2 ∧
      Int.gcd m n = 1 ∧ ((m % 2 = 0 ∧ n % 2 = 1) ∨ (m % 2 = 1 ∧ n % 2 = 0)) ∧ 0 ≤ m := by
  have hp : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination -h
  have hpos : 0 < x ^ 2 := by positivity
  exact hp.coprime_classification' hc hz hpos


/-! /solve run 3 step 13 kbk round 1: the FIRST square split of the y-even branch.
y = 2w, m = 2k, y² = 2mn, gcd(m,n) = 1, k,n ≥ 0  ⟹  k = a², n = b². -/

theorem sq_of_coprime_nonneg {k n w : ℤ} (hg : Int.gcd k n = 1) (h : k * n = w ^ 2) (hk : 0 ≤ k) :
    ∃ a : ℤ, k = a ^ 2 := by
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one hg h
  · exact ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
    rw [ha, this]; ring

theorem first_split {w k n : ℤ} (h : (2 * w) ^ 2 = 2 * (2 * k) * n)
    (hg : Int.gcd (2 * k) n = 1) (hk : 0 ≤ k) (hn : 0 ≤ n) :
    (∃ a : ℤ, k = a ^ 2) ∧ ∃ b : ℤ, n = b ^ 2 := by
  have hkn : k * n = w ^ 2 := by linarith [h]
  have hg' : Int.gcd k n = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one] at hg ⊢
    exact IsCoprime.of_mul_left_right hg
  exact ⟨sq_of_coprime_nonneg hg' hkn hk,
    sq_of_coprime_nonneg (by rw [Int.gcd_comm]; exact hg') (by rw [mul_comm]; exact hkn) hn⟩

/-! /solve run 3 step 14 (/thinkbigger): the SECOND triple of the y-even branch, classified.
x² = b⁴ + 4a⁴ with b odd, gcd(b², 2a²) = 1  ⟹  a² = pq, b² = p² - q², x = p² + q². -/

theorem second_triple {a b x : ℤ} (h : x ^ 2 = b ^ 4 + 4 * a ^ 4)
    (hc : Int.gcd (b ^ 2) (2 * a ^ 2) = 1) (hb : b ^ 2 % 2 = 1) (hx : 0 < x) :
    ∃ p q : ℤ, b ^ 2 = p ^ 2 - q ^ 2 ∧ a ^ 2 = p * q ∧ x = p ^ 2 + q ^ 2 ∧
      Int.gcd p q = 1 ∧ 0 ≤ p := by
  have hp : PythagoreanTriple (b ^ 2) (2 * a ^ 2) x := by
    unfold PythagoreanTriple; linear_combination -h
  obtain ⟨p, q, h1, h2, h3, hg, -, hp0⟩ := hp.coprime_classification' hc hb hx
  exact ⟨p, q, h1, by linarith, h3, hg, hp0⟩

/-! /solve run 3 step 15 (/jspace): the y-even branch's final rungs. p·q = a², coprime, nonneg ⟹
p = r², q = s²; then b² = r⁴ - s⁴ (a NEW minus-Fermat solution) and x = r⁴ + s⁴ forces |r| < |x|. -/

theorem final_descent {a b x p q : ℤ} (h1 : b ^ 2 = p ^ 2 - q ^ 2) (h2 : a ^ 2 = p * q)
    (h3 : x = p ^ 2 + q ^ 2) (hg : Int.gcd p q = 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ r s : ℤ, r ^ 4 - s ^ 4 = b ^ 2 ∧ x = r ^ 4 + s ^ 4 := by
  obtain ⟨r, hr⟩ := sq_of_coprime_nonneg hg h2.symm hp
  obtain ⟨s, hs⟩ := sq_of_coprime_nonneg (by rw [Int.gcd_comm]; exact hg)
    (by rw [mul_comm]; exact h2.symm) hq
  refine ⟨r, s, ?_, ?_⟩
  · rw [h1, hr, hs]; ring
  · rw [h3, hr, hs]; ring

theorem final_size {r s x : ℤ} (hx : x = r ^ 4 + s ^ 4) (hs : s ≠ 0) :
    r.natAbs < x.natAbs := by
  have hs4 : 0 < s ^ 4 := by positivity
  have hr : |r| ≤ r ^ 4 := by
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    · have h1 : 1 ≤ |r| := Int.one_le_abs h
      have : |r| ^ 4 = r ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
      have h4 : |r| ^ 1 ≤ |r| ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      rw [pow_one, this] at h4; exact h4
  have : |r| < |x| := by
    rw [abs_of_pos (by rw [hx]; positivity : (0:ℤ) < x)]; linarith
  zify; exact this

/-! /solve run 3 step 16 (/thinkbigger): the y-even branch ASSEMBLED, and the full theorem. -/

theorem core_step {X a b : ℤ} (hX : 0 < X) (h : X ^ 2 = b ^ 4 + 4 * a ^ 4)
    (hc : Int.gcd (b ^ 2) (2 * a ^ 2) = 1) (hb : b ^ 2 % 2 = 1) (ha : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ r s : ℤ, r ≠ 0 ∧ s ≠ 0 ∧ r ^ 4 - s ^ 4 = b ^ 2 ∧ r.natAbs < X.natAbs := by
  obtain ⟨p, q, h1, h2, h3, hg, hp⟩ := second_triple h hc hb hX
  have ha2 : 0 < a ^ 2 := by positivity
  have hp0 : 0 < p := by
    rcases eq_or_lt_of_le hp with hp' | hp'
    · rw [← hp'] at h2; simp at h2; exact absurd h2 ha
    · exact hp'
  have hq : 0 ≤ q := by nlinarith
  obtain ⟨r, s, hrs, hX'⟩ := final_descent h1 h2 h3 hg hp hq
  have hs : s ≠ 0 := by
    rintro rfl
    have hb2 : X = b ^ 2 := by rw [hX', ← hrs]; ring
    have : 4 * a ^ 4 = 0 := by rw [hb2] at h; linarith
    have ha4 : a ^ 4 = 0 := by linarith
    exact ha (pow_eq_zero_iff (n := 4) (by norm_num) |>.1 ha4)
  have hr : r ≠ 0 := by
    rintro rfl
    have : b ^ 2 + s ^ 4 = 0 := by linarith
    have : 0 < b ^ 2 := by positivity
    nlinarith [pow_two_nonneg (s ^ 2)]
  exact ⟨r, s, hr, hs, hrs, final_size hX' hs⟩

theorem FermatMinus.no_minimal (x y z : ℤ) : ¬ FermatMinus.Minimal x y z := by
  intro hm
  have hye := FermatMinus.minimal_y_even hm
  have hc := FermatMinus.coprime_of_minimal hm
  obtain ⟨⟨hx, hy, hz, h⟩, hmin⟩ := hm
  -- x odd
  have hxo : x % 2 = 1 := by
    by_contra hxe
    have h2x : (2:ℤ) ∣ x := by omega
    have h2y : (2:ℤ) ∣ y := by omega
    have := Int.dvd_gcd h2x h2y
    rw [hc] at this; norm_num at this
  -- z odd
  have hzo : z % 2 = 1 := by
    obtain ⟨i, rfl⟩ : ∃ i, x = 2 * i + 1 := ⟨x / 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, y = 2 * j := ⟨y / 2, by omega⟩
    by_contra hze
    obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩
    have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at h2
    generalize (i : ZMod 2) = a at h2
    generalize (j : ZMod 2) = b at h2
    generalize (k : ZMod 2) = c at h2
    revert a b c; decide
  have hcz : Int.gcd z (y ^ 2) = 1 := by
    rw [Int.gcd_comm]; exact minus_fermat_primitive hc h
  obtain ⟨m, n, -, hy2, hx2, hmn, hpar, hm0⟩ := minus_fermat_classify_y_even hcz hzo hx h
  have hy2pos : 0 < y ^ 2 := by positivity
  have hmpos : 0 < m := by
    rcases eq_or_lt_of_le hm0 with h' | h'
    · rw [← h'] at hy2; linarith
    · exact h'
  have hnpos : 0 < n := by nlinarith
  obtain ⟨w, rfl⟩ : ∃ w, y = 2 * w := ⟨y / 2, by omega⟩
  set X : ℤ := |x| with hXdef
  have hXpos : 0 < X := abs_pos.mpr hx
  have hXsq : X ^ 2 = x ^ 2 := sq_abs x
  have hXabs : X.natAbs = x.natAbs := Int.natAbs_abs x
  rcases hpar with ⟨hme, hno⟩ | ⟨hmo, hne⟩
  · -- m even
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := first_split hy2 hmn (by omega) hnpos.le
    have ha : a ≠ 0 := by rintro rfl; simp at hmpos
    have hb0 : b ≠ 0 := by rintro rfl; simp at hnpos
    have hXe : X ^ 2 = b ^ 4 + 4 * a ^ 4 := by rw [hXsq, hx2]; ring
    have hcc : Int.gcd (b ^ 2) (2 * a ^ 2) = 1 := by rw [Int.gcd_comm]; exact hmn
    obtain ⟨r, s, hr, hs, hrs, hlt⟩ := core_step hXpos hXe hcc hno ha hb0
    have := hmin r s b ⟨hr, hs, hb0, hrs⟩
    omega
  · -- n even
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hy2' : (2 * w) ^ 2 = 2 * (2 * k) * m := by rw [hy2]; ring
    have hg' : Int.gcd (2 * k) m = 1 := by rw [Int.gcd_comm]; exact hmn
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := first_split hy2' hg' (by omega) hmpos.le
    have ha : a ≠ 0 := by rintro rfl; simp at hnpos
    have hb0 : b ≠ 0 := by rintro rfl; simp at hmpos
    have hXe : X ^ 2 = b ^ 4 + 4 * a ^ 4 := by rw [hXsq, hx2]; ring
    obtain ⟨r, s, hr, hs, hrs, hlt⟩ := core_step hXpos hXe hmn hmo ha hb0
    have := hmin r s b ⟨hr, hs, hb0, hrs⟩
    omega

/-- **Fermat's right-triangle theorem** (minus-sign Fermat): x⁴ - y⁴ = z² has no solution in
nonzero integers. Mathlib has the plus sign (`not_fermat_42`); this is the minus sign. -/
theorem not_fermat_42_minus {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := fun h =>
  not_fermatMinus_of_no_minimal (fun a b c => FermatMinus.no_minimal a b c) ⟨hx, hy, hz, h⟩

theorem rat_sq_int_is_int (r : ℚ) (n : ℤ) (h : r ^ 2 = n) : ∃ m : ℤ, (m : ℚ) = r := by
  have h1 : (r ^ 2).den = 1 := by rw [h]; exact Rat.den_intCast n
  rw [Rat.den_pow] at h1
  have hden : r.den = 1 := by
    rcases Nat.pow_eq_one.1 h1 with h2 | h2
    · exact h2
    · norm_num at h2
  exact ⟨r.num, (Rat.den_eq_one_iff r).1 hden⟩

/-! /solve run 3 step 18 (/thinkbigger): the RATIONAL minus-Fermat quartic has only c = 0.
a⁴ - 1 = c² over ℚ  ⟹  c = 0. (Clear denominators with a = num/den, then not_fermat_42_minus.) -/
theorem rat_quartic_minus (a c : ℚ) (h : a ^ 4 - 1 = c ^ 2) : c = 0 := by
  by_contra hc
  set A : ℤ := a.num
  set D : ℤ := (a.den : ℤ)
  have hD : (D : ℚ) ≠ 0 := by simp [D]
  have ha : a = (A : ℚ) / D := (Rat.num_div_den a).symm
  have hkey : ((A : ℚ) ^ 4 - (D : ℚ) ^ 4) = (c * (D : ℚ) ^ 2) ^ 2 := by
    rw [ha] at h; field_simp at h; linear_combination h
  obtain ⟨m, hm⟩ := rat_sq_int_is_int (c * (D : ℚ) ^ 2) (A ^ 4 - D ^ 4) (by rw [← hkey]; push_cast; ring)
  have hint : A ^ 4 - D ^ 4 = m ^ 2 := by
    have : ((A ^ 4 - D ^ 4 : ℤ) : ℚ) = ((m ^ 2 : ℤ) : ℚ) := by push_cast; rw [hm, ← hkey]
    exact_mod_cast this
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hm; push_cast at hm
    exact hc (by have := hm.symm; rcases mul_eq_zero.1 this with h1 | h1; exact h1; exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1) hD)
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0] at hint
    have : (0:ℤ) ≤ m ^ 2 := sq_nonneg m
    have : 0 < D ^ 4 := by positivity
    linarith
  have hD0 : D ≠ 0 := by exact_mod_cast hD
  exact not_fermat_42_minus hA0 hD0 hm0 hint


theorem doubling_squares (x y : ℚ) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 - x) :
    ((x ^ 2 + 1) / (2 * y)) ^ 4 - 1 =
      ((x ^ 2 - 2 * x - 1) * (x ^ 2 + 2 * x - 1) / (4 * y ^ 2)) ^ 2 := by
  have h2y : (2 * y) ≠ 0 := by positivity
  field_simp
  have : (2 * y) ^ 4 = 16 * (x ^ 3 - x) ^ 2 := by rw [mul_pow, show y ^ 4 = (y ^ 2) ^ 2 by ring, h]; ring
  nlinarith [this, h, sq_nonneg y]

/-! kbk round 1/5: no rational square equals 2, and every rational point of 32a has y = 0. -/
theorem rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have hs : Real.sqrt 2 = ((|r| : ℚ) : ℝ) := by
    rw [show (2:ℝ) = ((r ^ 2 : ℚ) : ℝ) by rw [h]; norm_num]
    push_cast
    rw [Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|r|, hs.symm⟩

theorem E32_rat_point_y_eq_zero (x y : ℚ) (h : y ^ 2 = x ^ 3 - x) : y = 0 := by
  by_contra hy
  have hc := rat_quartic_minus _ _ (doubling_squares x y hy h)
  have h4 : (4 * y ^ 2) ≠ 0 := by positivity
  rw [div_eq_zero_iff] at hc
  rcases hc with hc | hc
  · rcases mul_eq_zero.1 hc with h1 | h1
    · exact rat_sq_ne_two (x - 1) (by linear_combination h1)
    · exact rat_sq_ne_two (x + 1) (by linear_combination h1)
  · exact h4 hc

/-! /solve run 3 step 20 (/thinkbigger): RANK 0 of 32a in Mathlib's own Point group. -/
namespace E32R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem neg_eq_self (P : E.Point) : -P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · have hy : y = 0 := by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      exact E32_rat_point_y_eq_zero x y (by linear_combination he)
    subst hy
    rw [Point.neg_some]
    congr 1
    simp [E, WeierstrassCurve.Affine.negY]

theorem two_smul_eq_zero (P : E.Point) : (2 : ℤ) • P = 0 := by
  rw [two_zsmul]
  nth_rewrite 2 [← neg_eq_self P]
  exact add_neg_cancel P

attribute [local instance] EllipticCurveRank.mordell_weil

/-- **Rank 0 of 32a** in Mathlib's own Point group, the quantity in the arena's WeakBSD. -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  exact ⟨2, two_ne_zero, two_smul_eq_zero P⟩
end E32R


/-! /solve run 3 step 21 (/winner): the CLOSE for 32a, with only the analytic half left as hypotheses.
The rank half is DISCHARGED (rank_zero). WeakBSD for y² = x³ - x follows from any continuation L of
its L-series with L nonvanishing-order 0 at s = 1. -/
open WeierstrassCurve.Affine HasseWeil in
theorem E32_weakBSD_of_analytic (L : ℂ → ℂ) (hL : HasMeromorphicContinuation E32R.E L)
    (h1 : meromorphicOrderAt L 1 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  refine ⟨L, hL, ?_⟩
  rw [h1, E32R.rank_zero]; rfl

#print axioms E32_weakBSD_of_analytic

/- /solve#3 step 1 (/impossible) CLOSE SHOT: WeakBSD for y² = x³ - x from ONE named wall -
   the normalized completed L-function Λ_E32 · G agrees with E.LSeries on Re s > 3/2. -/
theorem E32_weakBSD_of_normalization {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * G s = E32R.E.LSeries s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  have hd : Differentiable ℂ (fun s => LambdaE32 s * G s) := LambdaE32_differentiable.mul hG
  refine E32_weakBSD_of_analytic (fun s => LambdaE32 s * G s) ⟨?_, hmatch⟩
    (normalized_order_one (hG.analyticAt 1) hG1)
  intro z
  exact (hd.analyticAt z).meromorphicAt

#print axioms E32_weakBSD_of_normalization

/- /solve#3 step 2 (/jspace J3): the Gamma normalization family G_c(s) = e^{c s}/Γ(s) - every scale c
   (c = log(2π) - log(scale)) is entire with G_c(1) ≠ 0, so the close needs ONLY the matching identity. -/
noncomputable def Gnorm (c : ℂ) (s : ℂ) : ℂ := Complex.exp (c * s) * (Complex.Gamma s)⁻¹

theorem Gnorm_differentiable (c : ℂ) : Differentiable ℂ (Gnorm c) := by
  unfold Gnorm
  exact ((differentiable_id.const_mul c).cexp).mul Complex.differentiable_one_div_Gamma

theorem Gnorm_one_ne_zero (c : ℂ) : Gnorm c 1 ≠ 0 := by
  unfold Gnorm
  rw [Complex.Gamma_one, inv_one, mul_one]
  exact Complex.exp_ne_zero _

theorem E32_weakBSD_of_matching (c : ℂ)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = E32R.E.LSeries s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_normalization (Gnorm_differentiable c) (Gnorm_one_ne_zero c) hmatch

#print axioms E32_weakBSD_of_matching
/-! /solve#2 step 17 (/jspace): the Hecke coefficient c(n) = Σ_{a²+b²=n, a odd, b even, a+b ≡ 1 (4)} a of y² = x³ - x:
c(even) = 0 in general (matches the peer's a(2^k) = 0), c(1) = 1, multiplicativity and p≡3 prime-square checks. -/

def hc (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem hc_even {n : ℕ} (hn : Even n) : hc n = 0 := by
  unfold hc
  rw [Finset.sum_eq_zero]
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨-, hsq, ha, hb, -⟩ := hab
  exfalso
  have hao : Odd ab.1 := Int.odd_iff.mpr ha
  have hbe : Even ab.2 := Int.even_iff.mpr hb
  have hodd : Odd (ab.1 ^ 2 + ab.2 ^ 2) := (hao.pow).add_even (hbe.pow_of_ne_zero (by norm_num))
  rw [hsq] at hodd
  exact (Int.not_even_iff_odd.mpr hodd) (by exact_mod_cast hn)

theorem hc_one : hc 1 = 1 := by decide

set_option maxRecDepth 400000 in
theorem hc_checks : hc 9 = -3 ∧ hc 3 = 0 ∧ hc 5 = -2 ∧ hc 15 = hc 3 * hc 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/- /solve#3 step 3 (/jspace #2): hmatch SPLITS into exactly two walls -
   (A) arithmetic: the official coefficients equal the Hecke coefficients hc,
   (B) analytic: Λ_E32 · e^{cs}/Γ(s) = Σ hc(n) n^{-s} on Re s > 3/2. -/
theorem E32_weakBSD_of_two_walls (c : ℂ)
    (hA : ∀ n : ℕ, E32R.E.LFunction n = hc n)
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  apply E32_weakBSD_of_matching c
  intro s hs
  rw [hB s hs]
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  simp [hA n]

#print axioms E32_weakBSD_of_two_walls

/- /solve#3 step 8 (/thinkbigger): the close stated on the PEER'S curve object ⟨0,0,0,-1,0⟩, so its wall-(A)
   assembly snaps straight in. -/
theorem E32R_LFunction_eq :
    E32R.E.LFunction = (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction := rfl

theorem E32_weakBSD_of_two_walls' (c : ℂ)
    (hA : ∀ n : ℕ, (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction n = hc n)
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_two_walls c (fun n => by rw [E32R_LFunction_eq]; exact hA n) hB

#print axioms E32_weakBSD_of_two_walls'

/-! /solve run 5 step 4 (/thinkbigger): THE BRIDGE, every prime at once. For v = (p) in ℤ, the
maximal ideal of adicCompletionIntegers ℚ v is (p). Composes s4k19 (generalised), s5j3, s5t2. -/
open IsDedekindDomain WithZero IsDiscreteValuationRing

theorem irreducible_of_val_exp_neg_one {O : Type*} [CommRing O] [IsDomain O]
    (w : O →* ℤᵐ⁰) (hle : ∀ x, w x ≤ 1) (hunit : ∀ x, IsUnit x ↔ w x = 1)
    {ϖ : O} (h : w ϖ = exp (-1 : ℤ)) : Irreducible ϖ := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := (hunit ϖ).1 hu
    rw [h] at this
    exact absurd (exp_injective (this.trans exp_zero.symm)) (by norm_num)
  · have hm : w a * w b = exp (-1 : ℤ) := by rw [← map_mul, ← hab, h]
    have ha0 : w a ≠ 0 := by intro h0; rw [h0, zero_mul] at hm; exact exp_ne_zero hm.symm
    have hb0 : w b ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact exp_ne_zero hm.symm
    rw [← exp_log ha0, ← exp_log hb0, ← exp_add] at hm
    have hs := exp_injective hm
    have la : log (w a) ≤ 0 := by
      have := hle a; rw [← exp_log ha0, ← exp_zero] at this; exact exp_le_exp.1 this
    have lb : log (w b) ≤ 0 := by
      have := hle b; rw [← exp_log hb0, ← exp_zero] at this; exact exp_le_exp.1 this
    rcases (show log (w a) = 0 ∨ log (w b) = 0 by omega) with h0 | h0
    · left; rw [hunit, ← exp_log ha0, h0, exp_zero]
    · right; rw [hunit, ← exp_log hb0, h0, exp_zero]

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem completion_val_gen {p : ℤ} (hp : p ≠ 0) (hv : v.asIdeal = Ideal.span {(p : NumberField.RingOfIntegers ℚ)}) :
    Valued.v (p : v.adicCompletion ℚ) = exp (-1 : ℤ) := by
  have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (p : NumberField.RingOfIntegers ℚ)
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hp) hv] at h
  simpa using h

theorem completion_maximalIdeal_eq {p : ℤ} (hp : p ≠ 0) (hv : v.asIdeal = Ideal.span {(p : NumberField.RingOfIntegers ℚ)}) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {(p : v.adicCompletionIntegers ℚ)} := by
  have hI := HeightOneSpectrum.adicCompletionIntegers.integers ℚ v
  let w : v.adicCompletionIntegers ℚ →* ℤᵐ⁰ :=
    { toFun := fun x => Valued.v (x : v.adicCompletion ℚ)
      map_one' := by simp
      map_mul' := by intro x y; simp }
  refine (irreducible_of_val_exp_neg_one w (fun x => hI.2 x)
    (fun x => hI.isUnit_iff_valuation_eq_one) ?_).maximalIdeal_eq
  show Valued.v ((p : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) = _
  simpa using completion_val_gen v hp hv

/-! /solve run 5 step 5 (/jspace): Mathlib's OWN DVR valuation at the 2-adic place: v(2) = exp(-1). -/
theorem dvr_val_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 2) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((2 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((2 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((2 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((2 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

/-! /solve run 5 step 6 (/thinkbigger): the UNIT half at every prime. An integer outside v has
DVR valuation 1 in the completion - 3 at (2), 64 at every odd p. -/
theorem dvr_val_unit {s : ℤ} (hs : (s : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
  have hI := HeightOneSpectrum.adicCompletionIntegers.integers ℚ v
  have hval : Valued.v ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (s : NumberField.RingOfIntegers ℚ)
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff.2 hs] at h
    simpa using h
  have hu : IsUnit ((s : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [hI.isUnit_iff_valuation_eq_one]
    convert hval using 2
    norm_cast
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((s : ℤ) : v.adicCompletionIntegers ℚ)
  rw [HeightOneSpectrum.intValuation_eq_one_iff.2 (by
    intro hm; exact (IsLocalRing.mem_maximalIdeal _).1 hm hu)] at h
  convert h using 2
  norm_cast


/-! /solve run 4 step 17 (/jspace): E32's invariants at 2 in valuation form. For y² = x³ - x,
Δ = 64 = 2⁶ and c₄ = 48 = 2⁴·3. Any valuation with v(2) = exp(-1), v(3) = 1 gives
v(Δ) = exp(-6), v(c₄) = exp(-4): exactly the hypotheses of s4j15 / s4t16. -/

open WithZero

def E32Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

theorem E32Q_Δ : E32Q.Δ = 64 := by
  simp [E32Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem E32Q_c₄ : E32Q.c₄ = 48 := by
  simp [E32Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

theorem vals_of_two {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (h2 : v 2 = exp (-1 : ℤ))
    (h3 : v 3 = 1) : v 64 = exp (-6 : ℤ) ∧ v 48 = exp (-4 : ℤ) := by
  constructor
  · rw [show (64 : K) = 2 ^ 6 by norm_num, map_pow, h2, ← WithZero.exp_nsmul]; norm_num
  · rw [show (48 : K) = 2 ^ 4 * 3 by norm_num, map_mul, map_pow, h2, h3, mul_one,
      ← WithZero.exp_nsmul]; norm_num

section red

/-! /solve run 4 step 15 (/jspace): wire the value-group core into Mathlib's reduction types.
If v(W.Δ) = exp(-6) (E32 at 2: Δ = 64 = 2⁶), NO model C•W has unit discriminant, so Mathlib's minimal
model never has good reduction there. -/

open WithZero IsDedekindDomain IsDiscreteValuationRing

theorem pow12_ne_exp6 (x : ℤᵐ⁰) : x ^ 12 ≠ exp (6 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (6 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem valuation_Δ_variableChange_ne_one (W : WeierstrassCurve K)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (C : WeierstrassCurve.VariableChange K) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ ≠ 1 := by
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hW]
  intro h
  apply pow12_ne_exp6 (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ))
  have h6 : exp (-6 : ℤ) * exp (6 : ℤ) = (1 : ℤᵐ⁰) := by
    rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 12 *
        (exp (-6 : ℤ) * exp (6 : ℤ)) := by rw [h6, mul_one]
    _ = exp (6 : ℤ) := by rw [← mul_assoc, h, one_mul]

theorem not_hasGoodReduction_minimal (W : WeierstrassCurve K)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ)) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  exact valuation_Δ_variableChange_ne_one R W hW _ h.goodReduction

/-! /solve run 4 step 16 (/thinkbigger): NOT MULTIPLICATIVE. With v(Δ)=exp(-6), v(c₄)=exp(-4):
a unit c₄' = u⁻⁴c₄ forces v(u⁻¹)⁴ = exp 4, so v(Δ') = v(u⁻¹)¹²·exp(-6) = exp 6, never < 1. -/
theorem not_mult_of_vals (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-4 : ℤ))
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) :
    ¬ HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ < 1 := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hΔ]
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ)
  have hx4 : x ^ 4 = exp (4 : ℤ) := by
    have e : exp (-4 : ℤ) * exp (4 : ℤ) = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
    calc x ^ 4 = x ^ 4 * (exp (-4 : ℤ) * exp (4 : ℤ)) := by rw [e, mul_one]
      _ = (x ^ 4 * exp (-4 : ℤ)) * exp (4 : ℤ) := by rw [mul_assoc]
      _ = exp (4 : ℤ) := by rw [hc', one_mul]
  have hx12 : x ^ 12 = exp (12 : ℤ) := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, hx4, ← WithZero.exp_nsmul]; norm_num
  rw [hx12, ← WithZero.exp_add]
  norm_num
  rw [← WithZero.exp_zero]
  exact WithZero.exp_le_exp.2 (by norm_num)

theorem not_hasMultiplicativeReduction_minimal (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-4 : ℤ)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := by
  intro h
  exact not_mult_of_vals R W hΔ hc _ h.multiplicativeReduction h.badReduction
end red

/-! /solve run 5 step 7 kbk round 1: E32 at the 2-adic place, in Mathlib's own reduction types. -/
theorem E32_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have hv2 := vals_of_two _ (dvr_val_two v hv) h3
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E32Q_Δ, E32Q_c₄, map_ofNat]
  exact hv2

theorem E32_not_good_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((E32Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) :=
  not_hasGoodReduction_minimal _ _ (E32_vals_at_two v hv).1

theorem E32_not_mult_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    ¬ ((E32Q.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) :=
  not_hasMultiplicativeReduction_minimal _ _ (E32_vals_at_two v hv).1 (E32_vals_at_two v hv).2

section addv

/-! /solve run 4 step 12 (/thinkbigger): the BAD-PRIME branch. Mathlib's localPolynomial is 1 at
additive reduction (neither good nor multiplicative), so the local Euler factor is zero on q^k, k ≥ 1:
a(2^k) = 0 for E32 at 2, the recursion with c = 0. -/

open PowerSeries (invOfUnit constantCoeff)

theorem WeierstrassCurve.localPolynomial_of_additive (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hm : ¬ (W.minimal R).HasMultiplicativeReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R) :
    W.localPolynomial R = 1 := by
  unfold WeierstrassCurve.localPolynomial
  simp [hg, hm, hs]

theorem WeierstrassCurve.localEulerFactor_ppow_of_additive (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hm : ¬ (W.minimal R).HasMultiplicativeReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (k : ℕ) (hk : 1 ≤ k) :
    W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ k) = 0 := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_pow hq,
    WeierstrassCurve.localPolynomial_of_additive R W hg hm hs]
  have : invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1 = 1 := by
    rw [Polynomial.coe_one]
    have h := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    simpa using h
  rw [this, PowerSeries.coeff_one, if_neg (by omega)]
end addv

/-! /solve run 5 step 8 (/thinkbigger): E32's LOCAL EULER FACTOR at the 2-adic place vanishes on q^k. -/
theorem E32_localEulerFactor_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hq : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) (k : ℕ) (hk : 1 ≤ k) :
    (E32Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  WeierstrassCurve.localEulerFactor_ppow_of_additive _ _ (E32_not_good_at_two v hv)
    (E32_not_mult_at_two v hv) (fun h => E32_not_mult_at_two v hv h.toHasMultiplicativeReduction)
    hq k hk

theorem card_residueField_adicCompletionIntegers_rat :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv]
  haveI : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-! /solve run 5 step 10 (/thinkbigger): no hypotheses left - E32's local factor at the 2-adic place,
unconditionally, on 𝓞 ℚ. -/
theorem E32_localEulerFactor_two' (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (k : ℕ) (hk : 1 ≤ k) :
    (E32Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  E32_localEulerFactor_two v hv (by
    rw [card_residueField_adicCompletionIntegers_rat]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

section api

/-! # First API for `WeierstrassCurve.LFunction` (Mathlib: AlgebraicGeometry/EllipticCurve/LFunction.lean)
Local Euler factor lemmas: good-reduction polynomial, first coefficient = q + 1 - #W~(k), value 1 at n = 1,
vanishing off powers of q. Consolidated from /solve weakBSD shots k7r1, js9, tb10, imp11. -/

open Polynomial Classical
open PowerSeries (invOfUnit constantCoeff)

namespace WeierstrassCurve

theorem localPolynomial_of_good (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R =
      1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1
              - Nat.card ((W.minimal R).reduction R).toAffine.Point) * X
        + C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  unfold localPolynomial
  simp only [h, if_true]


theorem coeff_one_inv_quad (a q : ℤ) :
    PowerSeries.coeff 1 (invOfUnit ((1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2) 1) = a := by
  set f : PowerSeries ℤ := (1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2 with hf
  have hc : constantCoeff f = ((1 : ℤˣ) : ℤ) := by simp [hf]
  have h := PowerSeries.mul_invOfUnit f 1 hc
  set g := invOfUnit f 1
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_singleton, Finset.sum_map] at h0 h1
  simp [hf, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow] at h0 h1
  rw [h0, PowerSeries.coeff_mul_X_pow'] at h1
  simp at h1
  linarith

theorem coeff_one_inv_quad_poly (a q : ℤ) :
    PowerSeries.coeff 1 (invOfUnit (((1 : ℤ[X]) - Polynomial.C a * Polynomial.X
      + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) = a := by
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  exact coeff_one_inv_quad a q

theorem localEulerFactor_apply_card_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasGoodReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R)) =
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1
        - Nat.card ((W.minimal R).reduction R).toAffine.Point := by
  unfold localEulerFactor localPowerSeries
  have key := ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq
    (invOfUnit (↑(W.localPolynomial R) : PowerSeries ℤ) 1) 1
  rw [pow_one] at key
  rw [key]
  unfold localPolynomial
  simp only [h, if_true]
  exact coeff_one_inv_quad_poly _ _


theorem localEulerFactor_apply_one (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : W.localEulerFactor R 1 = 1 := by
  unfold localEulerFactor localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_one]
  simp


theorem localEulerFactor_apply_of_not_pow (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (n : ℕ)
    (hn : ¬ ∃ k, Nat.card (IsLocalRing.ResidueField R) ^ k = n) :
    W.localEulerFactor R n = 0 := by
  unfold localEulerFactor
  rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]
  rfl

end WeierstrassCurve

-- ===== from k14.lean =====

/-! /solve step 13, kbk rapid round 1: global half, finite core.
For arithmetic functions with value 1 at n = 1, the p-th coefficient of a finite product is the
sum of the p-th coefficients (p prime). Feeds the Euler product at p. -/

open ArithmeticFunction

theorem mul_apply_prime_of_one {f g : ArithmeticFunction ℤ} (hf : f 1 = 1) (hg : g 1 = 1)
    {p : ℕ} (hp : p.Prime) : (f * g) p = f p + g p := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.Prime.divisors hp,
    Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos, hf, hg]
  ring

theorem prod_apply_one_of_one {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (h1 : ∀ i, f i 1 = 1) : (∏ i ∈ s, f i) 1 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, mul_apply, Nat.divisorsAntidiagonal_one]; simp [h1, ih]

theorem prod_apply_prime_of_one {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) :
    (∏ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_apply_prime_of_one (h1 a) (prod_apply_one_of_one s f h1) hp,
      ih, Finset.sum_insert ha]

/-- Global step (abstract): if the Euler product is well-behaved and every factor but `i0` vanishes at
the prime `p`, the Euler product's `p`-th coefficient is the `i0` factor's. -/
theorem eulerProduct_apply_prime_single {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) (i0 : ι) (h0 : ∀ i, i ≠ i0 → f i p = 0) :
    eulerProduct f p = f i0 p := by
  classical
  obtain ⟨s, hs, hsub⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf p).and
    (Filter.eventually_ge_atTop ({i0} : Finset ι))).exists
  rw [← hs, prod_apply_prime_of_one s f h1 hp,
    Finset.sum_eq_single i0 (fun i _ hi => h0 i hi) (fun h => absurd (hsub (Finset.mem_singleton_self i0)) h)]

-- ===== from tb16.lean =====

/-! /solve step 16 (/thinkbigger) shot: the cofinite hypothesis of `tendsTo_eulerProduct_of_tendsTo`
follows from residue sizes going to infinity: if for every n only finitely many factors have q_i <= n,
and every q_i > 1, the family of local factors is cofinitely trivial at every n. -/

namespace WeierstrassCurve
theorem localEulerFactor_apply_of_lt (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (n : ℕ)
    (hn : n < Nat.card (IsLocalRing.ResidueField R)) :
    W.localEulerFactor R n = (1 : ArithmeticFunction ℤ) n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp
    · unfold localEulerFactor localPowerSeries
      rw [ArithmeticFunction.ofPowerSeries_apply_one]; simp
  · have hnp : ¬ ∃ k, Nat.card (IsLocalRing.ResidueField R) ^ k = n := by
      rintro ⟨k, rfl⟩
      rcases k with _ | k
      · simp at h
      · exact absurd hn (not_lt.mpr (Nat.le_self_pow (Nat.succ_ne_zero k) _))
    unfold localEulerFactor
    rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hnp]
    simp [ArithmeticFunction.one_apply, show n ≠ 1 by omega]


theorem cofinite_trivial_of_card_tendsto {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, IsDiscreteValuationRing (R i)] (K : ι → Type*) [∀ i, Field (K i)]
    [∀ i, Algebra (R i) (K i)] [∀ i, IsFractionRing (R i) (K i)] (W : ∀ i, WeierstrassCurve (K i))
    (hq : ∀ i, 1 < Nat.card (IsLocalRing.ResidueField (R i)))
    (hfin : ∀ n : ℕ, {i | Nat.card (IsLocalRing.ResidueField (R i)) ≤ n}.Finite) (n : ℕ) :
    ∀ᶠ i in Filter.cofinite, (W i).localEulerFactor (R i) n = (1 : ArithmeticFunction ℤ) n := by
  refine (hfin n).subset ?_ |> fun h => Filter.eventually_cofinite.mpr h
  intro i hi
  simp only [Set.mem_setOf_eq] at hi ⊢
  by_contra hlt
  exact hi (localEulerFactor_apply_of_lt (R i) (W i) (hq i) n (not_le.mp hlt))

end WeierstrassCurve

-- ===== from tb18.lean =====

/-! /solve step 18 (/thinkbigger) shot at the last wall, over ℚ: the residue field of the completed
integers at v has exactly p = primesEquiv v elements. Route: Mathlib's padicIntEquiv (v-adic integers
≃ ℤ_[p]) carries the residue field; ℤ_[p] has residue field ZMod p. -/

end api

section lift

/-! /solve run 4 step 8 (/thinkbigger): the GLOBAL lift at prime powers. If g is trivial on the
powers of p (g 1 = 1, g(p^j) = 0 for j ≥ 1), then (f * g)(p^k) = f(p^k). Iterated over the Euler
product, only the factor at p survives on powers of p. -/

open ArithmeticFunction

theorem mul_apply_ppow_of_trivial {f g : ArithmeticFunction ℤ} {p : ℕ} (hp : p.Prime)
    (hg1 : g 1 = 1) (hg : ∀ j, 1 ≤ j → g (p ^ j) = 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply, Finset.sum_eq_single (p ^ k, 1)]
  · simp [hg1]
  · rintro ⟨a, b⟩ hab hne
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have hb : b ∣ p ^ k := ⟨a, by rw [← hab.1]; ring⟩
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hb
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exfalso; apply hne; simp at hab; simp [hab.1]
    · simp [hg j hj]
  · intro h; exfalso; apply h
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by ring, pow_ne_zero _ hp.ne_zero⟩

/-! /solve run 4 step 10 (/thinkbigger): the PRODUCT lift. A finite product of functions trivial on
p-powers is trivial on p-powers; so on p^k a finite Euler product equals its p-factor. -/

theorem prod_trivial_ppow {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ) {p : ℕ}
    (hp : p.Prime) (h1 : ∀ i ∈ s, f i 1 = 1) (ht : ∀ i ∈ s, ∀ j, 1 ≤ j → f i (p ^ j) = 0) :
    (∏ i ∈ s, f i) 1 = 1 ∧ ∀ j, 1 ≤ j → (∏ i ∈ s, f i) (p ^ j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j hj => by
      simp [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt).ne']⟩
  | insert a s ha ih =>
    obtain ⟨ih1, iht⟩ := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    refine ⟨?_, fun j hj => ?_⟩
    · have := mul_apply_ppow_of_trivial (f := f a) hp ih1 iht 0
      simpa using this.trans (by simpa using h1 a (Finset.mem_insert_self a s))
    · rw [mul_apply_ppow_of_trivial hp ih1 iht j]
      exact ht a (Finset.mem_insert_self a s) j hj

theorem prod_apply_ppow_single {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) {i0 : ι} (hi0 : i0 ∈ s)
    (h1 : ∀ i, f i 1 = 1) (ht : ∀ i, i ≠ i0 → ∀ j, 1 ≤ j → f i (p ^ j) = 0) (k : ℕ) :
    (∏ i ∈ s, f i) (p ^ k) = f i0 (p ^ k) := by
  rw [← Finset.mul_prod_erase s f hi0]
  obtain ⟨t1, tt⟩ := prod_trivial_ppow (s.erase i0) f hp (fun i _ => h1 i)
    (fun i hi => ht i (Finset.ne_of_mem_erase hi))
  exact mul_apply_ppow_of_trivial hp t1 tt k

/-! /solve run 4 step 11 (/impossible): the GLOBAL Euler-product lift at prime powers. -/
theorem eulerProduct_apply_ppow_single {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (h1 : ∀ i, f i 1 = 1) {p : ℕ} (hp : p.Prime) (i0 : ι)
    (ht : ∀ i, i ≠ i0 → ∀ j, 1 ≤ j → f i (p ^ j) = 0) (k : ℕ) :
    eulerProduct f (p ^ k) = f i0 (p ^ k) := by
  classical
  obtain ⟨s, hs, hsub⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf (p ^ k)).and
    (Filter.eventually_ge_atTop ({i0} : Finset ι))).exists
  rw [← hs]
  exact prod_apply_ppow_single s f hp (hsub (Finset.mem_singleton_self i0)) h1 ht k

end lift

/-! /solve run 5 step 11 (/impossible): THE GLOBAL BAD-PRIME COEFFICIENT. a(2^k) = 0 for E32, k ≥ 1,
in Mathlib's own WeierstrassCurve.LFunction. -/
theorem E32_LFunction_two_pow (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    E32Q.LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := E32_localEulerFactor_two' v hv k hk
    rwa [hcard v, hp2] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E32Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))


-- ===== tb10s2 =====

/-! /solve run 2, step 1 (/impossible) shot at the next wall: Mathlib's `minimal` is a `choose`, so to
use the a_p bridge on an explicit curve we must know when a given equation is ALREADY minimal.
Rung: an integral equation whose discriminant has valuation 1 is minimal (and so has good reduction). -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem isMinimal_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) : IsMinimal R W := by
  refine ⟨⟨by simpa using hW, fun j _ _ => ?_⟩⟩
  have h1 : valuation_Δ_aux R ((1 : VariableChange K) • W) = ⟨1, le_rfl⟩ := by
    rw [one_smul]; ext; rw [valuation_Δ_aux_eq_of_isIntegral, hΔ]
  show valuation_Δ_aux R (j • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W)
  rw [h1]
  exact (valuation_Δ_aux R (j • W)).2

theorem hasGoodReduction_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    @HasGoodReduction R _ _ _ K _ _ _ W := by
  haveI := isMinimal_of_valuation_Δ_eq_one R W hΔ
  exact ⟨hΔ⟩


/-- Mathlib's chosen minimal model of a curve whose given equation already has unit discriminant
also has unit discriminant: the `choose` cannot pick a worse model. -/
theorem valuation_Δ_minimal_eq_one (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ = 1 := by
  obtain ⟨C, hC⟩ := W.exists_isMinimal R
  have hmin : IsMinimal R (W.minimal R) := inferInstance
  have hint : IsIntegral R (W.minimal R) := inferInstance
  have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ ≤ 1 := by
    have := (valuation_Δ_aux R (W.minimal R)).2
    rwa [valuation_Δ_aux_eq_of_isIntegral] at this
  -- W itself is integral, reachable from W.minimal by the inverse change of variables
  set D := (W.exists_isMinimal R).choose with hD
  have hWm : W.minimal R = D • W := rfl
  have hback : D⁻¹ • W.minimal R = W := by rw [hWm, smul_smul, inv_mul_cancel, one_smul]
  have hge := hmin.val_Δ_maximal.2 (j := D⁻¹) (by show IsIntegral R (D⁻¹ • W.minimal R); rw [hback]; exact hW)
  have h1 : valuation_Δ_aux R ((D⁻¹) • W.minimal R) = ⟨1, le_rfl⟩ := by
    rw [hback]; ext; rw [valuation_Δ_aux_eq_of_isIntegral, hΔ]
  have h2 : valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) =
      ⟨IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ, hle⟩ := by
    rw [one_smul]; ext; rw [valuation_Δ_aux_eq_of_isIntegral]
  have key : valuation_Δ_aux R ((D⁻¹) • W.minimal R) ≤
      valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) := by
    by_contra hcon
    push_neg at hcon
    have := hge hcon.le
    exact absurd (lt_of_lt_of_le hcon this) (lt_irrefl _)
  rw [h1, h2] at key
  exact le_antisymm hle (by simpa using key)

end WeierstrassCurve

-- ===== s2r5 =====

/-! /solve run 2 step 5 (/jspace) shot at the last link. If W and C • W both have discriminant valuation 1,
the scaling u of C has valuation 1: u is a unit of R, so C reduces mod the maximal ideal and the
point-count invariance (s2r4) applies to the reductions. Driven by Mathlib's `variableChange_Δ`. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem valuation_u_eq_one_of_both_unit_disc (W : WeierstrassCurve K) (C : VariableChange K)
    (hW : valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : valuation K (maximalIdeal R) (C • W).Δ = 1) :
    valuation K (maximalIdeal R) (C.u : K) = 1 := by
  rw [variableChange_Δ, map_mul, hW, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hCW
  have h12 : (valuation K (maximalIdeal R) (C.u : K)) ^ 12 = 1 := by
    have := congrArg (·⁻¹) hCW
    simpa [inv_pow] using this
  set v := valuation K (maximalIdeal R) (C.u : K)
  rcases lt_trichotomy v 1 with h | h | h
  · exact absurd h12 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
  · exact h
  · exact absurd h12 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
end WeierstrassCurve

-- ===== tb8s2 =====

/-! /solve run 2, step 7 kbk rapid round 1: general integrality of the shift s between two integral models.
If W and C • W are both integral, v(u) = 1 and 2 is a unit (p odd), then v(s) ≤ 1.
Silverman VII.1.3(d), first coordinate, from Mathlib's `variableChange_a₁`. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

local notation "v" => valuation K (maximalIdeal R)

theorem valuation_a₁_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₁ ≤ 1 := by
  rw [← integralModel_a₁_eq R W]
  exact valuation_le_one _ _

theorem valuation_s_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.s ≤ 1 := by
  have key : (2 : K) * C.s = (C.u : K) * (C • W).a₁ - W.a₁ := by
    rw [variableChange_a₁]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₁ + 2 * C.s) * this
  have hle : v ((2 : K) * C.s) ≤ 1 := by
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (valuation_a₁_le_one R W))
    rw [map_mul, hu, one_mul]
    exact valuation_a₁_le_one R (C • W)
  rwa [map_mul, h2, one_mul] at hle


theorem valuation_a₂_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₂ ≤ 1 := by
  rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _

theorem valuation_a₃_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₃ ≤ 1 := by
  rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _

theorem valuation_r_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) : v C.r ≤ 1 := by
  have hs := valuation_s_le_one R W C hu h2
  have key : (3 : K) * C.r = (C.u : K) ^ 2 * (C • W).a₂ - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
    rw [variableChange_a₂]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K)) * this
  have hle : v ((3 : K) * C.r) ≤ 1 := by
    rw [key]
    have hA : v ((C.u : K) ^ 2 * (C • W).a₂) ≤ 1 := by
      rw [map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₂_le_one R (C • W)
    have hB : v (W.a₂) ≤ 1 := valuation_a₂_le_one R W
    have hC : v (C.s * W.a₁) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hs (valuation_a₁_le_one R W)
    have hD : v (C.s ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le' hs
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le hA hB)) hC)) hD)
  rwa [map_mul, h3, one_mul] at hle

theorem valuation_t_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) : v C.t ≤ 1 := by
  have hr := valuation_r_le_one R W C hu h2 h3
  have key : (2 : K) * C.t = (C.u : K) ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ := by
    rw [variableChange_a₃]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₃ + C.r * W.a₁ + 2 * C.t) *
      (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K) + ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 2) * this
  have hle : v ((2 : K) * C.t) ≤ 1 := by
    rw [key]
    have hA : v ((C.u : K) ^ 3 * (C • W).a₃) ≤ 1 := by
      rw [map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₃_le_one R (C • W)
    have hC : v (C.r * W.a₁) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hr (valuation_a₁_le_one R W)
    exact (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le hA (valuation_a₃_le_one R W))) hC)
  rwa [map_mul, h2, one_mul] at hle

end WeierstrassCurve

-- ===== js9s2 =====

/-! /solve run 2 step 9 (/jspace) shot. Anomaly: `integralModel` is a `choose`, but the lift of an integral
curve is UNIQUE because R → K is injective (fraction field). So the choice can never matter, and Mathlib's
`map_variableChange` carries an integral change of variables straight through reduction. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Any integral lift equals the chosen `integralModel`. -/
theorem integralModel_eq_of_baseChange (W : WeierstrassCurve K) [IsIntegral R W]
    (W' : WeierstrassCurve R) (h : W'⁄K = W) : integralModel R W = W' := by
  have hinj := IsFractionRing.injective R K
  have e := (baseChange_integralModel_eq R W).trans h.symm
  ext <;> apply hinj
  · exact congrArg WeierstrassCurve.a₁ e
  · exact congrArg WeierstrassCurve.a₂ e
  · exact congrArg WeierstrassCurve.a₃ e
  · exact congrArg WeierstrassCurve.a₄ e
  · exact congrArg WeierstrassCurve.a₆ e

/-- An integral change of variables commutes with taking integral models. -/
theorem integralModel_variableChange (W' : WeierstrassCurve R) (C' : VariableChange R)
    [IsIntegral R ((C'.map (algebraMap R K)) • (W'⁄K))] :
    integralModel R ((C'.map (algebraMap R K)) • (W'⁄K)) = C' • W' := by
  apply integralModel_eq_of_baseChange
  exact (map_variableChange W' C' (algebraMap R K)).symm

end WeierstrassCurve

-- ===== s2r2 =====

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

-- ===== s2r4 =====

/-! /solve run 2 step 3 (/jspace) shot. Anomaly: Mathlib's `minimal` is a `choose`, and Mathlib has NO map of
affine points under a change of variables (grep of VariableChange.lean: no `Point`). Build it at the
equation level over a field: (x, y) ↦ (u²x + r, u³y + s u² x + t) sends solutions of C • W to solutions
of W, and back. -/

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

theorem equation_variableChange_iff (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r)
        (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.equation_iff, variableChange_def, Units.val_inv_eq_inv_val]
  constructor <;> intro h
  · field_simp at h
    linear_combination h
  · field_simp
    linear_combination h

/-- The affine change of coordinates behind a change of variables, as a bijection of the plane. -/
noncomputable def VariableChange.planeEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun xy := (C.u ^ 2 * xy.1 + C.r, C.u ^ 3 * xy.2 + C.s * C.u ^ 2 * xy.1 + C.t)
  invFun XY := ((XY.1 - C.r) / C.u ^ 2,
    (XY.2 - C.s * C.u ^ 2 * ((XY.1 - C.r) / C.u ^ 2) - C.t) / C.u ^ 3)
  left_inv xy := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp <;> field_simp <;> ring
  right_inv XY := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp <;> field_simp <;> ring

theorem card_solutions_variableChange :
    Nat.card {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
  Nat.card_congr (Equiv.subtypeEquiv C.planeEquiv
    (fun xy => equation_variableChange_iff W C xy.1 xy.2))

end WeierstrassCurve

section tb14

/-! /solve run 2 step 14 (/thinkbigger) shot: the lifting lemma that packages C as a VariableChange over R.
An element of K with valuation ≤ 1 lifts to R; with valuation exactly 1 it lifts to a unit of R. -/

open IsDedekindDomain IsDiscreteValuationRing

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_lift_of_valuation_le_one (x : K)
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  exact exists_lift_of_le_one hx

theorem exists_unit_lift_of_valuation_eq_one (x : K)
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x = 1) :
    ∃ u : Rˣ, algebraMap R K u = x := by
  obtain ⟨r, hr⟩ := exists_lift_of_valuation_le_one R x hx.le
  have hval : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K r) = 1 := by rw [hr, hx]
  have hunit : IsUnit r := by
    by_contra hnu
    have hmem : r ∈ (maximalIdeal R).asIdeal := by
      simpa [maximalIdeal] using (IsLocalRing.mem_maximalIdeal r).2 hnu
    have := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) (maximalIdeal R) r).2 hmem
    rw [hval] at this
    exact lt_irrefl _ this
  exact ⟨hunit.unit, by simpa using hr⟩
end tb14

/-! ## The join, step 1: Mathlib's choose'd change of variables to the minimal model is the image of an
INTEGRAL change of variables C' over R (u unit, r s t integral), at residue characteristic >= 5. -/

section JoinLift
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_integral_variableChange (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r (valuation_r_le_one R W C hu h2 h3)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one R W C hu h2 h3)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

end JoinLift

/-! ## The join, step 2: reduction commutes with an integral change of variables. -/

section JoinReduce
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem reduction_variableChange_eq (W' : WeierstrassCurve R) (C' : VariableChange R)
    [IsMinimal R ((C'.map (algebraMap R K)) • (W'⁄K))] :
    ((C'.map (algebraMap R K)) • (W'⁄K)).reduction R =
      (C'.map (IsLocalRing.residue R)) • (W'.map (IsLocalRing.residue R)) := by
  unfold reduction
  rw [integralModel_variableChange]
  exact (map_variableChange W' C' (IsLocalRing.residue R)).symm

end JoinReduce

/-! /solve run 2 step 20 (/thinkbigger): the composition. Any minimal model C•(W'/K) of an integral
curve with unit discriminant reduces to a curve with the SAME number of affine points as W' mod p. -/
section JoinCount
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem card_reduction_minimal_eq (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        ((C • (W'⁄K)).reduction R).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W'.map (IsLocalRing.residue R)).toAffine.Equation xy.1 xy.2} := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange R (W'⁄K) C hW hCW h2 h3
  rw [reduction_variableChange_eq R W' C']
  exact card_solutions_variableChange _ _

/-! /winner push: the same equality at the level of the Point type the a_p bridge reads. -/
theorem card_point_reduction_minimal_eq (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    card_reduction_minimal_eq R W' C hW hCW h2 h3]

/-! The chosen model: Mathlib's own `(W'⁄K).minimal R`, the object inside `E.LFunction`. -/
theorem card_point_minimal_reduction (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1)
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) (3 : K) = 1) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_minimal_eq R W' (exists_isMinimal R (W'⁄K)).choose hW
    (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2 h3
end JoinCount

/-! /solve run 5 step 12 (/thinkbigger): GOOD REDUCTION AT EVERY ODD PLACE, one theorem. -/
instance E32_isIntegral :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (E32Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -1, 0⟩, by
    ext <;> simp [E32Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩

theorem E32_good_at_odd (hv : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((E32Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have h64 : ((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    apply hv
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
    exact v.isPrime.mem_of_pow_mem 6 this
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (E32Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E32Q_Δ, map_ofNat]
    have := dvr_val_unit v h64
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

section rec

/-! /solve run 4 step 7 kbk round 1: the LOCAL recursion. The power series inverse of
1 - aT + qT² has coefficients c with c(k+2) = a c(k+1) - q c(k). Pushed through ofPowerSeries this is
the prime-power recursion of E.LFunction at a good prime. -/

open PowerSeries (invOfUnit constantCoeff)

theorem coeff_inv_quad_rec (a q : ℤ) (k : ℕ) :
    let g := invOfUnit ((1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2) 1
    PowerSeries.coeff (k + 2) g = a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro g
  set f : PowerSeries ℤ := (1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2 with hf
  have hc : constantCoeff f = ((1 : ℤˣ) : ℤ) := by simp [hf]
  have h := PowerSeries.mul_invOfUnit f 1 hc
  have hexp : f * g = g - PowerSeries.C a * (PowerSeries.X * g)
      + PowerSeries.C q * (PowerSeries.X ^ 2 * g) := by rw [hf]; ring
  have hk := congrArg (PowerSeries.coeff (k + 2)) h
  rw [hexp] at hk
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one] at hk
  rw [show k + 2 = (k + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul'] at hk
  simp at hk
  linarith
end rec

/-! /solve run 5 step 13 kbk round 1: the GOOD-PLACE local recursion, any curve, any DVR. -/
theorem WeierstrassCurve.localEulerFactor_rec_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasGoodReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (k : ℕ) :
    let q := Nat.card (IsLocalRing.ResidueField R)
    let a : ℤ := (q : ℤ) + 1 - Nat.card ((W.minimal R).reduction R).toAffine.Point
    W.localEulerFactor R (q ^ (k + 2)) =
      a * W.localEulerFactor R (q ^ (k + 1)) - (q : ℤ) * W.localEulerFactor R (q ^ k) := by
  intro q a
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq]
  rw [WeierstrassCurve.localPolynomial_of_good R W h]
  have key := coeff_inv_quad_rec a (q : ℤ) k
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  exact key

/-! /solve run 5 step 14 (/thinkbigger): EVERY curve over ℚ, EVERY place: the global coefficient at
p^n IS the local Euler factor at that place. -/
theorem WeierstrassCurve.LFunction_ppow_eq_local (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℕ) :
    E.LFunction ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ n) =
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
        (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ n) := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hp := (Rat.HeightOneSpectrum.primesEquiv v).2
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht n, hcard v]
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ m
    intro m'
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m'}.Finite :=
      ((Set.finite_Iic m').preimage (Subtype.val_injective.injOn))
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
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣
        (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h2))

/-- THE GLOBAL HECKE RECURSION at every good prime, every elliptic curve over ℚ. -/
theorem WeierstrassCurve.LFunction_rec_of_good (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)) (k : ℕ) :
    let p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) := by
  intro p
  have h1 := WeierstrassCurve.LFunction_ppow_eq_local E v 1
  rw [pow_one] at h1
  rw [WeierstrassCurve.LFunction_ppow_eq_local, WeierstrassCurve.LFunction_ppow_eq_local,
    WeierstrassCurve.LFunction_ppow_eq_local, h1, pow_one]
  have hq : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by
    rw [card_residueField_adicCompletionIntegers_rat]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  have hp : (p : ℤ) = (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) := by
    rw [card_residueField_adicCompletionIntegers_rat]
  rw [hp, WeierstrassCurve.localEulerFactor_apply_card_of_good _ _ hgood hq]
  exact WeierstrassCurve.localEulerFactor_rec_of_good _ _ hgood hq k

section place
/-! /solve run 5 step 15 (/jspace): PRIME -> PLACE. For a place v of NumberField.RingOfIntegers ℚ with primesEquiv v = p:
v.asIdeal = (p), and an integer n is in v iff p ∣ n. Removes every ideal hypothesis from the E32 chain. -/
open IsDedekindDomain

theorem place_asIdeal_eq (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    v.asIdeal = Ideal.span {(((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) : NumberField.RingOfIntegers ℚ)} := by
  set e := Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)
  have h := Rat.HeightOneSpectrum.span_natGenerator v
  have h2 : v.asIdeal = (v.asIdeal.map e).map e.symm := by
    first
      | (rw [Ideal.map_symm]; exact (Ideal.comap_map_of_bijective _ e.bijective).symm)
      | (ext x; simp [Ideal.mem_map_of_equiv])
      | (ext x; constructor
         · intro hx; exact Ideal.mem_map_of_mem _ (by simpa using Ideal.mem_map_of_mem (e : NumberField.RingOfIntegers ℚ →+* ℤ) hx)
         · intro hx; simpa using hx)
  rw [h2, ← h, Ideal.map_span, Set.image_singleton]
  congr 2
  rw [RingEquiv.symm_apply_eq]
  simp
  rfl

theorem int_mem_place_iff (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℤ) :
    (n : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal ↔ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ n := by
  rw [place_asIdeal_eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have := congrArg Rat.ringOfIntegersEquiv hc
    simp only [map_mul, map_intCast] at this
    exact ⟨_, this⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by push_cast; ring⟩
end place

/-! /solve run 5 step 16 (/thinkbigger): E32's side of wall (A), EVERY PRIME. -/
theorem E32_LFunction_ppow_zero (k : ℕ) (hk : 1 ≤ k) : E32Q.LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact E32_LFunction_two_pow v hv hp2 k hk

theorem E32_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    E32Q.LFunction (p ^ (k + 2)) =
      E32Q.LFunction p * E32Q.LFunction (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * E32Q.LFunction (p ^ k) := by
  by_cases h2 : p = 2
  · subst h2
    have a := E32_LFunction_ppow_zero (k + 2) (by omega)
    have b := E32_LFunction_ppow_zero (k + 1) (by omega)
    rw [a, b]; simp
  · rw [if_neg h2]
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      rw [int_mem_place_iff, hpv]
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast hd)
      exact h2 this
    have := WeierstrassCurve.LFunction_rec_of_good E32Q v (E32_good_at_odd v hodd) k
    simpa only [hpv] using this

section mult
open ArithmeticFunction
theorem isMultiplicative_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ i, (f i).IsMultiplicative) : (∏ i ∈ s, f i).IsMultiplicative := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiplicative_one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (hf a).mul ih

theorem isMultiplicative_eulerProduct {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ n, ∀ᶠ i in Filter.cofinite, f i n = (1 : ArithmeticFunction ℤ) n)
    (hm : ∀ i, (f i).IsMultiplicative) : (eulerProduct f).IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · obtain ⟨s, hs⟩ := (tendsTo_eulerProduct_of_tendsTo f hf 1).exists
    rw [← hs]; exact (isMultiplicative_finset_prod s f hm).map_one
  · obtain ⟨s, h1, h2, h3⟩ := ((tendsTo_eulerProduct_of_tendsTo f hf (m * n)).and
      ((tendsTo_eulerProduct_of_tendsTo f hf m).and (tendsTo_eulerProduct_of_tendsTo f hf n))).exists
    rw [← h1, ← h2, ← h3]
    exact (isMultiplicative_finset_prod s f hm).map_mul_of_coprime hmn

theorem isMultiplicative_of_primePow_support {f : ArithmeticFunction ℤ} {p : ℕ} (hp : p.Prime)
    (h1 : f 1 = 1) (hs : ∀ n, f n ≠ 0 → ∃ k, n = p ^ k) : f.IsMultiplicative := by
  refine ⟨h1, fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 1 with rfl | hm1
  · simp [h1]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [h1]
  -- neither is 1: both sides vanish
  have key : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 1 → b ≠ 1 → f a ≠ 0 → f b = 0 := by
    intro a b hab ha hb hfa
    by_contra hfb
    obtain ⟨i, rfl⟩ := hs a hfa
    obtain ⟨j, rfl⟩ := hs b hfb
    have hi : i ≠ 0 := by rintro rfl; simp at ha
    have hj : j ≠ 0 := by rintro rfl; simp at hb
    have := (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hi) _ _).1 hab
    have := (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hj) _ _).1 this
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
  have hprod : f m * f n = 0 := by
    by_cases hfm : f m = 0
    · simp [hfm]
    · simp [key m n hmn hm1 hn1 hfm]
  rw [hprod]
  by_contra hmn0
  obtain ⟨k, hk⟩ := hs (m * n) hmn0
  have hmd : m ∣ p ^ k := hk ▸ dvd_mul_right m n
  have hnd : n ∣ p ^ k := hk ▸ dvd_mul_left n m
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hmd
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hnd
  have ha : a ≠ 0 := by rintro rfl; simp at hm1
  have hb : b ≠ 0 := by rintro rfl; simp at hn1
  have := (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero ha) _ _).1 hmn
  have := (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hb) _ _).1 this
  exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)

/-! /solve run 4 step 5 (/jspace): the ASSEMBLY. Mathlib's L-function of every elliptic curve
over ℚ is a multiplicative arithmetic function. -/
open IsDedekindDomain in
theorem WeierstrassCurve.LFunction_isMultiplicative (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  apply _root_.isMultiplicative_eulerProduct
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    have hp : (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))).Prime := by
      rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2
    refine isMultiplicative_of_primePow_support hp
      (WeierstrassCurve.localEulerFactor_apply_one _ _) (fun n hn => ?_)
    by_contra hne
    exact hn (WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w) n
      (fun ⟨k, hk⟩ => hne ⟨k, hk.symm⟩))

#print axioms WeierstrassCurve.LFunction_isMultiplicative
end mult
section recur
open ArithmeticFunction

theorem ppow_eq_of_recursion {f g : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) {p : ℕ} (c : ℤ) (h1 : f p = g p)
    (rf : ∀ k, f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - c * f (p ^ k))
    (rg : ∀ k, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - c * g (p ^ k)) :
    ∀ k, f (p ^ k) = g (p ^ k) := by
  have key : ∀ k, f (p ^ k) = g (p ^ k) ∧ f (p ^ (k + 1)) = g (p ^ (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨by simp [hf.map_one, hg.map_one], by simpa using h1⟩
    | succ k ih => exact ⟨ih.2, by rw [rf, rg, ih.1, ih.2, h1]⟩
  exact fun k => (key k).1

theorem eq_of_recursion {f g : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (c : ℕ → ℤ) (h1 : ∀ p, p.Prime → f p = g p)
    (rf : ∀ p, p.Prime → ∀ k, f (p ^ (k + 2)) = f p * f (p ^ (k + 1)) - c p * f (p ^ k))
    (rg : ∀ p, p.Prime → ∀ k, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - c p * g (p ^ k)) :
    f = g :=
  (hf.eq_iff_eq_on_prime_powers f g hg).2 fun p k hp =>
    ppow_eq_of_recursion hf hg (c p) (h1 p hp) (rf p hp) (rg p hp) k
end recur

/-! /solve run 5 step 17 (/jspace): WALL (A) ASSEMBLY. Everything about E32 is discharged; what is left
is exactly three facts about the Hecke series hc (the race lane). -/
theorem E32_wallA (hc : ArithmeticFunction ℤ) (hm : hc.IsMultiplicative)
    (hprime : ∀ p, p.Prime → E32Q.LFunction p = hc p)
    (hrec : ∀ p, p.Prime → ∀ k, hc (p ^ (k + 2)) =
      hc p * hc (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * hc (p ^ k)) :
    ∀ n, E32Q.LFunction n = hc n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative E32Q) hm
    (fun p => if p = 2 then 0 else (p : ℤ)) hprime (fun p hp k => E32_LFunction_rec p hp k) hrec
  intro n; rw [h]



/-! /solve run 6 step 1 (/impossible): THE CLOSE, conditional on exactly the open walls.
Peer wall (A) assembly (E32 side fully discharged) + race hc + race analytic close. -/
def hcA6 : ArithmeticFunction ℤ := ⟨fun n => hc n, by decide⟩

theorem E32_weakBSD_close (c : ℂ) (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (if p = 2 then 0 else (p : ℤ)) * hcA6 (p ^ k))
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_two_walls' c (fun n => E32_wallA hcA6 hm hprime hrec n) hB

#print axioms E32_weakBSD_close

/- /solve run 6 step 2 (/thinkbigger): the close with the prime 2 DISCHARGED - hypotheses only at odd p. -/
theorem E32_weakBSD_close_odd (c : ℂ) (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k))
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  refine E32_weakBSD_close c hm (fun p hp => ?_) (fun p hp k => ?_) hB
  · by_cases h2 : p = 2
    · subst h2
      have a := E32_LFunction_ppow_zero 1 le_rfl
      rw [pow_one] at a
      rw [a]
      show (0 : ℤ) = hc 2
      rw [hc_even (by decide)]
    · exact hprime p hp h2
  · by_cases h2 : p = 2
    · subst h2
      show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hc (2 ^ k)
      rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2)]
      simp
    · rw [if_neg h2]; exact hrec p hp h2 k

#print axioms E32_weakBSD_close_odd

/- /solve run 6 step 3 (/jspace): CORRECTED analytic wall. Numerically mellin(E32K) = (1/4)·Γ(s)(π/16)^(-s)·L_hc
(ratio 0.250000000001896 at s=3), so the true normalization carries a factor 4: G(s) = 4·e^{cs}/Γ(s). -/
theorem E32_weakBSD_close4 (c : ℂ) (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k))
    (hB : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * (4 * Gnorm c s) = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  have hA : ∀ n : ℕ, E32R.E.LFunction n = hc n := by
    intro n
    rw [E32R_LFunction_eq]
    refine E32_wallA hcA6 hm (fun p hp => ?_) (fun p hp k => ?_) n
    · by_cases h2 : p = 2
      · subst h2
        have a := E32_LFunction_ppow_zero 1 le_rfl
        rw [pow_one] at a
        rw [a]; show (0 : ℤ) = hc 2; rw [hc_even (by decide)]
      · exact hprime p hp h2
    · by_cases h2 : p = 2
      · subst h2
        show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hc (2 ^ k)
        rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2)]; simp
      · rw [if_neg h2]; exact hrec p hp h2 k
  refine E32_weakBSD_of_normalization (G := fun s => 4 * Gnorm c s)
    ((Gnorm_differentiable c).const_mul 4) (mul_ne_zero (by norm_num) (Gnorm_one_ne_zero c)) ?_
  intro s hs
  rw [hB s hs]
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  simp only [Function.comp_apply, hA n]

#print axioms E32_weakBSD_close4
/-! /solve#2 step 18 (/thinkbigger): the NORMALIZATION ENGINE for the Hecke character of y² = x³ - x.
For a + bi with odd norm (a + b odd), EXACTLY ONE of its four unit rotations
a+bi, i(a+bi) = -b+ai, -(a+bi), -i(a+bi) = b-ai is normalized (≡ 1 mod 2+2i: x odd, y even, x+y ≡ 1 mod 4). -/

def Normd (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1

instance (x y : ℤ) : Decidable (Normd x y) := by unfold Normd; infer_instance

theorem exists_normalized_rotation (a b : ℤ) (h : (a + b) % 2 = 1) :
    Normd a b ∨ Normd (-b) a ∨ Normd (-a) (-b) ∨ Normd b (-a) := by
  unfold Normd; omega

theorem normalized_rotation_unique (a b : ℤ) :
    ¬ (Normd a b ∧ Normd (-b) a) ∧ ¬ (Normd a b ∧ Normd (-a) (-b)) ∧ ¬ (Normd a b ∧ Normd b (-a)) ∧
    ¬ (Normd (-b) a ∧ Normd (-a) (-b)) ∧ ¬ (Normd (-b) a ∧ Normd b (-a)) ∧
    ¬ (Normd (-a) (-b) ∧ Normd b (-a)) := by
  unfold Normd; omega

/-- closure: the product of two normalized Gaussian integers is normalized
((a+bi)(c+di) = (ac - bd) + (ad + bc) i). -/
def NormdZ (x y : ZMod 4) : Prop := (x = 1 ∧ y = 0) ∨ (x = 3 ∧ y = 2)

instance (x y : ZMod 4) : Decidable (NormdZ x y) := by unfold NormdZ; infer_instance

lemma cast4 (x : ℤ) : (x : ZMod 4) = ((x % 4 : ℤ) : ZMod 4) := by
  have h := ZMod.intCast_mod x 4
  push_cast at h
  exact h.symm

lemma normd_iff (x y : ℤ) : Normd x y ↔ NormdZ (x : ZMod 4) (y : ZMod 4) := by
  have e1 : Normd x y ↔ (x % 4 = 1 ∧ y % 4 = 0) ∨ (x % 4 = 3 ∧ y % 4 = 2) := by unfold Normd; omega
  rw [e1, cast4 x, cast4 y]
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;> decide

lemma normdZ_mul : ∀ a b c d : ZMod 4, NormdZ a b → NormdZ c d → NormdZ (a * c - b * d) (a * d + b * c) := by
  decide

theorem normalized_mul {a b c d : ℤ} (h1 : Normd a b) (h2 : Normd c d) : Normd (a * c - b * d) (a * d + b * c) := by
  rw [normd_iff] at *
  push_cast
  exact normdZ_mul _ _ _ _ h1 h2
/-! /solve#2 step 20 (/thinkbigger): INERT PRIMES. For a prime p ≡ 3 mod 4, p ∣ a² + b² forces p ∣ a and p ∣ b
(−1 is a non-square mod p). So every Gaussian norm p^k is p^(k/2)·unit, and the Hecke coefficient at p^k is
forced, with no ideal theory. -/

theorem inert_dvd {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have hz : ((a : ZMod p)) ^ 2 + ((b : ZMod p)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) p).mpr h
    push_cast at this; exact this
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    apply hns
    refine ⟨(a : ZMod p) / (b : ZMod p), ?_⟩
    field_simp
    linear_combination -hz
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simpa using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩

/-! KBK round 1: INERT-PRIME RECURSION for the Hecke coefficient of y² = x³ - x.
p ≡ 3 mod 4: hc(p^(k+2)) = -p · hc(p^k), hc(p) = 0, hence hc(p^(2j)) = (-p)^j, hc(p^(2j+1)) = 0
(= the Euler recursion x(p^(k+2)) = a_p x(p^(k+1)) - p x(p^k) with a_p = 0). -/

def hcS (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)

lemma hc_def (n : ℕ) : hc n = (hcS n).sum (fun ab => ab.1) := rfl

lemma bound_of_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = n) : -n ≤ a ∧ a ≤ n := by
  have hb := sq_nonneg b
  constructor
  · rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ -a) (by omega : (0:ℤ) ≤ -a - 1)]
  · rcases le_or_gt a 0 with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ a) (by omega : (0:ℤ) ≤ a - 1)]

lemma mem_hcS (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ hcS n ↔ ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ Normd ab.1 ab.2 := by
  unfold hcS Normd
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩
    have h1 := bound_of_sq h
    have h2 := bound_of_sq (show ab.2 ^ 2 + ab.1 ^ 2 = (n:ℤ) by linarith)
    exact ⟨⟨h1, h2⟩, h, hn⟩

lemma normd_neg_mul {P a b : ℤ} (hP : P % 4 = 3) : Normd (P * a) (P * b) ↔ Normd (-a) (-b) := by
  rw [normd_iff, normd_iff]
  have hc4 : (P : ZMod 4) = -1 := by rw [cast4 P, hP]; decide
  push_cast
  rw [hc4, neg_one_mul, neg_one_mul]

lemma inert_split {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (k : ℕ) {a b : ℤ}
    (h : a ^ 2 + b ^ 2 = (p:ℤ) ^ (k + 2)) :
    ∃ a' b', a = p * a' ∧ b = p * b' ∧ a' ^ 2 + b' ^ 2 = (p:ℤ) ^ k := by
  have hd : (p:ℤ) ∣ a ^ 2 + b ^ 2 := by rw [h]; exact dvd_pow_self _ (by omega)
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert_dvd h3 hd
  refine ⟨a', b', rfl, rfl, ?_⟩
  have hp2 : (p:ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  apply mul_left_cancel₀ hp2
  rw [pow_add] at h
  linear_combination h

theorem hc_inert_step {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (k : ℕ) :
    hc (p ^ (k + 2)) = -(p : ℤ) * hc (p ^ k) := by
  have hP : (p : ℤ) % 4 = 3 := by omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [hc_def, hc_def, Finset.mul_sum]
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (-(ab.1 / (p:ℤ)), -(ab.2 / (p:ℤ)))) (fun ab : ℤ × ℤ => (-(p:ℤ) * ab.1, -(p:ℤ) * ab.2))
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    rw [mem_hcS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert_split h3 k h
    dsimp only at hn ⊢
    rw [Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0]
    push_cast
    exact ⟨by linear_combination h', (normd_neg_mul hP).mp hn⟩
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    rw [mem_hcS]
    obtain ⟨h, hn⟩ := hab
    push_cast at h ⊢
    dsimp only at hn ⊢
    refine ⟨by linear_combination (p:ℤ) ^ 2 * h, ?_⟩
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    rw [e1, e2, normd_neg_mul hP, neg_neg, neg_neg]
    exact hn
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert_split h3 k h
    simp only [Int.mul_ediv_cancel_left _ hp0, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b⟩ hab
    have e1 : -(p:ℤ) * a = p * (-a) := by ring
    have e2 : -(p:ℤ) * b = p * (-b) := by ring
    simp only [e1, e2, Int.mul_ediv_cancel_left _ hp0, neg_neg]
  · rintro ⟨a, b⟩ hab
    rw [mem_hcS] at hab
    obtain ⟨h, hn⟩ := hab
    push_cast at h
    obtain ⟨a', b', rfl, rfl, h'⟩ := inert_split h3 k h
    simp only [Int.mul_ediv_cancel_left _ hp0]
    ring

theorem hc_inert_prime {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) : hc p = 0 := by
  rw [hc_def]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  exfalso
  rw [mem_hcS] at hab
  obtain ⟨h, -⟩ := hab
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert_dvd h3 (a := a) (b := b) (by rw [h])
  have h2 : (p:ℤ) * (p * (a' ^ 2 + b' ^ 2)) = p * 1 := by dsimp only at h; linear_combination h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h3' : (p:ℤ) * (a' ^ 2 + b' ^ 2) = 1 := mul_left_cancel₀ hp0 h2
  have : (p:ℤ) ∣ 1 := ⟨_, h3'.symm⟩
  have hp1 : (p:ℤ) ≤ 1 := Int.le_of_dvd one_pos this
  have := hp.out.two_le
  omega

theorem hc_inert_pow {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) (j : ℕ) :
    hc (p ^ (2 * j)) = (-(p:ℤ)) ^ j ∧ hc (p ^ (2 * j + 1)) = 0 := by
  induction j with
  | zero => exact ⟨by simpa using hc_one, by simpa using hc_inert_prime h3⟩
  | succ j ih =>
    have e1 : 2 * (j + 1) = 2 * j + 2 := by ring
    have e2 : 2 * j + 2 + 1 = (2 * j + 1) + 2 := by ring
    rw [e1, e2, hc_inert_step h3, hc_inert_step h3, ih.1, ih.2]
    constructor <;> ring

#print axioms hc_inert_step
#print axioms hc_inert_pow

/- /solve#3 kbk r1: each NORM FIBER of the normalized lattice sum is exactly the Dirichlet term hc(n)/n^s. -/
noncomputable def latF (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then (ab.1 : ℂ) / (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ) : ℂ)) ^ s else 0

def latN (ab : ℤ × ℤ) : ℕ := (ab.1 ^ 2 + ab.2 ^ 2).toNat

lemma latN_eq {ab : ℤ × ℤ} {n : ℕ} : latN ab = n ↔ ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) := by
  unfold latN
  have h0 := add_nonneg (sq_nonneg ab.1) (sq_nonneg ab.2)
  generalize ab.1 ^ 2 + ab.2 ^ 2 = t at *
  omega

theorem fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latF s b = LSeries.term (fun m => (hc m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (latF s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (latF s) b
        = ∑ b ∈ hcS n, (b.1 : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latF
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((hc n : ℤ) : ℂ) = ∑ b ∈ hcS n, (b.1 : ℂ) := by rw [hc_def, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      have h0 : hc 0 = 0 := hc_even (by decide)
      rw [← hc', h0]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latF
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

#print axioms fiber_tsum

/- /solve#3 step 2 (/thinkbigger): the normalized lattice sum IS the Hecke Dirichlet series. -/
theorem lseries_hc_eq {s : ℂ} (hs : Summable (latF s)) :
    LSeries (fun m => (hc m : ℂ)) s = ∑' ab, latF s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [fiber_tsum] at h
  exact h.tsum_eq

#print axioms lseries_hc_eq
/-! /solve run 6 step 4 (/thinkbigger): hB link 1 - the theta product as ONE double lattice sum. -/
open HurwitzZeta

theorem theta_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * t) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * t)))
      (evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t) := by
  have h1 := hasSum_int_evenKernel a ht
  have h2 := hasSum_int_oddKernel b ht
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

/-! /solve run 6 step 5 (/jspace): hB link 2 - Mellin of the theta product is the Γ-weighted lattice sum. -/
theorem theta_product_mellin (a b : ℝ) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + b : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2)) ^ s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * (((mn.2 : ℝ) + b : ℝ) : ℂ) /
        ((Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2) : ℝ) : ℂ) ^ s)
      (mellin (fun t => ((evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  refine hasSum_mellin (a := fun mn : ℤ × ℤ => (((mn.2 : ℝ) + b : ℝ) : ℂ))
    (p := fun mn : ℤ × ℤ => Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2)) ?_ hs ?_ hsum
  · intro mn
    by_cases h : ((mn.2 : ℝ) + b) = 0
    · left; simp [h]
    · right
      have : 0 < ((mn.2 : ℝ) + b) ^ 2 := by positivity
      have : 0 ≤ ((mn.1 : ℝ) + a) ^ 2 := sq_nonneg _
      positivity
  · intro t ht
    have h := (theta_product_hasSum a b (t := t) ht)
    have h' := (Complex.ofRealCLM.hasSum h)
    convert h' using 1
    funext mn
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [show (-((Real.pi : ℂ) * (((mn.1 : ℂ) + a) ^ 2 + ((mn.2 : ℂ) + b) ^ 2)) * (t : ℂ)) =
      (-(Real.pi : ℂ) * (t : ℂ) * ((mn.1 : ℂ) + a) ^ 2) + (-(Real.pi : ℂ) * ((mn.2 : ℂ) + b) ^ 2 * (t : ℂ)) by ring,
      Complex.exp_add]
    ring
    all_goals first | rfl | simp

/-! /solve run 6 step 7 kbk round 1: the hB summability engine on the integer lattice. -/
open EisensteinSeries

lemma norm_le_sqrt_sumsq (v : Fin 2 → ℤ) :
    ‖v‖ ≤ Real.sqrt (((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Int.norm_eq_abs]
  match i with
  | 0 => exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((v 1 : ℝ))])
  | 1 => exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((v 0 : ℝ))])

theorem lattice_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun v : Fin 2 → ℤ => |(v 0 : ℝ)| / (((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2) ^ σ := by
  have hk : 2 < 2 * σ - 1 := by linarith
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (summable_one_div_norm_rpow hk)
  set Q := ((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2
  by_cases hv : v = 0
  · subst hv; simp [Q, Real.zero_rpow (by linarith : σ ≠ 0)]
    exact Real.rpow_nonneg le_rfl _
  · have hN : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hsq := norm_le_sqrt_sumsq v
    have hQ : ‖v‖ ^ 2 ≤ Q := by
      have := pow_le_pow_left₀ hN.le hsq 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h0 : |(v 0 : ℝ)| ≤ ‖v‖ := by
      have := norm_le_pi_norm v 0
      rwa [Int.norm_eq_abs] at this
    have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
    have hQσ : ‖v‖ ^ (2 * σ) ≤ Q ^ σ := by
      rw [show ‖v‖ ^ (2 * σ) = (‖v‖ ^ (2 : ℝ)) ^ σ by
        rw [← Real.rpow_mul hN.le]]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ) (by linarith)
    calc |(v 0 : ℝ)| / Q ^ σ ≤ ‖v‖ / ‖v‖ ^ (2 * σ) :=
          div_le_div₀ hN.le h0 (by positivity) hQσ
      _ = ‖v‖ ^ (-(2 * σ - 1)) := by
          rw [show -(2 * σ - 1) = 1 - 2 * σ by ring, Real.rpow_sub hN, Real.rpow_one]

/-! /solve run 6 step 8 (/thinkbigger): change the unit - the shifted lattice is the integer lattice ×4. -/
theorem shifted_lattice_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r s : ℤ) :
    Summable fun mn : ℤ × ℤ => |((4 * mn.2 + r : ℤ) : ℝ)| /
      ((((4 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + s : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![4 * mn.2 + r, 4 * mn.1 + s]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this


/-! /solve run 6 step 9 (/jspace): the constant, term by term. A shifted-lattice Mellin term equals
(1/4)·(π/16)^(-s) times the integer-lattice term - the 1/4 and (π/16) the numeric check found. -/

theorem shifted_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 4 : ℝ) : ℂ) / ((Real.pi * ((y / 4) ^ 2 + (x / 4) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hrw : Real.pi * ((y / 4) ^ 2 + (x / 4) ^ 2) = (Real.pi / 16) * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi / 16 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

/-! /solve run 6 step 10 (/thinkbigger): the FIRST LATTICE's whole Mellin identity, assembled. -/
lemma lat1_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + 1 / 4 : ℝ) : ℂ)‖ / (Real.pi * (((m : ℝ) + 0) ^ 2 + ((n : ℝ) + 1 / 4) ^ 2)) ^ σ =
      (Real.pi / 16) ^ (-σ) / 4 *
        (|((4 * n + 1 : ℤ) : ℝ)| / ((((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hq : 0 ≤ (((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (((m : ℝ) + 0) ^ 2 + ((n : ℝ) + 1 / 4) ^ 2) =
      (Real.pi / 16) * ((((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + 1 / 4 : ℝ) : ℂ)‖ = |((4 * n + 1 : ℤ) : ℝ)| / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + 1 / 4 = (4 * n + 1) / 4 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : (Real.pi / 16) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((4 * n + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (4 * n + 1 : ℤ) ≠ 0 by omega)
    have : 0 < (((4 * n + 1 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((4 * m + 0 : ℤ) : ℝ))]
  · have h2 : ((((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem lat1_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) *
        ((((4 * mn.2 + 1 : ℤ) : ℝ) : ℂ) /
          (((((4 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + 1 / 4 : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + 0) ^ 2 + ((mn.2 : ℝ) + 1 / 4) ^ 2)) ^ s.re := by
    have := ((shifted_lattice_summable hs 1 0).mul_left ((Real.pi / 16) ^ (-s.re) / 4))
    refine this.congr fun mn => ?_
    rw [lat1_norm_term]
  have h := theta_product_mellin 0 (1 / 4) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((4 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 : ℤ) : ℝ)) ^ 2 := by
    have : ((4 * mn.2 + 1 : ℤ) : ℝ) ≠ 0 := by
      have : (4 * mn.2 + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := shifted_term_scale (((4 * mn.2 + 1 : ℤ) : ℝ)) (((4 * mn.1 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + 1 / 4) = ((4 * mn.2 + 1 : ℤ) : ℝ) / 4 := by push_cast; ring
  have e2 : Real.pi * (((mn.1 : ℝ) + 0) ^ 2 + (((4 * mn.2 + 1 : ℤ) : ℝ) / 4) ^ 2) =
      Real.pi * ((((4 * mn.1 : ℤ) : ℝ) / 4) ^ 2 + (((4 * mn.2 + 1 : ℤ) : ℝ) / 4) ^ 2) := by push_cast; ring
  rw [e1, e2, mul_div_assoc]

lemma lat2_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + -1 / 4 : ℝ) : ℂ)‖ / (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 + ((n : ℝ) + -1 / 4) ^ 2)) ^ σ =
      (Real.pi / 16) ^ (-σ) / 4 *
        (|((4 * n - 1 : ℤ) : ℝ)| / ((((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hq : 0 ≤ (((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (((m : ℝ) + 1 / 2) ^ 2 + ((n : ℝ) + -1 / 4) ^ 2) =
      (Real.pi / 16) * ((((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + -1 / 4 : ℝ) : ℂ)‖ = |((4 * n - 1 : ℤ) : ℝ)| / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + -1 / 4 = (4 * n - 1) / 4 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : (Real.pi / 16) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((4 * n - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (4 * n - 1 : ℤ) ≠ 0 by omega)
    have : 0 < (((4 * n - 1 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((4 * m + 2 : ℤ) : ℝ))]
  · have h2 : ((((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem lat2_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) *
        ((((4 * mn.2 - 1 : ℤ) : ℝ) : ℂ) /
          (((((4 * mn.2 - 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + 2 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((-1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + -1 / 4 : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + 1 / 2) ^ 2 + ((mn.2 : ℝ) + -1 / 4) ^ 2)) ^ s.re := by
    have := ((shifted_lattice_summable hs (-1) 2).mul_left ((Real.pi / 16) ^ (-s.re) / 4))
    refine this.congr fun mn => ?_
    rw [lat2_norm_term]; rfl
  have h := theta_product_mellin (1 / 2) (-1 / 4) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((4 * mn.2 - 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + 2 : ℤ) : ℝ)) ^ 2 := by
    have : ((4 * mn.2 - 1 : ℤ) : ℝ) ≠ 0 := by
      have : (4 * mn.2 - 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := shifted_term_scale (((4 * mn.2 - 1 : ℤ) : ℝ)) (((4 * mn.1 + 2 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + -1 / 4) = ((4 * mn.2 - 1 : ℤ) : ℝ) / 4 := by push_cast; ring
  have e2 : Real.pi * (((mn.1 : ℝ) + 1 / 2) ^ 2 + (((4 * mn.2 - 1 : ℤ) : ℝ) / 4) ^ 2) =
      Real.pi * ((((4 * mn.1 + 2 : ℤ) : ℝ) / 4) ^ 2 + (((4 * mn.2 - 1 : ℤ) : ℝ) / 4) ^ 2) := by push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! /solve run 6 step 15 (/jspace): the Normd lattice IS the disjoint union of the two scaled lattices.
latF / Normd copied verbatim from race y2. -/


def latEmb : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun mn => (4 * mn.2 + 1, 4 * mn.1)) (fun mn => (4 * mn.2 - 1, 4 * mn.1 + 2))

theorem latEmb_injective : Function.Injective latEmb := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp [latEmb, Prod.ext_iff] at h <;>
    first | (congr 1; ext <;> omega) | omega

theorem latF_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmb) : latF s ab = 0 := by
  unfold latF
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  apply h
  obtain ⟨x, y⟩ := ab
  simp only at h1 h2 h3
  by_cases hy : y % 4 = 0
  · exact ⟨Sum.inl (y / 4, (x - 1) / 4), by simp [latEmb]; constructor <;> omega⟩
  · exact ⟨Sum.inr ((y - 2) / 4, (x + 1) / 4), by simp [latEmb]; constructor <;> omega⟩

theorem latF_hasSum_of_parts (s : ℂ) {A B : ℂ}
    (hA : HasSum (fun mn : ℤ × ℤ => latF s (4 * mn.2 + 1, 4 * mn.1)) A)
    (hB : HasSum (fun mn : ℤ × ℤ => latF s (4 * mn.2 - 1, 4 * mn.1 + 2)) B) :
    HasSum (latF s) (A + B) := by
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latF s (4 * mn.2 + 1, 4 * mn.1))
      (fun mn : ℤ × ℤ => latF s (4 * mn.2 - 1, 4 * mn.1 + 2))) (A + B) := HasSum.sum hA hB
  rw [← latEmb_injective.hasSum_iff (latF_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> rfl

/-! /solve run 6 step 16 (/thinkbigger): hB's arithmetic side - the whole Normd lattice series is the
Λ-Mellin sum divided by Γ(s)·(1/4)·(π/16)^(-s). -/
lemma latF_term (s : ℂ) (x y : ℤ) (hN : Normd x y) :
    latF s (x, y) = ((x : ℝ) : ℂ) / ((((x : ℝ)) ^ 2 + ((y : ℝ)) ^ 2 : ℝ) : ℂ) ^ s := by
  unfold latF; rw [if_pos hN]; push_cast; ring_nf

theorem latF_hasSum_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latF s)
      ((mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
          HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s +
        mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
          HurwitzZeta.oddKernel ((-1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) /
        (Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s)))) := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 (by positivity))
  set K := Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s))
  have hK : K ≠ 0 := mul_ne_zero hΓ hc
  rw [add_div]
  refine latF_hasSum_of_parts s ?_ ?_
  · refine ((lat1_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latF_term s _ _ (by unfold Normd; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
  · refine ((lat2_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latF_term s _ _ (by unfold Normd; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
/-! /solve run 6 step 13 kbk round 1: for an FE pair with f₀ = g₀ = 0, Λ IS the Mellin transform of f
(f_modif differs from f only at x = 1, a null set). -/
open MeasureTheory Set

theorem WeakFEPair.Λ_eq_mellin_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.Λ s = mellin P.f s := by
  have hΛ : P.Λ s = P.Λ₀ s := by simp [WeakFEPair.Λ, h0, hg]
  rw [hΛ]
  unfold WeakFEPair.Λ₀ mellin
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [hnull] with x hx1 hx0
  congr 1
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

/- /solve run 6 step 17 (/jspace): Λ_E32 = Mellin of the two lattice kernels (from s6t14). -/
theorem LambdaE32_eq_mellin (s : ℂ) :
    LambdaE32 s =
      mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s +
      mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((-1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s := by
  unfold LambdaE32
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl, WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rw [show ((-(1 / 4) : ℝ)) = (-1 / 4 : ℝ) by ring]
  rfl

/- THE CORRECTED ANALYTIC WALL hB, PROVED: c = log(π/16), normalization 4·e^{cs}/Γ(s). -/
theorem E32_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    LambdaE32 s * (4 * Gnorm (Complex.log ((Real.pi / 16 : ℝ) : ℂ)) s) =
      LSeries (fun n => (hc n : ℂ)) s := by
  have H := latF_hasSum_mellin hs
  rw [lseries_hc_eq H.summable, H.tsum_eq, LambdaE32_eq_mellin]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hq : ((Real.pi / 16 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hexp : Complex.exp (Complex.log ((Real.pi / 16 : ℝ) : ℂ) * s) = ((Real.pi / 16 : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hneg : ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) * ((Real.pi / 16 : ℝ) : ℂ) ^ s = 1 := by
    rw [Complex.cpow_neg, inv_mul_cancel₀ (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto)]
  have hpos : ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hps : ((Real.pi / 16 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  unfold Gnorm
  rw [hexp, Complex.cpow_neg]
  field_simp

#print axioms E32_hB

/- /solve run 6 step 18 (/thinkbigger): THE CLOSE WITH THE ANALYTIC WALL DISCHARGED.
WeakBSD E32 now rests only on the hc arithmetic at odd primes. -/
theorem E32_weakBSD_close5 (hm : hcA6.IsMultiplicative)
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p)
    (hrec : ∀ p, p.Prime → p ≠ 2 → ∀ k, hcA6 (p ^ (k + 2)) =
      hcA6 p * hcA6 (p ^ (k + 1)) - (p : ℤ) * hcA6 (p ^ k)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_close4 (Complex.log ((Real.pi / 16 : ℝ) : ℂ)) hm hprime hrec (fun s hs => E32_hB hs)

#print axioms E32_weakBSD_close5

/-! /solve#2 step 19 (/kbk rapid r1): the normalization engine on Mathlib's GaussianInt (ℤ[i] = Zsqrtd (-1)). -/
#check @GaussianInt
#check @Zsqrtd.norm_mul
#check @Zsqrtd.norm_def
#check @GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime
#check (inferInstance : EuclideanDomain GaussianInt)
#check (inferInstance : UniqueFactorizationMonoid GaussianInt)

/-- normalized Gaussian integer: ≡ 1 mod (2 + 2i) -/
def NormdG (z : GaussianInt) : Prop := Normd z.re z.im

theorem normdG_mul {z w : GaussianInt} (hz : NormdG z) (hw : NormdG w) : NormdG (z * w) := by
  unfold NormdG at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  have := normalized_mul hz hw
  convert this using 2 <;> ring

theorem normG_mul (z w : GaussianInt) : Zsqrtd.norm (z * w) = Zsqrtd.norm z * Zsqrtd.norm w := Zsqrtd.norm_mul z w

/-- the Hecke character value of a normalized element is the element itself; its real part is the coefficient's
contribution, and the character is multiplicative on normalized elements (closure + norm multiplicativity). -/
theorem normdG_one : NormdG 1 := by unfold NormdG Normd; decide

/- /solve#3 step 12 (/thinkbigger): hc LIVES IN ℤ[i] - hc n is the sum of Re z over normalized Gaussian
   integers of norm n (the UFD's home), with the map injective and every image normalized of norm n. -/
def toG (ab : ℤ × ℤ) : GaussianInt := ⟨ab.1, ab.2⟩

lemma toG_injective : Function.Injective toG := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toG, Zsqrtd.mk.injEq] at h
  rw [h.1, h.2]

def gaussS (n : ℕ) : Finset GaussianInt := (hcS n).image toG

theorem hc_eq_gauss (n : ℕ) : hc n = (gaussS n).sum (fun z => z.re) := by
  rw [hc_def, gaussS, Finset.sum_image (fun x _ y _ h => toG_injective h)]
  rfl

theorem gaussS_spec {n : ℕ} {z : GaussianInt} (hz : z ∈ gaussS n) :
    Zsqrtd.norm z = n ∧ NormdG z := by
  rw [gaussS, Finset.mem_image] at hz
  obtain ⟨ab, hab, rfl⟩ := hz
  rw [mem_hcS] at hab
  refine ⟨?_, hab.2⟩
  rw [Zsqrtd.norm_def]
  simp only [toG]
  linear_combination hab.1

#print axioms hc_eq_gauss
#print axioms gaussS_spec

/- /solve#3 kbk r1 (step 13): UNIQUENESS CORE - a normalized element times a unit is normalized only for the
   unit 1. This is what makes normalized factorizations in ℤ[i] unique (multiplicativity of hc). -/
lemma normdG_unit_eq_one {u w : GaussianInt} (hu : NormdG u) (huw : NormdG (u * w))
    (hw : Zsqrtd.norm w = 1) : w = 1 := by
  obtain ⟨x, y⟩ := w
  obtain ⟨a, b⟩ := u
  rw [Zsqrtd.norm_def] at hw
  simp only at hw
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  unfold NormdG at hu huw
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at huw
  simp only at hu huw
  unfold Normd at hu huw
  interval_cases x <;> interval_cases y <;> first
    | rfl
    | (exfalso; ring_nf at huw; omega)
    | (exfalso; norm_num at hw)
    | (exfalso; simp only [mul_neg, mul_one, mul_zero, neg_mul, one_mul, zero_mul, add_zero, zero_add, sub_zero, neg_zero, neg_neg] at huw; omega)

#print axioms normdG_unit_eq_one

/- /solve#3 step 14 (/thinkbigger): COPRIME NORMS => COPRIME GAUSSIAN INTEGERS (Bezout through u·ū = N u),
   so u ∣ u'v' with N u, N v' coprime forces u ∣ u' - the divisibility step of hc multiplicativity. -/
theorem isCoprime_of_norm_coprime {u v : GaussianInt}
    (h : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v)) : IsCoprime u v := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨(a : GaussianInt) * star u, (b : GaussianInt) * star v, ?_⟩
  have h1 := Zsqrtd.norm_eq_mul_conj u
  have h2 := Zsqrtd.norm_eq_mul_conj v
  have h3 : ((a * Zsqrtd.norm u + b * Zsqrtd.norm v : ℤ) : GaussianInt) = 1 := by rw [hab]; simp
  push_cast at h3
  rw [h1, h2] at h3
  linear_combination h3

theorem dvd_of_dvd_mul_coprime_norm {u u' v' : GaussianInt} (h : u ∣ u' * v')
    (hc : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v')) : u ∣ u' :=
  (isCoprime_of_norm_coprime hc).dvd_of_dvd_mul_right h

#print axioms dvd_of_dvd_mul_coprime_norm

/- /solve#3 step 15 (/jspace): NORMALIZED FACTORIZATION IS UNIQUE across coprime norms - the injective half of
   hc multiplicativity: u v = u' v' with u,u' ∈ gaussS m, v,v' ∈ gaussS n, gcd(m,n)=1 ⇒ u = u', v = v'. -/
lemma gauss_ne_zero_of_normd {z : GaussianInt} (hz : NormdG z) : z ≠ 0 := by
  rintro rfl
  unfold NormdG Normd at hz
  simp at hz

theorem mul_injective_normd {m n : ℕ} (hmn : Nat.Coprime m n) {u u' v v' : GaussianInt}
    (hu : u ∈ gaussS m) (hu' : u' ∈ gaussS m) (hv : v ∈ gaussS n) (hv' : v' ∈ gaussS n)
    (h : u * v = u' * v') : u = u' ∧ v = v' := by
  obtain ⟨Nu, Du⟩ := gaussS_spec hu
  obtain ⟨Nu', Du'⟩ := gaussS_spec hu'
  obtain ⟨Nv', -⟩ := gaussS_spec hv'
  have hcop : IsCoprime (Zsqrtd.norm u) (Zsqrtd.norm v') := by
    rw [Nu, Nv']; exact Nat.isCoprime_iff_coprime.mpr hmn
  obtain ⟨w, hw⟩ := dvd_of_dvd_mul_coprime_norm ⟨v, h.symm⟩ hcop
  have hu0 : u ≠ 0 := gauss_ne_zero_of_normd Du
  have hn0 : Zsqrtd.norm u ≠ 0 := by
    intro h0
    exact hu0 ((Zsqrtd.norm_eq_zero_iff (by norm_num) u).mp h0)
  have hnw : Zsqrtd.norm w = 1 := by
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul, Nu', ← Nu] at this
    apply mul_left_cancel₀ hn0
    rw [mul_one]; exact this.symm
  have hw1 : w = 1 := normdG_unit_eq_one Du (hw ▸ Du') hnw
  rw [hw1, mul_one] at hw
  refine ⟨hw.symm, ?_⟩
  rw [hw] at h
  exact mul_left_cancel₀ hu0 h

#print axioms mul_injective_normd

/- /solve#3 step 19 kbk r1: CONJUGATION preserves normalization (a+bi normalized ⇒ a-bi normalized, since
   b even ⇒ 2b ≡ 0 mod 4), so gaussS n is closed under star. -/
lemma normdG_star {z : GaussianInt} (hz : NormdG z) : NormdG (star z) := by
  unfold NormdG Normd at *
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  omega

lemma star_mem_gaussS {n : ℕ} {z : GaussianInt} (hz : z ∈ gaussS n) : star z ∈ gaussS n := by
  rw [gaussS, Finset.mem_image] at hz ⊢
  obtain ⟨ab, hab, rfl⟩ := hz
  refine ⟨(ab.1, -ab.2), ?_, rfl⟩
  rw [mem_hcS] at hab ⊢
  obtain ⟨h1, h2⟩ := hab
  refine ⟨by simpa using h1, ?_⟩
  unfold Normd at h2 ⊢
  simp only
  omega

#print axioms star_mem_gaussS

/- /solve#3 step 20 (/thinkbigger): at a PRIME p, the normalized Gaussian integers of norm p are z and z̄ only
   (prime norm ⇒ prime element; unit cancellation). hc p = z + z̄ = 2 Re z follows. -/
lemma prime_of_norm_prime {z : GaussianInt} (hp : (Zsqrtd.norm z).natAbs.Prime) : Prime z := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff] at hu
    rw [hu] at hp; exact Nat.not_prime_one hp
  · rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.prime_mul_iff] at hp
    rcases hp with ⟨-, h1⟩ | ⟨-, h1⟩
    · right; exact Zsqrtd.norm_eq_one_iff.mp h1
    · left; exact Zsqrtd.norm_eq_one_iff.mp h1

theorem gaussS_prime_unique {p : ℕ} (hp : p.Prime) {z z' : GaussianInt}
    (hz : z ∈ gaussS p) (hz' : z' ∈ gaussS p) : z' = z ∨ z' = star z := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  obtain ⟨Nz', Dz'⟩ := gaussS_spec hz'
  have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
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
    have := normdG_unit_eq_one Dz (hw ▸ Dz') hnw
    rw [hw, this, mul_one]
  · right
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := normdG_unit_eq_one Dz (hw ▸ normdG_star Dz') hnw
    rw [this, mul_one] at hw
    rw [← hw, star_star]

#print axioms gaussS_prime_unique

/- /solve#4 step 1 (/impossible): SPLIT-PRIME VALUE - at a prime p with a normalized z of norm p,
   gaussS p = {z, z̄} exactly (z ≠ z̄ since p is not a square) and hc p = 2 Re z. -/
theorem hc_prime_eq_two_re {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) :
    hc p = 2 * z.re := by
  have hsub : gaussS p = {z, star z} := by
    ext w
    constructor
    · intro hw
      rcases gaussS_prime_unique hp hz hw with h | h <;> simp [h]
    · intro hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz
      · exact star_mem_gaussS hz
  have hne : z ≠ star z := by
    intro h
    have him : z.im = 0 := by
      have := congrArg Zsqrtd.im h
      rw [Zsqrtd.im_star] at this
      omega
    obtain ⟨Nz, -⟩ := gaussS_spec hz
    rw [Zsqrtd.norm_def, him] at Nz
    have hk : z.re.natAbs * z.re.natAbs = p := by
      have : z.re * z.re = (p : ℤ) := by linarith
      have h2 := congrArg Int.natAbs this
      rw [Int.natAbs_mul] at h2
      simpa using h2
    rw [← hk, Nat.prime_mul_iff] at hp
    rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)
  rw [hc_eq_gauss, hsub, Finset.sum_pair hne, Zsqrtd.re_star]
  ring

#print axioms hc_prime_eq_two_re

/- /solve#4 step 2 (/thinkbigger): TWO-SQUARES UNIQUENESS on the Hecke side - any p = x² + y² with x odd,
   y even has x = ± Re z for the normalized z of norm p. (Feeds Jacobsthal: S(1)/2 is such an x.) -/
lemma toG_mem_gaussS {n : ℕ} {x y : ℤ} (h : x ^ 2 + y ^ 2 = (n : ℤ)) (hN : Normd x y) :
    toG (x, y) ∈ gaussS n :=
  Finset.mem_image_of_mem toG ((mem_hcS n (x, y)).mpr ⟨h, hN⟩)

theorem two_sq_odd_eq {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) {x y : ℤ}
    (h : x ^ 2 + y ^ 2 = (p : ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 0) : x = z.re ∨ x = -z.re := by
  have hxy : (x + y) % 2 = 1 := by omega
  rcases exists_normalized_rotation x y hxy with hN | hN | hN | hN
  · left
    rcases gaussS_prime_unique hp hz (toG_mem_gaussS h hN) with e | e
    · have := congrArg Zsqrtd.re e; simpa [toG] using this
    · have := congrArg Zsqrtd.re e; simpa [toG, Zsqrtd.re_star] using this
  · exfalso; unfold Normd at hN; omega
  · right
    have h' : (-x) ^ 2 + (-y) ^ 2 = (p : ℤ) := by linarith [h]
    rcases gaussS_prime_unique hp hz (toG_mem_gaussS h' hN) with e | e
    · have := congrArg Zsqrtd.re e; simp [toG] at this; linarith
    · have := congrArg Zsqrtd.re e; simp [toG, Zsqrtd.re_star] at this; linarith
  · exfalso; unfold Normd at hN; omega

#print axioms two_sq_odd_eq

/- /solve#4 step 5 (/jspace): normalized classes mod 4 form a GROUP - z normalized and z·w' normalized ⇒ w'
   normalized. The peeling step for gaussS (p^k) = {z^j z̄^(k-j)}. -/
lemma normdZ_div : ∀ a b c d : ZMod 4, NormdZ a b → NormdZ (a * c - b * d) (a * d + b * c) → NormdZ c d := by
  decide

theorem normdG_div {z w : GaussianInt} (hz : NormdG z) (hzw : NormdG (z * w)) : NormdG w := by
  unfold NormdG at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at hzw
  rw [normd_iff] at *
  push_cast at hzw
  have e1 : ((z.re * w.re + -1 * z.im * w.im : ℤ) : ZMod 4) = (z.re : ZMod 4) * w.re - z.im * w.im := by
    push_cast; ring
  exact normdZ_div _ _ _ _ hz (by simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hzw)

#print axioms normdG_div

/- /solve#4 step 6 (/thinkbigger): STRUCTURE OF THE SPLIT TOWER - every normalized w of norm p^k is z^j z̄^m,
   j + m = k (z the normalized prime of norm p). -/
lemma mem_gaussS_of {n : ℕ} {w : GaussianInt} (hN : Zsqrtd.norm w = n) (hD : NormdG w) : w ∈ gaussS n := by
  have h : w.re ^ 2 + w.im ^ 2 = (n : ℤ) := by rw [← hN, Zsqrtd.norm_def]; ring
  have := toG_mem_gaussS h hD
  simpa [toG] using this

theorem gaussS_ppow_form {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) :
    ∀ k : ℕ, ∀ w : GaussianInt, w ∈ gaussS (p ^ k) → ∃ j m : ℕ, j + m = k ∧ w = z ^ j * star z ^ m := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
  have hzz : z * star z = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz]; push_cast; rfl
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro k
  induction k with
  | zero =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := gaussS_spec hw
    refine ⟨0, 0, rfl, ?_⟩
    have := normdG_unit_eq_one normdG_one (by simpa using Dw) (by simpa using Nw)
    simpa using this
  | succ k ih =>
    intro w hw
    obtain ⟨Nw, Dw⟩ := gaussS_spec hw
    have hdiv : z ∣ w * star w := by
      rw [← Zsqrtd.norm_eq_mul_conj, Nw]
      push_cast
      rw [← hzz, mul_pow]
      exact Dvd.dvd.mul_right (dvd_pow_self z (Nat.succ_ne_zero k)) _
    have normcancel : ∀ v : GaussianInt, Zsqrtd.norm (z * v) = ((p ^ (k + 1) : ℕ) : ℤ) →
        Zsqrtd.norm v = ((p ^ k : ℕ) : ℤ) := by
      intro v hv
      rw [Zsqrtd.norm_mul, Nz] at hv
      push_cast at hv ⊢
      apply mul_left_cancel₀ hp0
      rw [hv]; ring
    rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
    · have Dv : NormdG v := normdG_div Dz (hv ▸ Dw)
      have Nv := normcancel v (hv ▸ Nw)
      obtain ⟨j, m, hjm, rfl⟩ := ih v (mem_gaussS_of Nv Dv)
      exact ⟨j + 1, m, by omega, by rw [hv]; ring⟩
    · have Dsw : NormdG (star w) := normdG_star Dw
      have Dv : NormdG v := normdG_div Dz (hv ▸ Dsw)
      have Nsw : Zsqrtd.norm (star w) = ((p ^ (k + 1) : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nw]
      have Nv := normcancel v (hv ▸ Nsw)
      have Nsv : Zsqrtd.norm (star v) = ((p ^ k : ℕ) : ℤ) := by rw [Zsqrtd.norm_conj, Nv]
      obtain ⟨j, m, hjm, hsv⟩ := ih (star v) (mem_gaussS_of Nsv (normdG_star Dv))
      refine ⟨j, m + 1, by omega, ?_⟩
      have hw' : w = star z * star v := by
        have := congrArg star hv
        rw [star_star, star_mul'] at this
        rw [this]
      rw [hw', hsv]; ring

#print axioms gaussS_ppow_form

/- /solve#4 kbk r1: hc (p^k) = Re (Σ_{j≤k} z^j z̄^(k-j)) at a split prime (the tower is exactly that image,
   injectively). -/
def powSumG (x y : GaussianInt) (k : ℕ) : GaussianInt :=
  ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)

lemma re_sumG (s : Finset ℕ) (f : ℕ → GaussianInt) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

lemma normdG_pow {z : GaussianInt} (hz : NormdG z) (n : ℕ) : NormdG (z ^ n) := by
  induction n with
  | zero => simpa using normdG_one
  | succ n ih => rw [pow_succ]; exact normdG_mul ih hz

lemma z_ne_star {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) : z ≠ star z := by
  intro h
  have him : z.im = 0 := by
    have := congrArg Zsqrtd.im h
    rw [Zsqrtd.im_star] at this
    omega
  obtain ⟨Nz, -⟩ := gaussS_spec hz
  rw [Zsqrtd.norm_def, him] at Nz
  have hk : z.re.natAbs * z.re.natAbs = p := by
    have : z.re * z.re = (p : ℤ) := by linarith
    have h2 := congrArg Int.natAbs this
    rw [Int.natAbs_mul] at h2
    simpa using h2
  rw [← hk, Nat.prime_mul_iff] at hp
  rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)

theorem tower_inj {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    Set.InjOn (fun j => z ^ j * star z ^ (k - j)) (Finset.range (k + 1) : Set ℕ) := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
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
    have hu1 := normdG_unit_eq_one Dz (hu ▸ normdG_star Dz) hnu
    rw [hu1, mul_one] at hu
    exact z_ne_star hp hz hu.symm
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j h (by omega))
  · exact h
  · exact absurd hij.symm (key j i h (by omega))

theorem gaussS_ppow_eq {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    gaussS (p ^ k) = (Finset.range (k + 1)).image (fun j => z ^ j * star z ^ (k - j)) := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨j, m, hjm, rfl⟩ := gaussS_ppow_form hp hz k w hw
    exact ⟨j, Finset.mem_range.mpr (by omega), by rw [show k - j = m by omega]⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    apply mem_gaussS_of
    · have hn : ∀ (x : GaussianInt) (n : ℕ), Zsqrtd.norm (x ^ n) = (Zsqrtd.norm x) ^ n :=
        fun x n => map_pow Zsqrtd.normMonoidHom x n
      rw [Zsqrtd.norm_mul, hn, hn, Zsqrtd.norm_conj, Nz]
      push_cast
      rw [← pow_add, show j + (k - j) = k by omega]
    · exact normdG_mul (normdG_pow Dz j) (normdG_pow (normdG_star Dz) (k - j))

theorem hc_ppow_split {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    hc (p ^ k) = (powSumG z (star z) k).re := by
  rw [hc_eq_gauss, gaussS_ppow_eq hp hz k, Finset.sum_image (tower_inj hp hz k), powSumG, re_sumG]

#print axioms hc_ppow_split

/- /solve#4 step 8 (/thinkbigger): THE SPLIT-PRIME HECKE RECURSION
   hc(p^(k+2)) = hc p · hc(p^(k+1)) - p · hc(p^k). -/
lemma powSumG_succ (x y : GaussianInt) (k : ℕ) :
    powSumG x y (k + 1) = x ^ (k + 1) + y * powSumG x y k := by
  unfold powSumG
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have : k + 1 - i = (k - i) + 1 := by omega
  rw [this, pow_succ]
  ring

lemma powSumG_rec (x y : GaussianInt) (k : ℕ) :
    powSumG x y (k + 2) = (x + y) * powSumG x y (k + 1) - x * y * powSumG x y k := by
  rw [powSumG_succ x y (k + 1), powSumG_succ x y k]; ring

theorem hc_split_rec {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) (k : ℕ) :
    hc (p ^ (k + 2)) = hc p * hc (p ^ (k + 1)) - (p : ℤ) * hc (p ^ k) := by
  obtain ⟨Nz, -⟩ := gaussS_spec hz
  have hsum : z + star z = ((2 * z.re : ℤ) : GaussianInt) := by
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star] <;> ring
  have hprod : z * star z = ((p : ℤ) : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz]
  have hre : ∀ (c : ℤ) (X : GaussianInt), ((c : GaussianInt) * X).re = c * X.re := by
    intro c X; simp [Zsqrtd.re_mul]
  rw [hc_ppow_split hp hz, hc_ppow_split hp hz, hc_ppow_split hp hz, hc_prime_eq_two_re hp hz,
    powSumG_rec, hsum, hprod, Zsqrtd.re_sub, hre, hre]

#print axioms hc_split_rec

/- /solve#4 step 9 (/jspace): every split prime has a normalized Gaussian prime above it, and the imaginary
   parts over gaussS n cancel (conjugation symmetry) - the two keys to multiplicativity. -/
theorem exists_gaussS_split {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) : ∃ z, z ∈ gaussS p := by
  haveI := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hab' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
  have hodd : ((a : ℤ) + b) % 2 = 1 := by
    have hpo : (p : ℤ) % 2 = 1 := by omega
    rcases Int.even_or_odd (a : ℤ) with ha | ha <;> rcases Int.even_or_odd (b : ℤ) with hb | hb
    · exfalso
      have h := (ha.pow_of_ne_zero two_ne_zero).add (hb.pow_of_ne_zero two_ne_zero)
      rw [hab', Int.even_iff] at h; omega
    · exact Int.odd_iff.mp (ha.add_odd hb)
    · exact Int.odd_iff.mp (ha.add_even hb)
    · exfalso
      have h := (ha.pow (n := 2)).add_odd (hb.pow (n := 2))
      rw [hab', Int.even_iff] at h; omega
  rcases exists_normalized_rotation a b hodd with hN | hN | hN | hN
  · exact ⟨_, toG_mem_gaussS hab' hN⟩
  · exact ⟨_, toG_mem_gaussS (by linarith [hab'] : (-(b : ℤ)) ^ 2 + (a : ℤ) ^ 2 = (p : ℤ)) hN⟩
  · exact ⟨_, toG_mem_gaussS (by linarith [hab'] : (-(a : ℤ)) ^ 2 + (-(b : ℤ)) ^ 2 = (p : ℤ)) hN⟩
  · exact ⟨_, toG_mem_gaussS (by linarith [hab'] : (b : ℤ) ^ 2 + (-(a : ℤ)) ^ 2 = (p : ℤ)) hN⟩

theorem sum_im_gaussS (n : ℕ) : ∑ w ∈ gaussS n, w.im = 0 := by
  have h : ∑ w ∈ gaussS n, w.im = ∑ w ∈ gaussS n, (star w).im := by
    apply Finset.sum_nbij' star star
    · intro w hw; exact star_mem_gaussS hw
    · intro w hw; exact star_mem_gaussS hw
    · intro w _; simp
    · intro w _; simp
    · intro w _; simp
  simp only [Zsqrtd.im_star, Finset.sum_neg_distrib] at h
  linarith

#print axioms exists_gaussS_split
#print axioms sum_im_gaussS

/- /solve#4 step 10 (/thinkbigger): MULTIPLICATIVITY FROM SPLITTING - if every normalized w of norm mn
   (m,n coprime) factors as u·v (u ∈ gaussS m, v ∈ gaussS n), then hc (mn) = hc m · hc n. -/
theorem hc_mul_of_split {m n : ℕ} (hmn : Nat.Coprime m n)
    (hsurj : ∀ w ∈ gaussS (m * n), ∃ u ∈ gaussS m, ∃ v ∈ gaussS n, w = u * v) :
    hc (m * n) = hc m * hc n := by
  have hset : gaussS (m * n) = (gaussS m ×ˢ gaussS n).image (fun uv => uv.1 * uv.2) := by
    ext w
    rw [Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hsurj w hw
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, huv, rfl⟩
      rw [Finset.mem_product] at huv
      obtain ⟨Nu, Du⟩ := gaussS_spec huv.1
      obtain ⟨Nv, Dv⟩ := gaussS_spec huv.2
      apply mem_gaussS_of _ (normdG_mul Du Dv)
      rw [Zsqrtd.norm_mul, Nu, Nv]; push_cast; ring
  have hinj : Set.InjOn (fun uv : GaussianInt × GaussianInt => uv.1 * uv.2)
      (gaussS m ×ˢ gaussS n : Finset _) := by
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at huv huv'
    obtain ⟨e1, e2⟩ := mul_injective_normd hmn huv.1 huv'.1 huv.2 huv'.2 h
    rw [e1, e2]
  rw [hc_eq_gauss, hset, Finset.sum_image hinj, Finset.sum_product, hc_eq_gauss, hc_eq_gauss,
    Finset.sum_mul_sum]
  have him := sum_im_gaussS n
  have hterm : ∀ u v : GaussianInt, (u * v).re = u.re * v.re - u.im * v.im := by
    intro u v; rw [Zsqrtd.re_mul]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, him, mul_zero, Finset.sum_const_zero,
    sub_zero]

#print axioms hc_mul_of_split

/- /solve#4 step 11 (/impossible): THE SPLITTING - for coprime m, n every normalized w of norm mn is u·v with
   u ∈ gaussS m, v ∈ gaussS n. Strong induction on m, peeling z / z̄ (split p) or -p (inert p). -/
lemma normdG_norm_odd {w : GaussianInt} (hD : NormdG w) : Zsqrtd.norm w % 2 = 1 := by
  unfold NormdG Normd at hD
  have ho : Odd w.re := Int.odd_iff.mpr hD.1
  have he : Even w.im := Int.even_iff.mpr hD.2.1
  have : Odd (w.re * w.re + w.im * w.im) := (ho.mul ho).add_even (he.mul_right _)
  rw [Zsqrtd.norm_def]
  have h2 : w.re * w.re - -1 * w.im * w.im = w.re * w.re + w.im * w.im := by ring
  rw [h2]; exact Int.odd_iff.mp this

theorem gaussS_split : ∀ m n : ℕ, Nat.Coprime m n → ∀ w ∈ gaussS (m * n),
    ∃ u ∈ gaussS m, ∃ v ∈ gaussS n, w = u * v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n hmn w hw
  obtain ⟨Nw, Dw⟩ := gaussS_spec hw
  have hodd := normdG_norm_odd Dw
  rw [Nw] at hodd
  have peel : ∀ (q : ℕ) (π w' : GaussianInt), π ∈ gaussS q → q ∣ m → 1 < q → w = π * w' → NormdG w' →
      ∃ u ∈ gaussS m, ∃ v ∈ gaussS n, w = u * v := by
    intro q π w' hπ hqm hq1 hwe Dw'
    obtain ⟨Nπ, Dπ⟩ := gaussS_spec hπ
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
      ih m' hm'lt n (Nat.Coprime.coprime_mul_left hmn) w' (mem_gaussS_of Nw' Dw')
    obtain ⟨Nu', Du'⟩ := gaussS_spec hu'
    refine ⟨π * u', mem_gaussS_of ?_ (normdG_mul Dπ Du'), v, hv, by rw [hwe]; ring⟩
    rw [Zsqrtd.norm_mul, Nπ, Nu']; push_cast; ring
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp at hodd
    · exact ⟨1, mem_gaussS_of (by simp) normdG_one, w, by simpa using hw, by ring⟩
  · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    set p := m.minFac with hpdef
    have hp2 : p ≠ 2 := by
      intro h2
      have h2m : 2 ∣ m := h2 ▸ hpm
      have h3 : (m * n) % 2 = 1 := by omega
      have he : Even (m * n) := (even_iff_two_dvd.mpr h2m).mul_right n
      rw [Nat.even_iff] at he
      omega
    have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · omega
    rcases h13 with h1 | h3
    · obtain ⟨z, hz⟩ := exists_gaussS_split hp h1
      obtain ⟨Nz, Dz⟩ := gaussS_spec hz
      have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
      have hzp : z ∣ (p : GaussianInt) :=
        ⟨star z, by rw [← Zsqrtd.norm_eq_mul_conj, Nz]; norm_cast⟩
      have hdiv : z ∣ w * star w := by
        rw [← Zsqrtd.norm_eq_mul_conj, Nw]
        obtain ⟨k, hk⟩ := hpm
        rw [hk]; push_cast
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hzp _) _
      rcases hpz.dvd_or_dvd hdiv with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact peel p z v hz hpm hp.one_lt hv (normdG_div Dz (hv ▸ Dw))
      · have Dv : NormdG v := normdG_div Dz (hv ▸ normdG_star Dw)
        have hw' : w = star z * star v := by
          have := congrArg star hv
          rw [star_star, star_mul'] at this
          exact this
        exact peel p (star z) (star v) (star_mem_gaussS hz) hpm hp.one_lt hw' (normdG_star Dv)
    · haveI := Fact.mk hp
      have hsq : w.re ^ 2 + w.im ^ 2 = ((m * n : ℕ) : ℤ) := by rw [← Nw, Zsqrtd.norm_def]; ring
      have hdvd : (p : ℤ) ∣ w.re ^ 2 + w.im ^ 2 := by
        rw [hsq]; obtain ⟨k, hk⟩ := hpm; rw [hk]; push_cast; exact ⟨k * n, by ring⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_dvd h3 hdvd
      set w0 : GaussianInt := ⟨-a, -b⟩ with hw0
      set π : GaussianInt := ⟨-(p : ℤ), 0⟩ with hπdef
      have hwe : w = π * w0 := by
        apply Zsqrtd.ext <;> simp [hπdef, hw0, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hb]
      have Dπ : NormdG π := by
        unfold NormdG Normd; simp only [hπdef]; omega
      have Nπ : Zsqrtd.norm π = ((p ^ 2 : ℕ) : ℤ) := by
        rw [Zsqrtd.norm_def]; simp only [hπdef]; push_cast; ring
      have hp2m : p ^ 2 ∣ m := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) := by
          rw [← Nw, hwe, Zsqrtd.norm_mul, Nπ]; exact dvd_mul_right _ _
        have h2 : p ^ 2 ∣ m * n := Int.natCast_dvd_natCast.mp h1
        exact (Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpm hmn)).dvd_of_dvd_mul_right h2
      exact peel (p ^ 2) π w0 (mem_gaussS_of Nπ Dπ) hp2m (by nlinarith [hp.two_le]) hwe
        (normdG_div Dπ (hwe ▸ Dw))

#print axioms gaussS_split

/- /solve#4 step 11b: THE HECKE COEFFICIENT IS MULTIPLICATIVE. -/
theorem hc_mul {m n : ℕ} (hmn : Nat.Coprime m n) : hc (m * n) = hc m * hc n :=
  hc_mul_of_split hmn (gaussS_split m n hmn)

def hcM : ArithmeticFunction ℤ := ⟨fun n => hc n, hc_even (by decide)⟩

theorem hcM_isMultiplicative : hcM.IsMultiplicative := by
  refine ⟨by show hc 1 = 1; exact hc_one, fun {m n} hmn => ?_⟩
  show hc (m * n) = hc m * hc n
  exact hc_mul hmn

#print axioms hcM_isMultiplicative

/- /solve#4: hm6 + hrec6 for the peer's E32_weakBSD_close5 - only hprime left. -/
theorem hc_rec_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    hc (p ^ (k + 2)) = hc p * hc (p ^ (k + 1)) - (p : ℤ) * hc (p ^ k) := by
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases h13 with h1 | h3
  · obtain ⟨z, hz⟩ := exists_gaussS_split hp h1
    exact hc_split_rec hp hz k
  · haveI := Fact.mk hp
    rw [hc_inert_step h3, hc_inert_prime h3]
    ring

lemma hcA6_eq_hcM : hcA6 = hcM := by ext n; rfl

theorem hm6 : hcA6.IsMultiplicative := by rw [hcA6_eq_hcM]; exact hcM_isMultiplicative

theorem hrec6 : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ k : ℕ,
    hcA6 (p ^ (k + 2)) = hcA6 p * hcA6 (p ^ (k + 1)) - p * hcA6 (p ^ k) := by
  intro p hp hp2 k
  show hc (p ^ (k + 2)) = hc p * hc (p ^ (k + 1)) - p * hc (p ^ k)
  exact hc_rec_odd p hp hp2 k

/-- WeakBSD for y² = x³ - x from ONE remaining hypothesis: the official coefficient at odd primes. -/
theorem E32_weakBSD_of_hprime
    (hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_close5 hm6 hprime hrec6

#print axioms hm6
#print axioms hrec6
#print axioms E32_weakBSD_of_hprime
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
/-! /solve step 14 (/thinkbigger): for EVERY odd prime p, #{(x,y) ∈ F_p² : y² = x³ - x} = p + Σ_x χ(x³ - x)
(the Jacobsthal sum). So a_p(E32) = -Σ_x χ(x³-x) everywhere, and the whole Hecke match reduces to one classical
identity: Jacobsthal(p) = -2a for p = a² + b², a odd, a + b ≡ 1 mod 4. -/
open Finset

theorem card_affine_E32_jacobsthal (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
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
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

/-- the Jacobsthal sum, computable, for the decide checks -/
def jac (p : ℕ) : ℤ :=
  ∑ x ∈ Finset.range p, (if (x ^ 3 + p * p - x) % p = 0 then 0
    else if ∃ y ∈ Finset.range p, (y * y) % p = (x ^ 3 + p * p - x) % p then 1 else -1)

def heckeC (p : ℕ) : ℤ :=
  ((Finset.Icc (-7 : ℤ) 7 ×ˢ Finset.Icc (-7 : ℤ) 7).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum
    (fun ab => ab.1)

/-- the classical identity, checked at the first p ≡ 1 mod 4: -Jacobsthal(p) = Hecke coefficient -/
theorem jacobsthal_eq_hecke_small :
    -jac 5 = heckeC 5 ∧ -jac 13 = heckeC 13 ∧ -jac 17 = heckeC 17 ∧ -jac 29 = heckeC 29 ∧
    -jac 37 = heckeC 37 ∧ -jac 41 = heckeC 41 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
/-! /solve step 16 (/thinkbigger): the Jacobsthal sum of y² = x³ - x is EVEN for every odd prime p
(so a_p(E32) = -S is even, as a_p = 2a requires). Mod 2 the sum counts x with x³ - x ≠ 0, i.e. p - 3. -/
open Finset

lemma roots_E32 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)) = {0, 1, -1} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
  rw [this, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact or_assoc

lemma card_roots_E32 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)).card = 3 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h1 : (1 : ZMod p) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hch).symm
  rw [roots_E32 p hp2]
  refine Finset.card_eq_three.mpr ⟨0, 1, -1, zero_ne_one, ?_, h1, rfl⟩
  rw [Ne, eq_neg_iff_add_eq_zero, zero_add]; exact one_ne_zero

theorem jacobsthal_even (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Even (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)) := by
  have key : ∀ c : ZMod p, Even (quadraticChar (ZMod p) c - if c = 0 then 0 else 1) := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · rcases quadraticChar_dichotomy hc with h | h <;> simp [h, hc]
  have hsplit : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
      = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - x) - if x ^ 3 - x = 0 then 0 else 1)
        + ∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1) := by
    rw [← Finset.sum_add_distrib]; simp
  have hind : ∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1) = (p : ℤ) - 3 := by
    have hc : (univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card = p - 3 := by
      have h : (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)).card
          + (univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card = (univ : Finset (ZMod p)).card := by
        exact Finset.card_filter_add_card_filter_not _
      rw [card_roots_E32 p hp2, card_univ, ZMod.card] at h
      omega
    have hp3 : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le; omega
    rw [show (∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1))
        = ((univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card : ℤ) by
      rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl (fun x _ => ?_); split_ifs <;> simp_all]
    rw [hc]; push_cast [Nat.cast_sub hp3]; ring
  rw [hsplit, hind]
  refine (Finset.even_sum _ (fun x _ => key _)).add ?_
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact ⟨k - 1, by rw [hk]; push_cast; ring⟩
/-! /solve step 17 (/jspace): the twist law of the Jacobsthal sums S(t) = Σ_x χ(x³ - t x):
S(t·u²) = χ(u)·S(t) for every unit u. Corollary: for the congruent-number curves y² = x³ - n² x,
S(n²) = χ(n)·S(1), so every twist's a_p is ±a_p(E32). -/
open Finset

noncomputable def S (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * x)

theorem S_twist (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    S p (t * u ^ 2) = quadraticChar (ZMod p) u * S p t := by
  unfold S
  have hre : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * u ^ 2 * x)
      = ∑ y : ZMod p, quadraticChar (ZMod p) ((u * y) ^ 3 - t * u ^ 2 * (u * y)) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ (fun y => rfl)).symm
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e : (u * y) ^ 3 - t * u ^ 2 * (u * y) = u ^ 2 * (u * (y ^ 3 - t * y)) := by ring
  rw [e, map_mul, map_mul, map_pow, quadraticChar_sq_one hu, one_mul]

theorem S_congruent_twist (p : ℕ) [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    S p (n ^ 2) = quadraticChar (ZMod p) n * S p 1 := by
  have := S_twist p 1 n hn
  rwa [one_mul] at this
/-! /solve step 19 (/kbk rapid r1): the inner lemma of the Jacobsthal second moment:
Σ_t χ((a - t)(b - t)) = -1 for a ≠ b (any finite field of odd characteristic). -/
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- s ↦ 1 - c·s⁻¹ is a bijection of F (with Lean's 0⁻¹ = 0, 0 ↦ 1). -/
def shiftInvEquiv (c : F) (hc : c ≠ 0) : F ≃ F where
  toFun s := 1 - c * s⁻¹
  invFun v := c * (1 - v)⁻¹
  left_inv s := by
    by_cases hs : s = 0
    · simp [hs]
    · simp only [sub_sub_cancel, mul_inv, inv_inv]; field_simp
  right_inv v := by
    by_cases hv : v = 1
    · simp [hv]
    · have h1 : (1 - v) ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      simp only [mul_inv, inv_inv]; field_simp; ring

theorem sum_quadraticChar_mul_shift (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ s : F, quadraticChar F (s * (s - c)) = -1 := by
  have hterm : ∀ s : F, quadraticChar F (s * (s - c))
      = quadraticChar F (1 - c * s⁻¹) - if s = 0 then 1 else 0 := by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · have e : s * (s - c) = s ^ 2 * (1 - c * s⁻¹) := by field_simp
      rw [e, map_mul, map_pow, quadraticChar_sq_one hs, one_mul]; simp [hs]
  have hsum : ∑ x : F, quadraticChar F (1 - c * x⁻¹) = ∑ v : F, quadraticChar F v :=
    Fintype.sum_equiv (shiftInvEquiv c hc) _ _ (fun s => rfl)
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib, hsum,
    quadraticChar_sum_zero hF]
  simp

theorem sum_quadraticChar_two_roots (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ t : F, quadraticChar F ((a - t) * (b - t)) = -1 := by
  have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [← sum_quadraticChar_mul_shift hF hc]
  exact (Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun s => by
    simp only [Equiv.coe_addLeft]; congr 1; ring)).symm

/-! /solve step 20 (/thinkbigger): Jacobsthal SECOND MOMENT for y² = x³ - t x over F_p:
Σ_t S(t)² = p (p - 1) (1 + χ(-1))  - i.e. 2p(p-1) for p ≡ 1 mod 4. With S_twist (s23) this is the two-square
identity (S(1)/2)² + (S(r)/2)² = p. -/

lemma inner_t_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    ∑ t : ZMod p, quadraticChar (ZMod p) ((x ^ 2 - t) * (y ^ 2 - t))
      = if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  split_ifs with h
  · rw [h]
    have hterm : ∀ t : ZMod p, quadraticChar (ZMod p) ((y ^ 2 - t) * (y ^ 2 - t))
        = 1 - if t = y ^ 2 then 1 else 0 := by
      intro t
      by_cases ht : t = y ^ 2
      · simp [ht]
      · rw [← sq, quadraticChar_sq_one' (sub_ne_zero.mpr (Ne.symm ht))]; simp [ht]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
    simp [ZMod.card]
  · exact sum_quadraticChar_two_roots hch h

lemma diag_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ y : ZMod p, (if x ^ 2 = y ^ 2 then quadraticChar (ZMod p) x * quadraticChar (ZMod p) y else 0)
      = if x = 0 then 0 else 1 + quadraticChar (ZMod p) (-1) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  by_cases hx : x = 0
  · subst hx; simp
  · rw [if_neg hx, ← Finset.sum_filter]
    have hfil : (Finset.univ.filter (fun y : ZMod p => x ^ 2 = y ^ 2)) = {x, -x} := by
      ext y; simp [eq_comm (a := x ^ 2), sq_eq_sq_iff_eq_or_eq_neg]
    have hne : x ≠ -x := by
      intro h; apply hx
      have : (2 : ZMod p) * x = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd h2 (Ring.two_ne_zero hch)
      · exact h2
    rw [hfil, Finset.sum_pair hne, ← map_mul, ← map_mul, show x * x = x ^ 2 by ring,
      show x * -x = (-1) * x ^ 2 by ring, map_mul, quadraticChar_sq_one' hx, mul_one]

theorem jacobsthal_second_moment (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - t * x)) ^ 2
      = (p : ℤ) * (p - 1) * (1 + quadraticChar (ZMod p) (-1)) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ := quadraticChar (ZMod p) with hχ
  have step1 : ∀ t : ZMod p, (∑ x : ZMod p, χ (x ^ 3 - t * x)) ^ 2
      = ∑ x : ZMod p, ∑ y : ZMod p, χ x * χ y * χ ((x ^ 2 - t) * (y ^ 2 - t)) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun t _ => step1 t), Finset.sum_comm]
  have step2 : ∀ x : ZMod p, ∑ t : ZMod p, ∑ y : ZMod p, χ x * χ y * χ ((x ^ 2 - t) * (y ^ 2 - t))
      = ∑ y : ZMod p, χ x * χ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, inner_t_sum p hp2 x y]
  rw [Finset.sum_congr rfl (fun x _ => step2 x)]
  have step3 : ∀ x : ZMod p, ∑ y : ZMod p, χ x * χ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1)
      = (p : ℤ) * (∑ y : ZMod p, (if x ^ 2 = y ^ 2 then χ x * χ y else 0)) - χ x * ∑ y : ZMod p, χ y := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun x _ => step3 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    quadraticChar_sum_zero hch]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_congr rfl (fun x _ => diag_sum p hp2 x)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hc]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  push_cast [Nat.cast_sub hp1]
  ring

/-! /solve step 21 (/winner): JACOBSTHAL'S TWO-SQUARE IDENTITY for y² = x³ - x, every prime p ≡ 1 mod 4:
S(1)² + S(r)² = 4p for any non-residue r  (so (S(1)/2)² + (S(r)/2)² = p and |a_p(E32)| = |S(1)| = 2|a|). -/

lemma sum_sq_fiber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (f : ZMod p → ℤ) :
    ∑ u : ZMod p, f (u ^ 2) = ∑ t : ZMod p, (quadraticChar (ZMod p) t + 1) * f t := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := fun u : ZMod p => u ^ 2)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  have h := quadraticChar_card_sqrts hch t
  rw [← h]; congr 2; ext y; simp

lemma S_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : S p 0 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold S
  have : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 0 * x) = quadraticChar (ZMod p) x := by
    intro x
    rw [zero_mul, sub_zero, map_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun x _ => this x), quadraticChar_sum_zero hch]

theorem jacobsthal_two_squares (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp4 : quadraticChar (ZMod p) (-1) = 1) {r : ZMod p} (hr : quadraticChar (ZMod p) r = -1) :
    S p 1 ^ 2 + S p r ^ 2 = 4 * p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hr0 : r ≠ 0 := by intro h; rw [h, quadraticChar_zero] at hr; norm_num at hr
  set χ := quadraticChar (ZMod p)
  -- the second moment in S-notation
  have hM : ∑ t : ZMod p, S p t ^ 2 = 2 * p * (p - 1) := by
    have := jacobsthal_second_moment p hp2
    rw [hp4] at this; unfold S; rw [this]; ring
  -- squares: Σ_u S(u²)² = (p-1) S(1)²
  have hA : ∑ u : ZMod p, S p (u ^ 2) ^ 2 = (p - 1) * S p 1 ^ 2 := by
    have : ∀ u : ZMod p, S p (u ^ 2) ^ 2 = (1 - if u = 0 then 1 else 0) * S p 1 ^ 2 := by
      intro u
      by_cases hu : u = 0
      · simp [hu, S_zero p hp2]
      · have h := S_twist p 1 u hu
        rw [one_mul] at h
        rw [h, mul_pow, quadraticChar_sq_one hu]; simp [hu]
    rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [ZMod.card]
  -- non-squares: Σ_u S(r u²)² = (p-1) S(r)²
  have hB : ∑ u : ZMod p, S p (r * u ^ 2) ^ 2 = (p - 1) * S p r ^ 2 := by
    have : ∀ u : ZMod p, S p (r * u ^ 2) ^ 2 = (1 - if u = 0 then 1 else 0) * S p r ^ 2 := by
      intro u
      by_cases hu : u = 0
      · simp [hu, S_zero p hp2]
      · rw [S_twist p r u hu, mul_pow, quadraticChar_sq_one hu]; simp [hu]
    rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [ZMod.card]
  -- fibres: Σ_u f(u²) = Σ (χt+1) f t ; Σ_u f(r u²) = Σ (1-χt) f t
  have hA' := sum_sq_fiber p hp2 (fun t => S p t ^ 2)
  have hB' : ∑ u : ZMod p, S p (r * u ^ 2) ^ 2 = ∑ t : ZMod p, (1 - χ t) * S p t ^ 2 := by
    rw [sum_sq_fiber p hp2 (fun t => S p (r * t) ^ 2)]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ r hr0) _ (fun y => (1 - χ y) * S p y ^ 2) (fun t => ?_)
    change _ = (1 - χ (r * t)) * S p (r * t) ^ 2
    have : χ (r * t) = - χ t := by rw [map_mul, hr]; ring
    rw [this]; ring
  have key : (p - 1 : ℤ) * (S p 1 ^ 2 + S p r ^ 2) = (p - 1) * (4 * p) := by
    have e1 := hA.symm.trans hA'
    have e2 := hB.symm.trans hB'
    have : (p - 1 : ℤ) * S p 1 ^ 2 + (p - 1) * S p r ^ 2 = 2 * ∑ t : ZMod p, S p t ^ 2 := by
      rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_); ring
    rw [hM] at this; linarith
  have hp1 : (p - 1 : ℤ) ≠ 0 := by
    have := (Fact.out : p.Prime).two_le; omega
  exact mul_left_cancel₀ hp1 key
/-! /solve#2 step 3 (/jspace): 2Q = (0,0) for Q = (i, 1 - i) on y² = x³ - x (i² = -1), in Mathlib's point group. -/
open WeierstrassCurve WeierstrassCurve.Affine

def E32 (F : Type*) [Field F] : WeierstrassCurve.Affine F := ⟨0, 0, 0, -1, 0⟩

variable {F : Type*} [Field F] [DecidableEq F]

lemma one_sub_i_ne (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) : (1 - i) ≠ 0 := by
  intro h'; have : i = 1 := by linear_combination -h'
  rw [this] at hi; exact h2 (by linear_combination hi)

theorem E32_nonsingular_i (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (E32 F).Nonsingular i (1 - i) := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp only [E32]; linear_combination (1 - i) * hi, Or.inr ?_⟩
  simp only [E32]
  intro h
  apply one_sub_i_ne h2 hi
  have : (2 : F) * (1 - i) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2

theorem E32_nonsingular_zero (h2 : (2 : F) ≠ 0) : (E32 F).Nonsingular 0 0 := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp [E32], Or.inl ?_⟩
  simp [E32]

/-- the doubling slope at Q -/
lemma slope_Q (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (E32 F).slope i i (1 - i) (1 - i) = -2 / (1 - i) := by
  have hn : (1 - i) ≠ (E32 F).negY i (1 - i) := by
    simp only [negY, E32]
    intro h; apply one_sub_i_ne h2 hi
    have : (2 : F) * (1 - i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  rw [slope_of_Y_ne rfl hn]
  have hd : (1 - i) - (E32 F).negY i (1 - i) = 2 * (1 - i) := by simp only [negY, E32]; ring
  rw [hd]
  simp only [E32]
  have hne := one_sub_i_ne h2 hi
  field_simp
  linear_combination (3 : F) * hi

theorem two_Q (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (Point.some i (1 - i) (E32_nonsingular_i h2 hi) + Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_zero h2) := by
  have hxy : ¬(i = i ∧ (1 - i) = (E32 F).negY i (1 - i)) := by
    rintro ⟨-, h⟩
    simp only [negY, E32] at h
    apply one_sub_i_ne h2 hi
    have : (2 : F) * (1 - i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2
  rw [Point.add_some hxy]
  have hne := one_sub_i_ne h2 hi
  have hX : (E32 F).addX i i ((E32 F).slope i i (1 - i) (1 - i)) = 0 := by
    rw [slope_Q h2 hi]; simp only [addX, E32]; field_simp; linear_combination (4 - 2 * i) * hi
  have hY : (E32 F).addY i i (1 - i) ((E32 F).slope i i (1 - i) (1 - i)) = 0 := by
    rw [addY, negAddY, hX, slope_Q h2 hi]; simp only [negY, E32]; field_simp
    linear_combination (-1 : F) * hi
  simp only [hX, hY]

theorem E32_nonsingular_root (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    (E32 F).Nonsingular e 0 := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp only [E32]; linear_combination -he, Or.inl ?_⟩
  simp only [E32]; intro h; apply hd; linear_combination -h

theorem E32_root_self_neg (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    -(Point.some e 0 (E32_nonsingular_root h2 he hd) : (E32 F).Point) = Point.some e 0 (E32_nonsingular_root h2 he hd) := by
  rw [Point.neg_some]
  congr 1
  simp [negY, E32]

theorem E32_root_two_torsion (h2 : (2 : F) ≠ 0) {e : F} (he : e ^ 3 - e = 0) (hd : 3 * e ^ 2 - 1 ≠ 0) :
    (2 : ℕ) • (Point.some e 0 (E32_nonsingular_root h2 he hd) : (E32 F).Point) = 0 := by
  rw [two_nsmul]
  nth_rewrite 1 [← E32_root_self_neg h2 he hd]
  exact neg_add_cancel _

/-! /solve#2 step 5 (/jspace): 8 ∣ Nat.card of Mathlib's point group of y² = x³ - x over any field with 2 ≠ 0 that
contains i with i² = -1. S = ⟨Q⟩ has order 4; T₁ = (1,0) ∉ S has order 2 in E/S. -/

section eight
variable (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1)

lemma e0 : (0 : F) ^ 3 - 0 = 0 := by ring
lemma e1 : (1 : F) ^ 3 - 1 = 0 := by ring
lemma d0 : 3 * (0 : F) ^ 2 - 1 ≠ 0 := by norm_num
lemma d1 (h2 : (2 : F) ≠ 0) : 3 * (1 : F) ^ 2 - 1 ≠ 0 := by
  intro h; apply h2; linear_combination h

/-- Q has additive order 4. -/
theorem addOrderOf_Q :
    addOrderOf (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 4 := by
  have hT0 : (Point.some 0 0 (E32_nonsingular_zero h2) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_root h2 e0 d0) := rfl
  have h2Q : (2 : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_zero h2) := by
    rw [two_nsmul, two_Q h2 hi]
  have h4Q : (2 ^ (1 + 1) : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 0 := by
    rw [show (2 ^ (1 + 1) : ℕ) = 2 * 2 by norm_num, mul_nsmul, h2Q, hT0, E32_root_two_torsion h2 e0 d0]
  have hn : ¬ (2 ^ 1 : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 0 := by
    rw [pow_one, h2Q]; exact Point.some_ne_zero _
  have := addOrderOf_eq_prime_pow (p := 2) hn h4Q
  simpa using this

/-- T₁ = (1, 0) is not a multiple of Q. -/
theorem T1_not_mem :
    (Point.some 1 0 (E32_nonsingular_root h2 e1 (d1 h2)) : (E32 F).Point) ∉
      AddSubgroup.zmultiples (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) := by
  set Q : (E32 F).Point := Point.some i (1 - i) (E32_nonsingular_i h2 hi)
  intro hm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have hord : addOrderOf Q = 4 := addOrderOf_Q h2 hi
  have hk4 : k • Q = (k % 4) • Q := by
    have := mod_addOrderOf_zsmul Q k; rw [hord] at this; exact this.symm
  have hi1 : i ≠ 1 := by
    intro h; rw [h] at hi; apply h2; linear_combination hi
  rw [hk4] at hk
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] at hk
  · simp at hk
  · simp only [one_zsmul, Q] at hk
    exact hi1 (Point.some.inj hk).1
  · have : (2 : ℤ) • Q = Point.some 0 0 (E32_nonsingular_zero h2) := by
      rw [show (2 : ℤ) • Q = (2 : ℕ) • Q by norm_cast, two_nsmul, two_Q h2 hi]
    rw [this] at hk
    exact zero_ne_one (Point.some.inj hk).1
  · have : (3 : ℤ) • Q = -Q := by
      have h4 : (4 : ℤ) • Q = 0 := by
        have := addOrderOf_nsmul_eq_zero Q; rw [hord] at this; exact_mod_cast this
      have : (3 : ℤ) • Q = (4 : ℤ) • Q - Q := by rw [sub_eq_add_neg, ← neg_one_zsmul, ← add_zsmul]; norm_num
      rw [this, h4, zero_sub]
    rw [this, Point.neg_some] at hk
    exact hi1 (Point.some.inj hk).1

/-- 8 divides the size of the point group. -/
theorem eight_dvd_card_points (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    8 ∣ Nat.card (E32 F).Point := by
  set Q : (E32 F).Point := Point.some i (1 - i) (E32_nonsingular_i h2 hi)
  set S := AddSubgroup.zmultiples Q
  set T : (E32 F).Point := Point.some 1 0 (E32_nonsingular_root h2 e1 (d1 h2))
  have hS : Nat.card S = 4 := by rw [Nat.card_zmultiples, addOrderOf_Q h2 hi]
  have hTq : addOrderOf (QuotientAddGroup.mk T : (E32 F).Point ⧸ S) = 2 := by
    apply addOrderOf_eq_prime
    · rw [two_nsmul, ← QuotientAddGroup.mk_add, ← two_nsmul, E32_root_two_torsion h2 e1 (d1 h2)]; rfl
    · intro h
      exact T1_not_mem h2 hi ((QuotientAddGroup.eq_zero_iff T).mp h)
  have hdq : 2 ∣ Nat.card ((E32 F).Point ⧸ S) := hTq ▸ addOrderOf_dvd_natCard _
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S, hS]
  obtain ⟨m, hm⟩ := hdq
  exact ⟨m, by rw [hm]; ring⟩
end eight

/-! /solve#2 step 6 (/thinkbigger): 8 ∣ #E32(F_p) for EVERY prime p ≡ 1 mod 4, on Mathlib's point type over ZMod p. -/
#check @ZMod.exists_sq_eq_neg_one_iff

theorem eight_dvd_card_points_zmod (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    8 ∣ Nat.card (E32 (ZMod p)).Point := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨i, hi⟩ := hsq
  exact eight_dvd_card_points h2 (i := i) (by rw [hi]; ring)
/-! sign of a_p(E32), arithmetic half: if p = a² + b² (a odd, b even, a + b ≡ 1 mod 4) and c = ±2a with
c ≡ p + 1 (mod 8)  [which is 8 ∣ #E = p + 1 - c], then c = 2a. So 8 ∣ #E(F_p) is exactly the missing sign. -/

lemma key8 : ∀ x y : ZMod 8, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) → (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) →
    (x + y = 1 ∨ x + y = 5) → -2 * x - (x ^ 2 + y ^ 2 + 1) ≠ 0 := by decide

lemma zmod8_cases (a : ℤ) : (a : ZMod 8) = ((a % 8 : ℤ) : ZMod 8) := by
  have h := ZMod.intCast_mod a 8
  push_cast at h
  exact h.symm

theorem sign_from_mod8 (a b c : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) (hab : (a + b) % 4 = 1)
    (hc : c = 2 * a ∨ c = -2 * a) (h8 : (8 : ℤ) ∣ c - (a ^ 2 + b ^ 2 + 1)) : c = 2 * a := by
  rcases hc with h | h
  · exact h
  · exfalso
    subst h
    have hz : ((-2 * a - (a ^ 2 + b ^ 2 + 1) : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
    push_cast at hz
    have hx : (a : ZMod 8) = 1 ∨ (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 5 ∨ (a : ZMod 8) = 7 := by
      rw [zmod8_cases a]
      have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hy : (b : ZMod 8) = 0 ∨ (b : ZMod 8) = 2 ∨ (b : ZMod 8) = 4 ∨ (b : ZMod 8) = 6 := by
      rw [zmod8_cases b]
      have : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hs : (a : ZMod 8) + (b : ZMod 8) = 1 ∨ (a : ZMod 8) + (b : ZMod 8) = 5 := by
      rw [← Int.cast_add, zmod8_cases (a + b)]
      have : (a + b) % 8 = 1 ∨ (a + b) % 8 = 5 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    exact key8 _ _ hx hy hs hz

/- /solve#4 step 3 (/jspace): SPLIT-PRIME VALUE FROM JACOBSTHAL - for p prime, any integers S1, Sr with
   S1² + Sr² = 4p, S1 even and 8 ∣ p + 1 + S1 force hc p = -S1. (Instantiated by s28 / s22 / t6+join5 / s20.) -/
lemma mod8_key : ∀ x y : ZMod 8, x ^ 2 + y ^ 2 + 1 + 2 * x = 0 →
    (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧ (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) := by decide

theorem hc_split_from_jacobsthal {p : ℕ} (hp : p.Prime) {S1 Sr : ℤ}
    (h4 : S1 ^ 2 + Sr ^ 2 = 4 * p) (he : Even S1) (h8 : (8 : ℤ) ∣ (p : ℤ) + 1 + S1) :
    hc p = -S1 := by
  obtain ⟨x, hx⟩ := he
  have hS1 : S1 = 2 * x := by rw [hx]; ring
  have hSr : Even Sr := by
    have : Even (Sr ^ 2) := ⟨2 * p - 2 * x ^ 2, by rw [hS1] at h4; linarith⟩
    exact (Int.even_pow.mp this).1
  obtain ⟨y', hy'⟩ := hSr
  have hxy : x ^ 2 + y' ^ 2 = (p : ℤ) := by rw [hS1, hy'] at h4; nlinarith
  -- parities mod 8
  have h8' : ((x ^ 2 + y' ^ 2 + 1 + 2 * x : ℤ) : ZMod 8) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr
    rw [hxy, ← hS1]; exact h8
  push_cast at h8'
  obtain ⟨hxo, hye⟩ := mod8_key _ _ h8'
  have hxodd : x % 2 = 1 := by
    rw [zmod8_cases x] at hxo
    have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
      have h := Int.emod_nonneg x (by norm_num : (8:ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos x (by norm_num : (0:ℤ) < 8)
      interval_cases hm : x % 8 <;> simp_all <;> revert hxo <;> decide
    omega
  have hyeven : y' % 2 = 0 := by
    rw [zmod8_cases y'] at hye
    have : y' % 8 = 0 ∨ y' % 8 = 2 ∨ y' % 8 = 4 ∨ y' % 8 = 6 := by
      have h := Int.emod_nonneg y' (by norm_num : (8:ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos y' (by norm_num : (0:ℤ) < 8)
      interval_cases hm : y' % 8 <;> simp_all <;> revert hye <;> decide
    omega
  -- a normalized z of norm p
  obtain ⟨z, hz⟩ : ∃ z, z ∈ gaussS p := by
    rcases exists_normalized_rotation x y' (by omega) with hN | hN | hN | hN
    · exact ⟨_, toG_mem_gaussS hxy hN⟩
    · exfalso; unfold Normd at hN; omega
    · exact ⟨_, toG_mem_gaussS (by linarith [hxy] : (-x) ^ 2 + (-y') ^ 2 = (p : ℤ)) hN⟩
    · exfalso; unfold Normd at hN; omega
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  have hpm := two_sq_odd_eq hp hz hxy hxodd hyeven
  have hre : z.re * z.re + z.im * z.im = (p : ℤ) := by
    have := Nz; rw [Zsqrtd.norm_def] at this; linarith
  unfold NormdG Normd at Dz
  have hsign := sign_from_mod8 z.re z.im (-S1) Dz.1 Dz.2.1 Dz.2.2
    (by rcases hpm with h | h <;> [right; left] <;> rw [hS1, h] <;> ring)
    (by
      have : -S1 - (z.re ^ 2 + z.im ^ 2 + 1) = -((p : ℤ) + 1 + S1) := by nlinarith [hre]
      rw [this]; exact (Int.dvd_neg).mpr h8)
  rw [hc_prime_eq_two_re hp hz, ← hsign]

#print axioms hc_split_from_jacobsthal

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

/- /solve#4 step 14: hprime reduced to ONE official-side bridge - the point count. -/
theorem hcA6_odd_prime (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    hcA6 p = (p : ℤ) - ((Finset.univ.filter
      (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ) := by
  rw [show hcA6 p = hc p from rfl]
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases h13 with h1 | h3
  · exact hc_split_prime p h1
  · rw [hc_inert_prime h3, card_affine_E32 p h3]; ring

theorem E32_weakBSD_of_count
    (hcount : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → E32Q.LFunction p = (p : ℤ) - ((Finset.univ.filter
      (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card : ℤ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_hprime (fun p hp hp2 => by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [hcount p hp2, hcA6_odd_prime p hp2])

#print axioms E32_weakBSD_of_count
open IsDedekindDomain in
theorem WeierstrassCurve.LFunction_apply_prime_of_good (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)) :
    E.LFunction (Rat.HeightOneSpectrum.primesEquiv v : ℕ) =
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) + 1 -
        Nat.card (((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  set p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ) with hp_def
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_prime_single _ ?hf ?h1 hp v ?h0]
  · have := WeierstrassCurve.localEulerFactor_apply_card_of_good (v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) hgood (hq v)
    rwa [hcard v] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨k, hk⟩
    rw [hcard w] at hk
    have := (Nat.Prime.pow_eq_iff hp).1 hk
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext this.1))

/- /solve run 7 step 1 (/impossible): E32's a_p at EVERY odd prime = p + 1 - #(Mathlib's reduction). -/
theorem E32_ap_formula (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E32Q.LFunction p = (p : ℤ) + 1 -
      Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    rw [int_mem_place_iff, hpv]
    intro hd
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast hd))
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E32Q v (E32_good_at_odd v hodd)
  rw [hpv] at h
  exact h

#print axioms E32_ap_formula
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

/- /solve run 7 step 2 (/thinkbigger): the reduction count at every prime p >= 5 is the ZMod p count + 1. -/
open WeierstrassCurve IsDedekindDomain in
theorem E32_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E32Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hgood := E32_good_at_odd w hodd
  have h64 : ((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    apply hodd
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    exact w.isPrime.mem_of_pow_mem 6 this
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩
  have hEq : W'.baseChange K = E32Q.baseChange K := by
    ext <;> simp [W', E32Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map]
  have h64p : (64 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow this))
  have hEΔ : E.Δ = 64 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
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
  haveI : (((E32Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E32Q_Δ, map_ofNat]
    simpa using dvr_val_unit w h64
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E32Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
  constructor <;> intro h <;> linear_combination h

#print axioms E32_red_count_ge5

/- /solve#4 step 18 (/thinkbigger): E32-SPECIALIZED INTEGRALITY - for a model with a1 = a2 = a3 = a6 = 0,
   a4 = -1 (y² = x³ - x), the shifts t and r of any change to another integral model with v(u) = 1 are
   integral using ONLY v(2) = 1 (no v(3): covers p = 3). -/
theorem val_le_one_of_cube_sub' {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {x : K} (h : v (x ^ 3 - x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h13 : v x ^ 1 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h13
  have hlt : v (-x) < v (x ^ 3) := by rwa [Valuation.map_neg, map_pow]
  have heq : v (x ^ 3 + -x) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hlt
  rw [← sub_eq_add_neg, map_pow] at heq
  rw [heq] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx h13) h) (lt_irrefl 1)

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

local notation "v" => valuation K (maximalIdeal R)

theorem valuation_t_le_one_E32 (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.t ≤ 1 := by
  have key : (2 : K) * C.t = (C.u : K) ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ := by
    rw [variableChange_a₃]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₃ + C.r * W.a₁ + 2 * C.t) *
      (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K) + ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 2) * this
  rw [ha1, ha3, mul_zero, sub_zero, sub_zero] at key
  have hle : v ((2 : K) * C.t) ≤ 1 := by
    rw [key, map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₃_le_one R (C • W)
  rwa [map_mul, h2, one_mul] at hle

theorem valuation_r_le_one_E32 (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha4 : W.a₄ = -1) (ha6 : W.a₆ = 0)
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.r ≤ 1 := by
  have ht := valuation_t_le_one_E32 R W C ha1 ha3 hu h2
  have key : C.r ^ 3 - C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by
    rw [variableChange_a₆, ha1, ha2, ha3, ha4, ha6]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    have h6 : ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 6 = 1 := by rw [this, one_pow]
    linear_combination (-(C.r ^ 3 - C.r - C.t ^ 2)) * h6
  apply val_le_one_of_cube_sub' v
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, hu, one_pow, one_mul]
    rw [← integralModel_a₆_eq R (C • W)]; exact valuation_le_one _ _
  · rw [map_pow]; exact pow_le_one₀ zero_le' ht

end WeierstrassCurve

#print axioms WeierstrassCurve.valuation_r_le_one_E32

/-! /solve#4 kbk r1: join5's minimal-model chain CLONED for E32-shaped curves - h3 replaced by the
coefficient shape (a1=a2=a3=a6=0, a4=-1), so p = 3 is covered. -/
section JoinE32
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_integral_variableChange_E32 (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha4 : W.a₄ = -1) (ha6 : W.a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r
    (valuation_r_le_one_E32 R W C ha1 ha2 ha3 ha4 ha6 hu h2)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one_E32 R W C ha1 ha3 hu h2)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

theorem card_reduction_minimal_eq_E32 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0)
    (ha4 : (W'⁄K).a₄ = -1) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        ((C • (W'⁄K)).reduction R).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W'.map (IsLocalRing.residue R)).toAffine.Equation xy.1 xy.2} := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange_E32 R (W'⁄K) C ha1 ha2 ha3 ha4 ha6 hW hCW h2
  rw [reduction_variableChange_eq R W' C']
  exact card_solutions_variableChange _ _

theorem card_point_reduction_minimal_eq_E32 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0)
    (ha4 : (W'⁄K).a₄ = -1) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    card_reduction_minimal_eq_E32 R W' C ha1 ha2 ha3 ha4 ha6 hW hCW h2]

theorem card_point_minimal_reduction_E32 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0)
    (ha4 : (W'⁄K).a₄ = -1) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_minimal_eq_E32 R W' (exists_isMinimal R (W'⁄K)).choose ha1 ha2 ha3 ha4 ha6
    hW (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2

end JoinE32

#print axioms card_point_minimal_reduction_E32

/- /solve#4 step 20: THE REDUCTION COUNT AT EVERY ODD PRIME (p = 3 included, via the E32 join), and the CLOSE. -/
open WeierstrassCurve IsDedekindDomain in
theorem E32_red_count_odd (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E32Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have hgood := E32_good_at_odd w hodd
  have h64 : ((64 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    apply hodd
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    exact w.isPrime.mem_of_pow_mem 6 this
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩
  have hEq : W'.baseChange K = E32Q.baseChange K := by
    ext <;> simp [W', E32Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -1, 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map]
  have h64p : (64 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow this))
  have hEΔ : E.Δ = 64 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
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
  haveI : (((E32Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E32Q_Δ, map_ofNat]
    simpa using dvr_val_unit w h64
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc4 : (W'.baseChange K).a₄ = -1 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_E32 R W' hc1 hc2 hc3 hc4 hc6 hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E32Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
  constructor <;> intro h <;> linear_combination h

#print axioms E32_red_count_odd

/-- **WEAK BSD FOR y² = x³ - x**, unconditional. -/
theorem E32_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  apply E32_weakBSD_of_count
  intro p hpF hp2
  have hap := E32_ap_formula p hpF.out hp2
  simp only at hap
  rw [hap]
  have hc := E32_red_count_odd p hp2
  simp only at hc
  rw [hc]
  push_cast
  ring

#print axioms E32_weakBSD

/-- /solve#5 step 5 (/jspace): coefficients decide everything - any E' whose a_n agree with E32's
at every n, and with E32's rank, satisfies WeakBSD. -/
theorem weakBSD_E32_of_coeff (E' : WeierstrassCurve.Affine ℚ)
    (hc : E32R.E.LFunction = E'.LFunction)
    (hr : Module.finrank ℤ E32R.E.Point = Module.finrank ℤ E'.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' := by
  have hL : E32R.E.LSeries = E'.LSeries := by
    first
    | (unfold WeierstrassCurve.Affine.LSeries; rw [hc])
    | (simp only [WeierstrassCurve.Affine.LSeries, hc])
    | (show LSeries _ = LSeries _; rw [hc])
  obtain ⟨L, ⟨hm, hs⟩, ho⟩ := E32_weakBSD
  exact ⟨L, ⟨hm, fun s hs' => (hs s hs').trans (by rw [hL])⟩, by rw [ho, hr]⟩

#print axioms weakBSD_E32_of_coeff
/-! /solve#5 step 10 (/thinkbigger): the L-function of ANY curve over ANY number field is a function of
its local minimal models alone - the universal model-invariance reduction. -/
open IsDedekindDomain

theorem localEulerFactor_congr_minimal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W W' : WeierstrassCurve K)
    (h : WeierstrassCurve.minimal R W = WeierstrassCurve.minimal R W') :
    WeierstrassCurve.localEulerFactor R W = WeierstrassCurve.localEulerFactor R W' := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    WeierstrassCurve.localPolynomial
  congr!

theorem LFunction_congr_minimal {K : Type*} [Field K] [NumberField K] (W W' : WeierstrassCurve K)
    (h : ∀ p : HeightOneSpectrum (NumberField.RingOfIntegers K),
      WeierstrassCurve.minimal (p.adicCompletionIntegers K) (W.baseChange (p.adicCompletion K)) =
      WeierstrassCurve.minimal (p.adicCompletionIntegers K) (W'.baseChange (p.adicCompletion K))) :
    W.LFunction = W'.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  exact localEulerFactor_congr_minimal _ _ _ (h p)

#print axioms LFunction_congr_minimal

/-- /solve#5 step 12 (/thinkbigger): the E32 close spreads to EVERY curve over Q whose local minimal
models agree with E32's at every place and whose rank matches - no L-function analysis left. -/
theorem weakBSD_E32_of_minimal (E' : WeierstrassCurve.Affine ℚ)
    (h : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E32R.E.baseChange (p.adicCompletion ℚ)) =
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E'.baseChange (p.adicCompletion ℚ)))
    (hr : Module.finrank ℤ E32R.E.Point = Module.finrank ℤ E'.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' :=
  weakBSD_E32_of_coeff E' (LFunction_congr_minimal _ _ h) hr

#print axioms weakBSD_E32_of_minimal
section TwistPart
open ArithmeticFunction

/-! /solve#2 step 2: W2(b) GENERAL. A twist of a multiplicative coefficient sequence is decided on prime
powers: if b(p^k) = χ(p)^k · a(p^k) for every prime power, then b(n) = χ(n) · a(n) for every n. With
twist_charsum (a_p level) and the Hecke recursion this gives the full L-series coefficient match for every E_n. -/

theorem twist_of_prime_powers {R : Type*} [CommRing R] {a b : ArithmeticFunction R} (χ : ℕ →* R)
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative)
    (hpp : ∀ p k : ℕ, p.Prime → b (p ^ k) = χ p ^ k * a (p ^ k)) (n : ℕ) (hn : n ≠ 0) :
    b n = χ n * a n := by
  set c : ArithmeticFunction R := ⟨fun m => if m = 0 then 0 else χ m * a m, by simp⟩ with hc
  have hcm : c.IsMultiplicative := by
    refine ⟨by simp [c, ha.map_one], fun {m n} hmn => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [c]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c]
    simp [c, Nat.mul_ne_zero hm.ne' hn.ne', hm.ne', hn.ne', ha.map_mul_of_coprime hmn]
    ring
  have heq : b = c := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers b hb c hcm]
    intro p k hp
    simp only [c, coe_mk, pow_ne_zero k hp.ne_zero, if_false, map_pow]
    exact hpp p k hp
  rw [heq]
  simp [c, hn]

/-! /solve#2 step 3: THE PRIME-POWER TWIST STEP. Two sequences obeying the same Hecke recursion
u(k+2) = a_p·u(k+1) - p·u(k) and v(k+2) = (e·a_p)·v(k+1) - p·v(k) with u 0 = v 0 = 1, u 1 = a_p, v 1 = e·a_p
and e² = 1 satisfy v k = e^k · u k for every k. Feeds twist_of_prime_powers (t3_r27) from twist_charsum (t3_r12). -/

theorem hecke_twist {R : Type*} [CommRing R] (ap p e : R) (he : e * e = 1) (u v : ℕ → R)
    (hu0 : u 0 = 1) (hu1 : u 1 = ap) (hu : ∀ k, u (k + 2) = ap * u (k + 1) - p * u k)
    (hv0 : v 0 = 1) (hv1 : v 1 = e * ap) (hv : ∀ k, v (k + 2) = (e * ap) * v (k + 1) - p * v k) :
    ∀ k, v k = e ^ k * u k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [hu0, hv0]
    | 1 => simp [hu1, hv1]
    | k + 2 =>
      rw [hv, hu, ih (k + 1) (by omega), ih k (by omega)]
      have he2 : e ^ (k + 2) = e ^ k * (e * e) := by ring
      have he1 : e ^ (k + 1) = e ^ k * e := by ring
      rw [he2, he1, he]
      ring_nf
      rw [show e ^ 2 = e * e by ring, he]
      ring

/-- /solve#2 step 4: THE COEFFICIENT TWIST, COMPOSED. Multiplicative a, b with b(p^k) given at bad primes as
χ(p)^k a(p^k), and at good primes both obeying the Hecke recursion with traces a_p and χ(p) a_p (χ(p)² = 1):
then b = χ · a everywhere. Feeds the E_n = twist-of-32a coefficient match from point counts. -/
theorem twist_of_hecke {R : Type*} [CommRing R] {a b : ArithmeticFunction R} (χ : ℕ →* R)
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (good : ℕ → Prop) (q : ℕ → R)
    (hsq : ∀ p, p.Prime → good p → χ p * χ p = 1)
    (hag : ∀ p k, p.Prime → good p → a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - q p * a (p ^ k))
    (hbg : ∀ p k, p.Prime → good p → b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - q p * b (p ^ k))
    (hp1 : ∀ p, p.Prime → good p → b p = χ p * a p)
    (hbad : ∀ p k, p.Prime → ¬ good p → b (p ^ k) = χ p ^ k * a (p ^ k))
    (n : ℕ) (hn : n ≠ 0) : b n = χ n * a n := by
  refine twist_of_prime_powers χ ha hb (fun p k hp => ?_) n hn
  by_cases hg : good p
  · have := hecke_twist (a p) (q p) (χ p) (hsq p hp hg) (fun k => a (p ^ k)) (fun k => b (p ^ k))
      (by simp [ha.map_one]) (by simp) (fun k => hag p k hp hg)
      (by simp [hb.map_one]) (by simp [hp1 p hp hg]) (fun k => by rw [hbg p k hp hg, hp1 p hp hg]) k
    exact this
  · exact hbad p k hp hg
end TwistPart

/-- /solve#2 step 6: THE TWIST ON MATHLIB'S LFunction. For any two curves E, E' over ℚ and any ±1 character χ:
if both LFunctions obey the Hecke recursion at good primes with E.LFunction p = χ p · E'.LFunction p there, and
the bad prime powers twist correctly, then E.LFunction n = χ n · E'.LFunction n for every n ≠ 0.
(Multiplicativity is the peers' WeierstrassCurve.LFunction_isMultiplicative.) -/
theorem LFunction_twist (E E' : WeierstrassCurve ℚ) (χ : ℕ →* ℤ) (good : ℕ → Prop) (q : ℕ → ℤ)
    (hsq : ∀ p, p.Prime → good p → χ p * χ p = 1)
    (hrec : ∀ p k, p.Prime → good p →
      E'.LFunction (p ^ (k + 2)) = E'.LFunction p * E'.LFunction (p ^ (k + 1)) - q p * E'.LFunction (p ^ k))
    (hrec' : ∀ p k, p.Prime → good p →
      E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) - q p * E.LFunction (p ^ k))
    (hp1 : ∀ p, p.Prime → good p → E.LFunction p = χ p * E'.LFunction p)
    (hbad : ∀ p k, p.Prime → ¬ good p → E.LFunction (p ^ k) = χ p ^ k * E'.LFunction (p ^ k))
    (n : ℕ) (hn : n ≠ 0) : E.LFunction n = χ n * E'.LFunction n :=
  twist_of_hecke χ (WeierstrassCurve.LFunction_isMultiplicative E')
    (WeierstrassCurve.LFunction_isMultiplicative E) good q hsq hrec hrec' hp1 hbad n hn

/-! /solve#2 step 7 kbk r1: E_5 : y² = x³ - 25x, the Hecke recursion of its Mathlib LFunction at every
prime p ∤ 10 (Δ = 10⁶), cloned from the peers' E32 pattern. -/
section E5part
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

def E5Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -25, 0⟩

theorem E5Q_Δ : E5Q.Δ = 1000000 := by
  simp [E5Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance E5_isIntegral (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (E5Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -25, 0⟩, by
    ext <;> simp [E5Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;>
      first | rfl | norm_cast | (push_cast; rfl) | simp⟩⟩

theorem E5_good_at (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (h5 : ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hD : ((1000000 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases v.isPrime.mem_or_mem this with h' | h'
    · exact h2 (v.isPrime.mem_of_pow_mem 6 h')
    · exact h5 (v.isPrime.mem_of_pow_mem 6 h')
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E5Q_Δ, map_ofNat]
    have := dvr_val_unit v hD
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

theorem E5_LFunction_rec (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (k : ℕ) :
    E5Q.LFunction (p ^ (k + 2)) =
      E5Q.LFunction p * E5Q.LFunction (p ^ (k + 1)) - (p : ℤ) * E5Q.LFunction (p ^ k) := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have := WeierstrassCurve.LFunction_rec_of_good E5Q v
    (E5_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 5 (by norm_num) (Ne.symm h5))) k
  simpa only [hpv] using this
end E5part

/-! /solve#2 step 8: E_5 ADDITIVE AT 2. v₂(Δ) = v₂(10⁶) = 6 and v₂(c₄) = v₂(1200) = 4, the exact E32 pattern,
so Mathlib's local factor is 1 and E5Q.LFunction (2^k) = 0 for k ≥ 1. -/
section E5two
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem E5Q_c₄ : E5Q.c₄ = 1200 := by
  simp [E5Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem E5_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (2 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h2 := dvr_val_two v hv
  have h5 := hu 15625 (by decide)
  have h75 := hu 75 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E5Q_Δ, E5Q_c₄, map_ofNat]
  constructor
  · rw [show (1000000 : v.adicCompletion ℚ) = 2 ^ 6 * ((15625 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h5, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (1200 : v.adicCompletion ℚ) = 2 ^ 4 * ((75 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h75, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem E5_localEulerFactor_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (k : ℕ) (hk : 1 ≤ k) :
    (E5Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_hasGoodReduction_minimal _ _ (E5_vals_at_two v hv).1)
    (not_hasMultiplicativeReduction_minimal _ _ (E5_vals_at_two v hv).1 (E5_vals_at_two v hv).2)
    (fun h => not_hasMultiplicativeReduction_minimal _ _ (E5_vals_at_two v hv).1 (E5_vals_at_two v hv).2
      h.toHasMultiplicativeReduction)
    (by rw [card_residueField_adicCompletionIntegers_rat]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

theorem E5_LFunction_two_pow (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    E5Q.LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := E5_localEulerFactor_two v hv k hk
    rwa [hcard v, hp2] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E5Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))

theorem E5_LFunction_ppow_two (k : ℕ) (hk : 1 ≤ k) : E5Q.LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact E5_LFunction_two_pow v hv hp2 k hk
end E5two

/-! /solve#2 step 8b: NOT MULTIPLICATIVE WHEN v(c₄) = exp(-2), for ANY Weierstrass curve over a ℚ-completion:
a unit c₄' = u⁻⁴c₄ would need v(u⁻¹)⁴ = exp 2, impossible (4 ∤ 2). Closes E_5 additive at 5. -/
section E5five
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem no_unit_c4_of_val_two {K : Type*} [Field K] (val : Valuation K ℤᵐ⁰) (W : WeierstrassCurve K)
    (hc : val W.c₄ = exp (-2 : ℤ)) (C : WeierstrassCurve.VariableChange K)
    (hc' : val (C • W).c₄ = 1) : False := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  set x := val (C.u⁻¹ : Kˣ)
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hc'; simp at hc'
  have hx : exp (log x) = x := WithZero.exp_log hx0
  rw [← hx, ← WithZero.exp_nsmul, ← WithZero.exp_add] at hc'
  have := WithZero.exp_injective (hc'.trans WithZero.exp_zero.symm)
  simp only [nsmul_eq_mul, smul_eq_mul] at this
  push_cast at this
  omega

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem not_mult_minimal_of_c4_two (W : WeierstrassCurve (v.adicCompletion ℚ))
    [WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) W]
    (hc : HeightOneSpectrum.valuation (v.adicCompletion ℚ) (maximalIdeal (v.adicCompletionIntegers ℚ)) W.c₄
      = exp (-2 : ℤ)) :
    ¬ (W.minimal (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) := by
  intro h
  exact no_unit_c4_of_val_two _ W hc _ h.multiplicativeReduction

theorem E5_vals_at_five (hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = exp (-1 : ℤ)) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (5 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h64 := hu 64 (by decide)
  have h48 := hu 48 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E5Q_Δ, E5Q_c₄, map_ofNat]
  constructor
  · rw [show (1000000 : v.adicCompletion ℚ) = 5 ^ 6 * ((64 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h5, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (1200 : v.adicCompletion ℚ) = 5 ^ 2 * ((48 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h5, h48, mul_one, ← WithZero.exp_nsmul]; norm_num
end E5five

/-! /solve#2 step 7: THE FROZEN W2(b) TARGET for E_5. Mathlib's LFunction of y² = x³ - 25x is the χ₅-twist of
the LFunction of y² = x³ - x (32a). Recursions + multiplicativity + twist machinery are wired; the two
remaining inputs (point-count twist at good p, bad primes 2 and 5) are the named sorries. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

noncomputable def χ5 : ℕ →* ℤ :=
  (quadraticChar (ZMod 5)).toMonoidHom.comp (Nat.castRingHom (ZMod 5)).toMonoidHom

theorem χ5_sq (p : ℕ) (h5 : p ≠ 5) (hp : p.Prime) : χ5 p * χ5 p = 1 := by
  have hne : ((p : ℕ) : ZMod 5) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h).symm
  change quadraticChar (ZMod 5) (p : ZMod 5) * quadraticChar (ZMod 5) (p : ZMod 5) = 1
  rw [← sq]; exact quadraticChar_sq_one hne

/-- GAP (W2(b) inputs): the point-count twist at good primes. -/
theorem E5_ap_twist (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    E5Q.LFunction p = χ5 p * E32Q.LFunction p := by
  sorry

/-- GAP (W2(b) inputs): the bad primes 2 and 5. -/
theorem E5_bad_twist (p k : ℕ) (hp : p.Prime) (hbad : ¬ (p ≠ 2 ∧ p ≠ 5)) :
    E5Q.LFunction (p ^ k) = χ5 p ^ k * E32Q.LFunction (p ^ k) := by
  sorry

/-- THE COEFFICIENT MATCH for E_5, wired end to end (OPEN only at the two named inputs above). -/
theorem E5_coeff_match (n : ℕ) (hn : n ≠ 0) : E5Q.LFunction n = χ5 n * E32Q.LFunction n :=
  LFunction_twist E5Q E32Q χ5 (fun p => p ≠ 2 ∧ p ≠ 5) (fun p => (p : ℤ))
    (fun p hp hg => χ5_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E5_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E5_ap_twist p hp hg.1 hg.2)
    (fun p k hp hb => E5_bad_twist p k hp hb) n hn

/-! /solve#2 step 9: E_5 ADDITIVE AT 5 and the bad-prime twist, sorry-free. -/
section E5fiveB
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_five (hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 5) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((5 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((5 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((5 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((5 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

theorem E5_LFunction_five_pow (hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp5 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 5) (k : ℕ) (hk : 1 ≤ k) :
    E5Q.LFunction (5 ^ k) = 0 := by
  have hvals := E5_vals_at_five v hv (dvr_val_five v hv)
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : (E5Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  have h5p : Nat.Prime 5 := by norm_num
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 h5p v ?ht k]
  · rwa [hcard v, hp5] at hloc
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E5Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) (by norm_num : 1 < 5)
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 5 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp h5p).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp5.symm)))

theorem E5_LFunction_ppow_five (k : ℕ) (hk : 1 ≤ k) : E5Q.LFunction (5 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
    (⟨5, by norm_num⟩ : Nat.Primes)
  have hp5 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 5 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp5]; rfl
  exact E5_LFunction_five_pow v hv hp5 k hk
end E5fiveB

/-- W2(b) BAD PRIMES, sorry-free: the twist at 2 and 5 for every power. -/
theorem E5_bad_twist_full (p k : ℕ) (hp : p.Prime) (hbad : ¬ (p ≠ 2 ∧ p ≠ 5)) :
    E5Q.LFunction (p ^ k) = χ5 p ^ k * E32Q.LFunction (p ^ k) := by
  have hp25 : p = 2 ∨ p = 5 := by tauto
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(WeierstrassCurve.LFunction_isMultiplicative E5Q).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one]
  · rcases hp25 with rfl | rfl
    · rw [E5_LFunction_ppow_two k hk, E32_LFunction_ppow_zero k hk, mul_zero]
    · have h5 : χ5 5 = 0 := by
        change quadraticChar (ZMod 5) ((5 : ℕ) : ZMod 5) = 0
        rw [show ((5 : ℕ) : ZMod 5) = 0 by decide]
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [E5_LFunction_ppow_five k hk, h5, zero_pow (by omega), zero_mul]

/- /solve#2 step 10: E_5's a_p as Mathlib's point count, every p ∤ 10. With E32_ap_formula, E5_ap_twist reduces
to the count identity #Ẽ₅(F_p) - p - 1 = χ₅(p)·(#Ẽ₁(F_p) - p - 1) on the minimal reductions. -/
theorem E5_ap_formula (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E5Q.LFunction p = (p : ℤ) + 1 -
      Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E5Q v
    (E5_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 5 (by norm_num) (Ne.symm h5)))
  rw [hpv] at h
  exact h

/-- GAP (final W2(b) input, now a pure point count on Mathlib's minimal reductions). -/
theorem E5_count_twist (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ5 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  sorry

/-- E5_ap_twist from the count identity (proved reduction). -/
theorem E5_ap_twist' (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    E5Q.LFunction p = χ5 p * E32Q.LFunction p := by
  rw [E5_ap_formula p hp h2 h5, E32_ap_formula p hp h2]
  exact E5_count_twist p hp h2 h5

/- /solve#2 step 11: THE FROZEN W2(b) CLOSE for E_5, wired to the sorry-free bad primes and the a_p formula.
Its ONLY open input is E5_count_twist (the minimal-model point count = χ₅ twist of 32a's), whose finite-field
core affine_count_twist is CLEAN (t3_r39). -/
theorem E5_coeff_match_v2 (n : ℕ) (hn : n ≠ 0) : E5Q.LFunction n = χ5 n * E32Q.LFunction n :=
  LFunction_twist E5Q E32Q χ5 (fun p => p ≠ 2 ∧ p ≠ 5) (fun p => (p : ℤ))
    (fun p hp hg => χ5_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E5_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E5_ap_twist' p hp hg.1 hg.2)
    (fun p k hp hb => E5_bad_twist_full p k hp hb) n hn
#print axioms E5_coeff_match_v2
section JacPart

/-! /solve#2 step 11: THE AFFINE COUNT TWIST, for every a and every odd prime p.
#{y² = x³ + a x} = p + Σ χ(x³ + a x)  (general Jacobsthal), and with twist_charsum:
#{y² = x³ - n²x} - p = χ(n)·(#{y² = x³ - x} - p). This is the ZMod-p core of E5_count_twist. -/

theorem card_affine_jacobsthal (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 + a * x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 + a * x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

theorem twist_charsum2 {p : ℕ} [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-n ^ 2) * x) =
      quadraticChar (ZMod p) n * ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 + (-1) * t) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ n hn).symm _ _ (fun x => ?_)
  simp only [Equiv.mulLeft₀_symm_apply]
  set t := n⁻¹ * x with ht
  have hx : x = n * t := by rw [ht, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [hx, show (n * t) ^ 3 + (-n ^ 2) * (n * t) = n ^ 3 * (t ^ 3 + (-1) * t) by ring, map_mul]
  have h3 : quadraticChar (ZMod p) (n ^ 3) = quadraticChar (ZMod p) n := by
    rw [map_pow, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, quadraticChar_sq_one hn, one_mul]
  rw [h3]

/-- THE AFFINE COUNT TWIST: #E_n(F_p)_aff - p = χ(n)·(#E_1(F_p)_aff - p), every odd p ∤ n. -/
theorem affine_count_twist (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ZMod p) (hn : n ≠ 0) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-n ^ 2) * xy.1)).card : ℤ) - p =
      quadraticChar (ZMod p) n *
        (((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1)).card : ℤ) - p) := by
  rw [card_affine_jacobsthal p hp2, card_affine_jacobsthal p hp2, twist_charsum2 n hn]
  ring
end JacPart

/- /solve#2 step 12: E5_count_twist COMPOSED. Three inputs: (1) the minimal-model count bridge for E_5
(clone of E32_red_count_odd, OPEN), (2) affine_count_twist (CLEAN, t3_r39), (3) reciprocity (5/p) = (p/5)
(OPEN, Mathlib legendreSym.quadratic_reciprocity_one_mod_four). -/
section E5count
open Finset

/-- GAP 1: Mathlib's minimal-model count for E_5 = ZMod p affine count + 1, p ∤ 10. -/
theorem E5_red_count (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E5Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(5 : ZMod p) ^ 2) * xy.1).card + 1 := by
  sorry

/-- GAP 2: quadratic reciprocity at 5 (5 ≡ 1 mod 4): χ_p(5) = χ₅(p). -/
theorem chi5_reciprocity (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    quadraticChar (ZMod p) (5 : ZMod p) = χ5 p := by
  have h := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  unfold legendreSym at h
  change quadraticChar (ZMod p) (5 : ZMod p) = quadraticChar (ZMod 5) ((p : ℕ) : ZMod 5)
  have e1 : (((5 : ℕ) : ℤ) : ZMod p) = (5 : ZMod p) := by push_cast; rfl
  have e2 : (((p : ℕ) : ℤ) : ZMod 5) = ((p : ℕ) : ZMod 5) := by push_cast; rfl
  rw [e1, e2] at h
  exact h

theorem E5_count_twist_composed (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    (p : ℤ) + 1 - Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ5 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  intro v
  have h5 := E5_red_count p hp2 hp5
  have h1 := E32_red_count_odd p hp2
  simp only at h5 h1
  rw [h5, h1]
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 this)
  have ht := affine_count_twist p hp2 (5 : ZMod p) h5ne
  rw [← chi5_reciprocity p hp2 hp5]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht
end E5count

/- /solve#2 step 13 kbk r1: E5_red_count for every prime p ∉ {2,3,5}, cloned from E32_red_count_odd onto the
general card_point_minimal_reduction (needs v(3) = 1). -/
section E5red
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem E5_red_count_ge7 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E5Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(5 : ZMod p) ^ 2) * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2n := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h5n := hnot 5 (by norm_num) (Ne.symm hp5)
  have hgood := E5_good_at w h2n h5n
  have hD : ((1000000 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem this with h' | h'
    · exact h2n (w.isPrime.mem_of_pow_mem 6 h')
    · exact h5n (w.isPrime.mem_of_pow_mem 6 h')
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-25 : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = E5Q.baseChange K := by
    ext <;> simp only [W', E5Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-25 : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  have hDp : (1000000 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 * 5 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.Prime.dvd_mul hpF.out).1 this with h' | h'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow h'))
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 (hpF.out.dvd_of_dvd_pow h'))
  have hEΔ : E.Δ = 1000000 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit hDp)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact hDp this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E5Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E5Q_Δ, map_ofNat]
    simpa using dvr_val_unit w hD
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E5Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
  constructor <;> intro h <;> linear_combination h
end E5red

/- /solve#2 step 14: the r-valuation lemma for EVERY y² = x³ + a₄x with integral a₄ (E32's a₄ = -1 lifted).
With val_le_one_of_cube_add this opens the minimal-model count bridge at p = 3 for E_5 (a₄ = -25) and every E_n. -/
theorem val_le_one_of_cube_add' {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {a r : K} (ha : v a ≤ 1) (h : v (r ^ 3 + a * r) ≤ 1) : v r ≤ 1 := by
  by_contra hr
  push_neg at hr
  have hlt : v (a * r) < v (r ^ 3) := by
    rw [map_mul, map_pow]
    calc v a * v r ≤ v r := mul_le_of_le_one_left' ha
      _ = v r ^ 1 := (pow_one _).symm
      _ < v r ^ 3 := pow_lt_pow_right₀ hr (by norm_num)
  rw [add_comm, Valuation.map_add_eq_of_lt_right v hlt, map_pow] at h
  have : (1 : Γ₀) < v r ^ 3 := one_lt_pow₀ hr (by norm_num)
  exact absurd h (not_le.mpr this)

namespace WeierstrassCurve
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
local notation "v" => valuation K (maximalIdeal R)

theorem valuation_r_le_one_a4 (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha4 : v W.a₄ ≤ 1) (ha6 : W.a₆ = 0)
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.r ≤ 1 := by
  have ht := valuation_t_le_one_E32 R W C ha1 ha3 hu h2
  have key : C.r ^ 3 + W.a₄ * C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by
    rw [variableChange_a₆, ha1, ha2, ha3, ha6]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    have h6 : ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 6 = 1 := by rw [this, one_pow]
    linear_combination (-(C.r ^ 3 + W.a₄ * C.r - C.t ^ 2)) * h6
  apply val_le_one_of_cube_add' v ha4
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, hu, one_pow, one_mul]
    rw [← integralModel_a₆_eq R (C • W)]; exact valuation_le_one _ _
  · rw [map_pow]; exact pow_le_one₀ zero_le' ht
end WeierstrassCurve

/- /solve#2 step 15: THE GAP (minimal-model count bridge at p = 3 for E_5) - chain cloned for EVERY
y² = x³ + a₄x (a₄ integral automatically from IsIntegral), then E5_red_count at every p ∤ 10. -/
section JoinA4
open IsDiscreteValuationRing IsDedekindDomain WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_integral_variableChange_A4 (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange K)
    [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (ha6 : W.a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  have hu := valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  have ha4 : HeightOneSpectrum.valuation K (maximalIdeal R) W.a₄ ≤ 1 := by
    rw [← integralModel_a₄_eq R W]; exact HeightOneSpectrum.valuation_le_one _ _
  obtain ⟨u', hu'⟩ := exists_unit_lift_of_valuation_eq_one R (C.u : K) hu
  obtain ⟨r', hr'⟩ := exists_lift_of_valuation_le_one R C.r
    (valuation_r_le_one_a4 R W C ha1 ha2 ha3 ha4 ha6 hu h2)
  obtain ⟨s', hs'⟩ := exists_lift_of_valuation_le_one R C.s (valuation_s_le_one R W C hu h2)
  obtain ⟨t', ht'⟩ := exists_lift_of_valuation_le_one R C.t (valuation_t_le_one_E32 R W C ha1 ha3 hu h2)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

theorem card_reduction_minimal_eq_A4 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        ((C • (W'⁄K)).reduction R).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W'.map (IsLocalRing.residue R)).toAffine.Equation xy.1 xy.2} := by
  obtain ⟨C', rfl⟩ := exists_integral_variableChange_A4 R (W'⁄K) C ha1 ha2 ha3 ha6 hW hCW h2
  rw [reduction_variableChange_eq R W' C']
  exact card_solutions_variableChange _ _

theorem card_point_reduction_minimal_eq_A4 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    (C : VariableChange K) [IsIntegral R (C • (W'⁄K))] [IsMinimal R (C • (W'⁄K))]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [((C • (W'⁄K)).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (hCW : HeightOneSpectrum.valuation K (maximalIdeal R) (C • (W'⁄K)).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card ((C • (W'⁄K)).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    WeierstrassCurve.Affine.card_point_eq_card_equation_add_one,
    card_reduction_minimal_eq_A4 R W' C ha1 ha2 ha3 ha6 hW hCW h2]

theorem card_point_minimal_reduction_A4 (W' : WeierstrassCurve R) [IsIntegral R (W'⁄K)]
    [IsIntegral R ((W'⁄K).minimal R)]
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    [(((W'⁄K).minimal R).reduction R).IsElliptic] [(W'.map (IsLocalRing.residue R)).IsElliptic]
    (ha1 : (W'⁄K).a₁ = 0) (ha2 : (W'⁄K).a₂ = 0) (ha3 : (W'⁄K).a₃ = 0) (ha6 : (W'⁄K).a₆ = 0)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) (W'⁄K).Δ = 1)
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) (2 : K) = 1) :
    Nat.card (((W'⁄K).minimal R).reduction R).toAffine.Point =
      Nat.card (W'.map (IsLocalRing.residue R)).toAffine.Point := by
  haveI hI : IsIntegral R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    ‹IsIntegral R ((W'⁄K).minimal R)›
  haveI hM : IsMinimal R ((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)) :=
    (exists_isMinimal R (W'⁄K)).choose_spec
  haveI hE : (((exists_isMinimal R (W'⁄K)).choose • (W'⁄K)).reduction R).IsElliptic :=
    ‹(((W'⁄K).minimal R).reduction R).IsElliptic›
  exact card_point_reduction_minimal_eq_A4 R W' (exists_isMinimal R (W'⁄K)).choose ha1 ha2 ha3 ha6
    hW (valuation_Δ_minimal_eq_one R (W'⁄K) hW) h2
end JoinA4

#print axioms card_point_minimal_reduction_A4

/- /solve#2 step 15: E5_red_count at EVERY prime p ∤ 10 (p = 3 included, via card_point_minimal_reduction_A4). -/
section E5redAll
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem E5_red_count_all (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E5Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(5 : ZMod p) ^ 2) * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2n := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h5n := hnot 5 (by norm_num) (Ne.symm hp5)
  have hgood := E5_good_at w h2n h5n
  have hD : ((1000000 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem this with h' | h'
    · exact h2n (w.isPrime.mem_of_pow_mem 6 h')
    · exact h5n (w.isPrime.mem_of_pow_mem 6 h')
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-25 : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = E5Q.baseChange K := by
    ext <;> simp only [W', E5Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-25 : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  have hDp : (1000000 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 * 5 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.Prime.dvd_mul hpF.out).1 this with h' | h'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow h'))
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 (hpF.out.dvd_of_dvd_pow h'))
  have hEΔ : E.Δ = 1000000 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit hDp)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact hDp this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E5Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E5Q_Δ, map_ofNat]
    simpa using dvr_val_unit w hD
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E5Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
  constructor <;> intro h <;> linear_combination h
end E5redAll

#print axioms E5_red_count_all

/- /solve#2 step 15: W2(b) CLOSE - E_5 = 32a ⊗ χ₅ on every L-coefficient, no sorry in the chain. -/
section W2bFinal
open Finset

theorem E5_count_twist_final (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ5 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  haveI hpF : Fact p.Prime := ⟨hp⟩
  intro v
  have h5 := E5_red_count_all p hp2 hp5
  have h1 := E32_red_count_odd p hp2
  simp only at h5 h1
  rw [h5, h1]
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
  have ht := affine_count_twist p hp2 (5 : ZMod p) h5ne
  rw [← chi5_reciprocity p hp2 hp5]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht

theorem E5_ap_twist_final (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    E5Q.LFunction p = χ5 p * E32Q.LFunction p := by
  rw [E5_ap_formula p hp h2 h5, E32_ap_formula p hp h2]
  exact E5_count_twist_final p hp h2 h5

/-- **W2(b) CLOSED**: every Dirichlet coefficient of L(E₅) is χ₅ times that of L(32a). -/
theorem E5_coeff_match_final (n : ℕ) (hn : n ≠ 0) : E5Q.LFunction n = χ5 n * E32Q.LFunction n :=
  LFunction_twist E5Q E32Q χ5 (fun p => p ≠ 2 ∧ p ≠ 5) (fun p => (p : ℤ))
    (fun p hp hg => χ5_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E5_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E5_ap_twist_final p hp hg.1 hg.2)
    (fun p k hp hb => E5_bad_twist_full p k hp hb) n hn
end W2bFinal

#print axioms E5_coeff_match_final


open ArithmeticFunction

/-- prime-power growth from a Hecke recursion: |b(p^k)| ≤ (2p)^k. -/
theorem hecke_ppow_le (b : ArithmeticFunction ℤ) (p : ℕ) (hp : p.Prime) (e : ℤ) (he0 : 0 ≤ e) (hep : e ≤ p)
    (h1 : b 1 = 1) (hbp : |b p| ≤ p)
    (hrec : ∀ k, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - e * b (p ^ k)) :
    ∀ k, |b (p ^ k)| ≤ (2 * (p : ℤ)) ^ k := by
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [h1]
    | 1 => simp only [pow_one]; nlinarith [abs_nonneg (b p)]
    | k + 2 =>
      rw [hrec k]
      have i1 := ih (k + 1) (by omega)
      have i0 := ih k (by omega)
      have hpos : (0 : ℤ) ≤ (2 * p) ^ k := by positivity
      calc |b p * b (p ^ (k + 1)) - e * b (p ^ k)|
          ≤ |b p| * |b (p ^ (k + 1))| + e * |b (p ^ k)| := by
            refine le_trans (abs_sub _ _) ?_
            rw [abs_mul, abs_mul, abs_of_nonneg he0]
        _ ≤ p * (2 * p) ^ (k + 1) + p * (2 * p) ^ k := by
            gcongr
        _ ≤ (2 * (p : ℤ)) ^ (k + 2) := by
            rw [pow_succ, pow_succ, pow_succ]
            nlinarith [mul_nonneg hpos (by linarith : (0 : ℤ) ≤ p)]

/-- THE COEFFICIENT BOUND the W1 certificate needs, any multiplicative ℤ-sequence with a Hecke recursion at every prime
    (|b p| ≤ p, b(p^{k+2}) = b p · b(p^{k+1}) - e_p · b(p^k), 0 ≤ e_p ≤ p): |b n| ≤ n². Elliptic-curve L-coefficients
    satisfy it (|a_p| ≤ p from 1 ≤ #E(F_p) ≤ 2p+1; e_p = p good, 0 bad). -/
theorem hecke_abs_le_sq (b : ArithmeticFunction ℤ) (hb : b.IsMultiplicative)
    (e : ℕ → ℤ) (he0 : ∀ p, 0 ≤ e p) (hep : ∀ p, e p ≤ p)
    (hbp : ∀ p, p.Prime → |b p| ≤ p)
    (hrec : ∀ p, p.Prime → ∀ k, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - e p * b (p ^ k))
    (n : ℕ) : |b n| ≤ (n : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpp : ∀ p k, p.Prime → |b (p ^ k)| ≤ ((p ^ k : ℕ) : ℤ) ^ 2 := by
    intro p k hp
    have h := hecke_ppow_le b p hp (e p) (he0 p) (hep p) hb.map_one (hbp p hp) (hrec p hp) k
    refine le_trans h ?_
    push_cast
    rw [← pow_mul, mul_comm k 2, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  rw [hb.multiplicative_factorization b hn.ne']
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  rw [Nat.cast_finsuppProd, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  refine le_trans (Finset.abs_prod _ _).le ?_
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => ?_)
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  simpa using hpp p (n.factorization p) hpr


section E32Bound
open ArithmeticFunction

/-- any equation y² = g(x) over ZMod p has at most 2p affine solutions. -/
theorem card_sq_eq_le (p : ℕ) [Fact p.Prime] (g : ZMod p → ZMod p) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = g xy.1).card ≤ 2 * p := by
  classical
  set S := Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = g xy.1
  have hfib : ∀ x ∈ S.image Prod.fst, (S.filter fun xy => xy.1 = x).card ≤ 2 := by
    intro x _
    by_cases hne : (S.filter fun xy => xy.1 = x).Nonempty
    · obtain ⟨⟨x0, y0⟩, hm⟩ := hne
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hm
      obtain ⟨hy0, rfl⟩ := hm
      refine le_trans (Finset.card_le_card (t := {(x0, y0), (x0, -y0)}) ?_) (Finset.card_le_two)
      intro ⟨x1, y1⟩ h1
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at h1
      obtain ⟨hy1, rfl⟩ := h1
      have : y1 ^ 2 = y0 ^ 2 := by rw [hy1, hy0]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h <;> simp [h]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have := Finset.card_le_mul_card_image (f := Prod.fst) (s := S) 2 hfib
  calc S.card ≤ 2 * (S.image Prod.fst).card := by linarith
    _ ≤ 2 * p := by
      have := Finset.card_le_univ (S.image Prod.fst)
      rw [ZMod.card] at this; omega

/-- |a_p(32a)| ≤ p at every prime. -/
theorem E32_ap_abs_le (p : ℕ) (hp : p.Prime) : |E32Q.LFunction p| ≤ p := by
  by_cases h2 : p = 2
  · subst h2
    have := E32_LFunction_ppow_zero 1 le_rfl
    rw [pow_one] at this; rw [this]; simp
  haveI : Fact p.Prime := ⟨hp⟩
  have hf := E32_ap_formula p hp h2
  have hc := E32_red_count_odd p h2
  simp only at hf hc
  rw [hf, hc]
  have hle := card_sq_eq_le p (fun x => x ^ 3 - x)
  push_cast
  rw [abs_le]
  constructor <;> omega

/-- THE COEFFICIENT BOUND for 32a: |a_n| ≤ n² for every n (no Hasse needed). -/
theorem E32_abs_le_sq (n : ℕ) : |E32Q.LFunction n| ≤ (n : ℤ) ^ 2 :=
  hecke_abs_le_sq E32Q.LFunction (WeierstrassCurve.LFunction_isMultiplicative E32Q)
    (fun p => if p = 2 then 0 else (p : ℤ))
    (fun p => by split_ifs <;> positivity) (fun p => by split_ifs <;> simp)
    (fun p hp => E32_ap_abs_le p hp) (fun p hp k => E32_LFunction_rec p hp k) n

end E32Bound


theorem cnt32g_3 : (Finset.univ.filter fun xy : ZMod 3 × ZMod 3 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 3 := by decide
theorem cnt32g_5 : (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 7 := by decide
theorem cnt32g_7 : (Finset.univ.filter fun xy : ZMod 7 × ZMod 7 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 7 := by decide
theorem cnt32g_11 : (Finset.univ.filter fun xy : ZMod 11 × ZMod 11 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 11 := by
  decide
theorem cnt32g_13 : (Finset.univ.filter fun xy : ZMod 13 × ZMod 13 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 7 := by
  decide
theorem cnt32g_17 : (Finset.univ.filter fun xy : ZMod 17 × ZMod 17 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 15 := by
  decide +kernel
theorem cnt32g_19 : (Finset.univ.filter fun xy : ZMod 19 × ZMod 19 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 19 := by
  decide +kernel
theorem cnt32g_23 : (Finset.univ.filter fun xy : ZMod 23 × ZMod 23 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 23 := by
  decide +kernel
theorem cnt32g_29 : (Finset.univ.filter fun xy : ZMod 29 × ZMod 29 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 39 := by
  decide +kernel



section E5Facts
open ArithmeticFunction

theorem E32_ap_of_count (p : ℕ) [hpF : Fact p.Prime] (h2 : p ≠ 2) (c : ℕ)
    (hc : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = c) :
    E32Q.LFunction p = (p : ℤ) - c := by
  have hf := E32_ap_formula p hpF.out h2
  have hcnt := E32_red_count_odd p h2
  simp only at hf hcnt
  rw [hf, hcnt]; push_cast; rw [hc]; ring

theorem E32_3 : E32Q.LFunction 3 = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [E32_ap_of_count 3 (by norm_num) 3 (by convert cnt32g_3 using 3)]; norm_num
theorem E32_5 : E32Q.LFunction 5 = -2 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [E32_ap_of_count 5 (by norm_num) 7 (by convert cnt32g_5 using 3)]; norm_num
theorem E32_7 : E32Q.LFunction 7 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [E32_ap_of_count 7 (by norm_num) 7 (by convert cnt32g_7 using 3)]; norm_num
theorem E32_11 : E32Q.LFunction 11 = 0 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [E32_ap_of_count 11 (by norm_num) 11 (by convert cnt32g_11 using 3)]; norm_num
theorem E32_13 : E32Q.LFunction 13 = 6 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [E32_ap_of_count 13 (by norm_num) 7 (by convert cnt32g_13 using 3)]; norm_num
theorem E32_17 : E32Q.LFunction 17 = 2 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [E32_ap_of_count 17 (by norm_num) 15 (by convert cnt32g_17 using 3)]; norm_num
theorem E32_19 : E32Q.LFunction 19 = 0 := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [E32_ap_of_count 19 (by norm_num) 19 (by convert cnt32g_19 using 3)]; norm_num
theorem E32_23 : E32Q.LFunction 23 = 0 := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  rw [E32_ap_of_count 23 (by norm_num) 23 (by convert cnt32g_23 using 3)]; norm_num
theorem E32_29 : E32Q.LFunction 29 = -10 := by
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  rw [E32_ap_of_count 29 (by norm_num) 39 (by convert cnt32g_29 using 3)]; norm_num

theorem E32_1 : E32Q.LFunction 1 = 1 := (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one

theorem E32_9 : E32Q.LFunction 9 = -3 := by
  have h := E32_LFunction_rec 3 (by norm_num) 0
  simp only [zero_add, pow_one, pow_zero, show (3 : ℕ) ^ 2 = 9 by norm_num] at h
  rw [h, E32_3, E32_1]; norm_num

theorem E32_25 : E32Q.LFunction 25 = -1 := by
  have h := E32_LFunction_rec 5 (by norm_num) 0
  simp only [zero_add, pow_one, pow_zero, show (5 : ℕ) ^ 2 = 25 by norm_num] at h
  rw [h, E32_5, E32_1]; norm_num

theorem E32_27 : E32Q.LFunction 27 = 0 := by
  have h := E32_LFunction_rec 3 (by norm_num) 1
  simp only [show (3 : ℕ) ^ (1 + 2) = 27 by norm_num, show (3 : ℕ) ^ (1 + 1) = 9 by norm_num, pow_one] at h
  rw [h, E32_3]; norm_num

theorem E32_2pow (k : ℕ) (hk : 1 ≤ k) : E32Q.LFunction (2 ^ k) = 0 := E32_LFunction_ppow_zero k hk

/-- coprime split. -/
theorem E32_mul (m n : ℕ) (h : Nat.Coprime m n) : E32Q.LFunction (m * n) = E32Q.LFunction m * E32Q.LFunction n :=
  (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_mul_of_coprime h

/-- the 32a coefficient table, n ≤ 30. -/
theorem E32_table (n : ℕ) (h1 : 1 ≤ n) (h30 : n ≤ 30) :
    E32Q.LFunction n = if n = 1 then 1 else if n = 5 then -2 else if n = 9 then -3 else if n = 13 then 6
      else if n = 17 then 2 else if n = 25 then -1 else if n = 29 then -10 else 0 := by
  have e2 : E32Q.LFunction 2 = 0 := by simpa using E32_2pow 1 le_rfl
  have e4 : E32Q.LFunction 4 = 0 := by simpa using E32_2pow 2 (by norm_num)
  have e8 : E32Q.LFunction 8 = 0 := by simpa using E32_2pow 3 (by norm_num)
  have e16 : E32Q.LFunction 16 = 0 := by simpa using E32_2pow 4 (by norm_num)
  interval_cases n <;> norm_num
  all_goals first
    | assumption
    | exact E32_1 | exact E32_3 | exact E32_5 | exact E32_7 | exact E32_9 | exact E32_11 | exact E32_13
    | exact E32_17 | exact E32_19 | exact E32_23 | exact E32_25 | exact E32_27 | exact E32_29
    | (rw [show (6 : ℕ) = 2 * 3 by norm_num, E32_mul 2 3 (by norm_num), e2]; ring)
    | (rw [show (10 : ℕ) = 2 * 5 by norm_num, E32_mul 2 5 (by norm_num), e2]; ring)
    | (rw [show (12 : ℕ) = 4 * 3 by norm_num, E32_mul 4 3 (by norm_num), e4]; ring)
    | (rw [show (14 : ℕ) = 2 * 7 by norm_num, E32_mul 2 7 (by norm_num), e2]; ring)
    | (rw [show (15 : ℕ) = 3 * 5 by norm_num, E32_mul 3 5 (by norm_num), E32_3]; ring)
    | (rw [show (18 : ℕ) = 2 * 9 by norm_num, E32_mul 2 9 (by norm_num), e2]; ring)
    | (rw [show (20 : ℕ) = 4 * 5 by norm_num, E32_mul 4 5 (by norm_num), e4]; ring)
    | (rw [show (21 : ℕ) = 3 * 7 by norm_num, E32_mul 3 7 (by norm_num), E32_3]; ring)
    | (rw [show (22 : ℕ) = 2 * 11 by norm_num, E32_mul 2 11 (by norm_num), e2]; ring)
    | (rw [show (24 : ℕ) = 8 * 3 by norm_num, E32_mul 8 3 (by norm_num), e8]; ring)
    | (rw [show (26 : ℕ) = 2 * 13 by norm_num, E32_mul 2 13 (by norm_num), e2]; ring)
    | (rw [show (28 : ℕ) = 4 * 7 by norm_num, E32_mul 4 7 (by norm_num), e4]; ring)
    | (rw [show (30 : ℕ) = 2 * 15 by norm_num, E32_mul 2 15 (by norm_num), e2]; ring)

theorem χ5_val (n : ℕ) : χ5 n = quadraticChar (ZMod 5) (n : ZMod 5) := rfl

theorem quadChar5_tri (a : ZMod 5) :
    quadraticChar (ZMod 5) a = 0 ∨ quadraticChar (ZMod 5) a = 1 ∨ quadraticChar (ZMod 5) a = -1 := by
  by_cases h : a = 0
  · left; rw [h, quadraticChar_zero]
  · right; exact quadraticChar_dichotomy h

/-- E_5 COEFFICIENT FACTS for the W1 certificate (a k = E_5 coefficient of n = k+1). -/
theorem E5_pattern_facts :
    E5Q.LFunction 1 = 1 ∧ -3 ≤ E5Q.LFunction 9 ∧ -6 ≤ E5Q.LFunction 13 ∧ -2 ≤ E5Q.LFunction 17 ∧
      -10 ≤ E5Q.LFunction 29 ∧
      ∀ n, 1 ≤ n → n ≤ 30 → n ≠ 1 → n ≠ 9 → n ≠ 13 → n ≠ 17 → n ≠ 29 → 0 ≤ E5Q.LFunction n := by
  have key : ∀ n, 1 ≤ n → n ≤ 30 → E5Q.LFunction n = χ5 n * E32Q.LFunction n := fun n h1 _ =>
    E5_coeff_match_final n (by omega)
  have hχ : ∀ n : ℕ, χ5 n = -1 ∨ χ5 n = 0 ∨ χ5 n = 1 := by
    intro n
    rw [χ5_val]
    rcases quadChar5_tri (n : ZMod 5) with h | h | h <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key 1 le_rfl (by norm_num), E32_table 1 le_rfl (by norm_num)]; simp [χ5_val]
  · rw [key 9 (by norm_num) (by norm_num), E32_table 9 (by norm_num) (by norm_num)]
    rcases hχ 9 with h | h | h <;> rw [h] <;> norm_num
  · rw [key 13 (by norm_num) (by norm_num), E32_table 13 (by norm_num) (by norm_num)]
    rcases hχ 13 with h | h | h <;> rw [h] <;> norm_num
  · rw [key 17 (by norm_num) (by norm_num), E32_table 17 (by norm_num) (by norm_num)]
    rcases hχ 17 with h | h | h <;> rw [h] <;> norm_num
  · rw [key 29 (by norm_num) (by norm_num), E32_table 29 (by norm_num) (by norm_num)]
    rcases hχ 29 with h | h | h <;> rw [h] <;> norm_num
  · intro n h1 h30 n1 n9 n13 n17 n29
    rw [key n h1 h30, E32_table n h1 h30]
    by_cases h5 : n = 5
    · subst h5
      have : χ5 5 = 0 := by
        rw [χ5_val]; have : ((5 : ℕ) : ZMod 5) = 0 := by decide
        rw [this]; exact quadraticChar_zero
      rw [this]; simp
    by_cases h25 : n = 25
    · subst h25
      have : χ5 25 = 0 := by
        rw [χ5_val]; have : ((25 : ℕ) : ZMod 5) = 0 := by decide
        rw [this]; exact quadraticChar_zero
      rw [this]; simp
    simp [n1, n9, n13, n17, n29, h5, h25]

/-- E_5 COEFFICIENT BOUND: |a_n(E_5)| ≤ n². -/
theorem E5_abs_le_sq (n : ℕ) : |E5Q.LFunction n| ≤ (n : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [E5_coeff_match_final n hn.ne', abs_mul]
  have hχ : |χ5 n| ≤ 1 := by
    rw [χ5_val]
    rcases quadChar5_tri (n : ZMod 5) with h | h | h <;> simp [h]
  have := E32_abs_le_sq n
  calc |χ5 n| * |E32Q.LFunction n| ≤ 1 * |E32Q.LFunction n| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (n : ℤ) ^ 2 := by linarith

end E5Facts

#print axioms E5_pattern_facts
#print axioms E5_abs_le_sq

section T5Cert
open Complex MeasureTheory Set
/-! /solve (third BSD session) step 1: the FREE half of a rank-one close. For a self-dual weight-2 pair
(g = f, f₀ = g₀ = 0) with root number ε = -1, Λ(1) = 0 from the functional equation alone; the analytic
order at s = 1 is then exactly 1 as soon as Λ'(1) ≠ 0 (THE GAP of a rank-one weak BSD close). -/

theorem WeakFEPair.Λ_eq_mellin_of_zero' (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.Λ s = mellin P.f s := by
  have hΛ : P.Λ s = P.Λ₀ s := by simp [WeakFEPair.Λ, h0, hg]
  rw [hΛ]
  unfold WeakFEPair.Λ₀ mellin
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [hnull] with x hx1 hx0
  congr 1
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

theorem selfdual_symm_Λ (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.symm.Λ s = P.Λ s := by
  rw [WeakFEPair.Λ_eq_mellin_of_zero' P.symm (by simp [hg]) (by simp [h0]),
    WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg]
  show mellin P.g s = mellin P.f s
  rw [hfg]

/-- ROOT NUMBER -1 FORCES A ZERO: Λ(1) = 0 for every self-dual weight-2 pair with ε = -1. -/
theorem selfdual_Λ_one_eq_zero (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) : P.Λ 1 = 0 := by
  have hfe := P.functional_equation 1
  have hk' : ((P.k : ℝ) : ℂ) - 1 = 1 := by rw [hk]; norm_num
  rw [hk', selfdual_symm_Λ P hfg h0 hg, he] at hfe
  have h2 : (2 : ℂ) * P.Λ 1 = 0 := by
    have : P.Λ 1 = -P.Λ 1 := by simpa using hfe
    linear_combination this
  simpa using h2

/-- ORDER EXACTLY ONE once Λ'(1) ≠ 0. -/
theorem order_one_of_deriv {L : ℂ → ℂ} (hL : Differentiable ℂ L) (h0 : L 1 = 0) (h1 : deriv L 1 ≠ 0) :
    meromorphicOrderAt L 1 = 1 := by
  have ha : AnalyticAt ℂ L 1 := hL.analyticAt 1
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 h1]
  rfl

/-- THE RANK-ONE ANALYTIC CLOSE for any self-dual ε = -1 weight-2 pair: order 1 given Λ'(1) ≠ 0. -/
theorem selfdual_order_one (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (hd : deriv P.Λ 1 ≠ 0) : meromorphicOrderAt P.Λ 1 = 1 := by
  have hdiff : Differentiable ℂ P.Λ := fun s =>
    P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact order_one_of_deriv hdiff (selfdual_Λ_one_eq_zero P hfg h0 hg hk he) hd
/-- the kernel is negative on (0,1): f(x) = -(1/x)²·f(1/x). -/
theorem selfdual_kernel_neg (P : WeakFEPair ℂ) (hfg : P.g = P.f) (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : F x < 0 := by
  have hy : 1 < 1 / x := by rw [lt_div_iff₀ hx0]; linarith
  have h := P.h_feq (1 / x) (by simp [hx0])
  rw [one_div_one_div, hfg, he, hk, hF, hF, smul_eq_mul] at h
  have hr : F x = -((1 / x) ^ (2 : ℝ)) * F (1 / x) := by
    have h' : ((F x : ℝ) : ℂ) = ((-((1 / x) ^ (2 : ℝ)) * F (1 / x) : ℝ) : ℂ) := by
      rw [h]; push_cast; ring
    exact_mod_cast h'
  have hp : 0 < (1 / x) ^ (2 : ℝ) := by positivity
  rw [hr]
  nlinarith [hpos _ hy, mul_pos hp (hpos _ hy)]

theorem selfdual_log_mul_pos (P : WeakFEPair ℂ) (hfg : P.g = P.f) (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x)
    {x : ℝ} (hx0 : 0 < x) : 0 ≤ Real.log x * F x := by
  rcases lt_trichotomy x 1 with h | h | h
  · have := selfdual_kernel_neg P hfg hk he F hF hpos hx0 h
    exact (mul_pos_of_neg_of_neg (Real.log_neg hx0 h) this).le
  · simp [h]
  · exact (mul_pos (Real.log_pos h) (hpos x h)).le

/-- THE GAP, CLOSED IN GENERAL: Λ'(1) ≠ 0 for every self-dual ε = -1 weight-2 pair whose real kernel is
positive on (1,∞). -/
theorem selfdual_deriv_ne_zero (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x) :
    deriv P.Λ 1 ≠ 0 := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  have hΛ : P.Λ = mellin P.f := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int (hP.hf_top (-2))
    (by norm_num) (by simpa using hP.hf_zero 0) (by norm_num)
  rw [hΛ, hd.2.deriv]
  have hconv := hd.1
  unfold MellinConvergent at hconv
  have hfun : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.log t • P.f t)) =
      ((Real.log t * F t : ℝ) : ℂ) := by
    intro t _; rw [hF]; simp [Complex.real_smul]
  have hm : mellin (fun t => Real.log t • P.f t) 1 = ∫ t in Ioi (0 : ℝ), ((Real.log t * F t : ℝ) : ℂ) := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hfun
  have hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0) := by
    have : IntegrableOn (fun t => ((Real.log t * F t : ℝ) : ℂ)) (Ioi 0) :=
      hconv.congr_fun hfun measurableSet_Ioi
    exact this.re
  have hpos' : 0 < ∫ t in Ioi (0 : ℝ), Real.log t * F t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun x hx => selfdual_log_mul_pos P hfg hk he F hF hpos hx)) hint).mpr ?_
    have hsub : Ioi (1 : ℝ) ⊆ Function.support (fun t => Real.log t * F t) ∩ Ioi 0 := by
      intro x hx
      exact ⟨(mul_pos (Real.log_pos hx) (hpos x hx)).ne', mem_Ioi.mpr (lt_trans one_pos hx)⟩
    have := measure_mono (μ := volume) hsub
    rw [Real.volume_Ioi] at this
    exact lt_of_lt_of_le ENNReal.zero_lt_top this
  rw [hm, integral_complex_ofReal]
  exact_mod_cast hpos'.ne'

/-- THE RANK-ONE ANALYTIC CLOSE, FAMILY-WIDE: every self-dual weight-2 pair with root number -1 whose real
    kernel is positive on (1,∞) has analytic order exactly 1 at s = 1. -/
theorem selfdual_rank_one_analytic_close (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x) :
    meromorphicOrderAt P.Λ 1 = 1 :=
  selfdual_order_one P hfg h0 hg hk he (selfdual_deriv_ne_zero P hfg h0 hg hk he F hF hpos)


/-- W1 WITHOUT POSITIVITY, any self-dual weight-2 pair: Λ'(1) ≠ 0 as soon as the real log-moment
    ∫_{(0,∞)} log t · F t is nonzero - so a certified T_n ≠ 0 (not kernel positivity) closes rank one analytically. -/
theorem selfdual_deriv_ne_zero_of_logint (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hT : ∫ t in Ioi (0 : ℝ), Real.log t * F t ≠ 0) :
    deriv P.Λ 1 ≠ 0 := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  have hΛ : P.Λ = mellin P.f := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int (hP.hf_top (-2))
    (by norm_num) (by simpa using hP.hf_zero 0) (by norm_num)
  rw [hΛ, hd.2.deriv]
  have hfun : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.log t • P.f t)) =
      ((Real.log t * F t : ℝ) : ℂ) := by
    intro t _; rw [hF]; simp [Complex.real_smul]
  have hm : mellin (fun t => Real.log t • P.f t) 1 = ∫ t in Ioi (0 : ℝ), ((Real.log t * F t : ℝ) : ℂ) := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hfun
  rw [hm, integral_complex_ofReal]
  exact_mod_cast hT

/-- RANK-ONE ANALYTIC CLOSE FROM A CERTIFIED LOG-MOMENT: ε = -1 self-dual pair, ∫ log t · F t ≠ 0 ⇒ order exactly 1. -/
theorem selfdual_order_one_of_logint (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hT : ∫ t in Ioi (0 : ℝ), Real.log t * F t ≠ 0) :
    meromorphicOrderAt P.Λ 1 = 1 :=
  selfdual_order_one P hfg h0 hg hk he (selfdual_deriv_ne_zero_of_logint P h0 hg F hF hT)




/-- W1 HALVING, any ε = -1 weight-2 kernel F (F(1/x) = -x² F(x)): the full log-moment is twice the moment over
    (1,∞): ∫_{(0,∞)} log t F t = 2 ∫_{(1,∞)} log t F t. Turns T_n (an integral over (1,∞)) into the hT of
    selfdual_order_one_of_logint. -/
theorem logmoment_half (F : ℝ → ℝ) (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.log t * F t = 2 * ∫ t in Ioi (1 : ℝ), Real.log t * F t := by
  set h : ℝ → ℝ := fun t => Real.log t * F t with hh
  have key : ∀ x ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Set.Ioc (0 : ℝ) 1).indicator h (x ^ (-1 : ℝ))
      = (Set.Ici (1 : ℝ)).indicator h x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hinv : x ^ (-1 : ℝ) = x⁻¹ := Real.rpow_neg_one x
    have hm2 : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show ((-1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    rw [hinv, hm2, smul_eq_mul]
    by_cases h1 : 1 ≤ x
    · have hmem : x⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ h1⟩
      rw [indicator_of_mem hmem, indicator_of_mem (show x ∈ Set.Ici (1 : ℝ) from h1)]
      simp only [hh]
      have hF := hFE x hx0
      rw [one_div] at hF
      rw [hF, Real.log_inv]
      field_simp
      ring
    · have hnot : x⁻¹ ∉ Set.Ioc (0 : ℝ) 1 := by
        intro hm
        have := hm.2
        rw [inv_le_one₀ hx0] at this
        exact h1 this
      rw [indicator_of_notMem hnot, indicator_of_notMem (show x ∉ Set.Ici (1 : ℝ) from h1)]
      simp
  have hcv := integral_comp_rpow_Ioi ((Set.Ioc (0 : ℝ) 1).indicator h) (p := -1) (by norm_num)
  rw [setIntegral_congr_fun measurableSet_Ioi key] at hcv
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_indicator measurableSet_Ioc] at hcv
  have e1 : Ioi (0 : ℝ) ∩ Set.Ici 1 = Set.Ici 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le one_pos h, h⟩
  have e2 : Ioi (0 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1, h⟩
  rw [e1, e2, integral_Ici_eq_integral_Ioi] at hcv
  have hsplit : ∫ t in Ioi (0 : ℝ), h t = (∫ t in Set.Ioc (0 : ℝ) 1, h t) + ∫ t in Ioi (1 : ℝ), h t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
  show ∫ t in Ioi (0 : ℝ), h t = 2 * ∫ t in Ioi (1 : ℝ), h t
  rw [hsplit, ← hcv]
  ring



/-- The one-term weight is integrable and small, any rate b > 0: t ↦ log t · e^{-b t} is integrable on (1,∞) and its
    absolute integral is at most 1/b² (log t ≤ t and ∫_0^∞ t e^{-bt} = 1/b²). -/
theorem logexp_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num) (by norm_num) hb
    simpa using this
  have hg1 : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 1) :=
    hg.mono_set (Ioi_subset_Ioi zero_le_one)
  refine hg1.mono' ?_ ?_
  · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 < t := ht
    have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl0, abs_of_pos (Real.exp_pos _), Real.rpow_one,
      show -(b * t) = -b * t by ring]
    exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le

/-- SWAP for the W1 log-moment, any coefficients and any per-term functions: if each term is integrable on (1,∞)
    and the absolute integrals are summable, ∫_(1,∞) Σ' f_k = Σ' ∫_(1,∞) f_k. -/
theorem logmoment_swap (f : ℕ → ℝ → ℝ) (hi : ∀ k, IntegrableOn (f k) (Ioi 1))
    (hs : Summable fun k => ∫ t in Ioi (1 : ℝ), ‖f k t‖) :
    ∫ t in Ioi (1 : ℝ), ∑' k, f k t = ∑' k, ∫ t in Ioi (1 : ℝ), f k t :=
  (integral_tsum_of_summable_integral_norm hi hs).symm



/-- W1 WEIGHT ENVELOPE, any rate b > 0: ∫_(1,∞) log t · e^{-bt} ≤ 4 e^{-b} / b². (log t ≤ t - 1 ≤ (2/b) e^{(b/2)(t-1)},
    then one exponential integral.) With b = c(k+1) and |a_k| ≤ k+1 the W1 tail is geometric. -/
theorem logexp_weight_le (b : ℝ) (hb : 0 < b) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ 4 * Real.exp (-b) / b ^ 2 := by
  set g : ℝ → ℝ := fun t => (2 / b) * Real.exp (-(b / 2)) * Real.exp ((-(b / 2)) * t) with hg
  have hdom : ∀ t ∈ Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ g t := by
    intro t ht
    have ht1 : 1 < t := ht
    have hl : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hy : (b / 2) * (t - 1) ≤ Real.exp ((b / 2) * (t - 1)) := by
      have := Real.add_one_le_exp ((b / 2) * (t - 1)); linarith
    have hl2 : Real.log t ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) := by
      have h2b : 0 < 2 / b := by positivity
      calc Real.log t ≤ t - 1 := hl
        _ = (2 / b) * ((b / 2) * (t - 1)) := by field_simp
        _ ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) := mul_le_mul_of_nonneg_left hy h2b.le
    calc Real.log t * Real.exp (-(b * t))
        ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) * Real.exp (-(b * t)) :=
          mul_le_mul_of_nonneg_right hl2 (Real.exp_pos _).le
      _ = g t := by
          simp only [hg]
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hgI : IntegrableOn g (Ioi 1) := by
    have h := integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 1
    exact h.const_mul _
  have hfI : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
    refine hgI.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _)]
      exact hdom t ht
  refine le_trans (setIntegral_mono_on hfI hgI measurableSet_Ioi hdom) (le_of_eq ?_)
  simp only [hg]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(b / 2) < 0) 1]
  have : Real.exp (-(b / 2)) * Real.exp (-(b / 2) * 1) = Real.exp (-b) := by
    rw [← Real.exp_add]; ring_nf
  field_simp
  have e2 : Real.exp (-(b / 2)) ^ 2 = Real.exp (-b) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [e2]; norm_num


/-- W1 CERTIFICATE SHAPE (rank-1 L'(1) ≠ 0), any coefficients a and any nonnegative weights w: if the weighted head
    Σ_{n<K} a n · w n is at least lo, and the weighted tail beyond K is bounded by |a n| ≤ n+1 against a geometric
    envelope w n ≤ C r^(n+1) with closed form C (r^(K+1)(K+1)/(1-r) + r^(K+2)/(1-r)^2) < lo, then Σ' a n · w n > 0.
    This is exactly certify_T.py's shape: head computed, tail <= e^{-c(K+1)}/(c^2 (K+1)(1-e^{-c})). -/
theorem tsum_pos_of_head_and_tail (a w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => a n * w n)) (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ n ∈ Finset.range K, a n * w n)
    (htail : ∀ M, ∑ n ∈ Finset.range M, |a (n + K)| * w (n + K) ≤ T)
    (hlt : T < lo) :
    0 < ∑' n, a n * w n := by
  rw [← hs.sum_add_tsum_nat_add K]
  have hs' : Summable (fun n => a (n + K) * w (n + K)) := (summable_nat_add_iff K).2 hs
  have habs : Summable (fun n => |a (n + K)| * w (n + K)) := by
    refine Summable.of_norm ?_
    have : (fun n => ‖|a (n + K)| * w (n + K)‖) = fun n => ‖a (n + K) * w (n + K)‖ := by
      funext n; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
    rw [this]
    -- summability of the absolute tail follows from the partial-sum bound
    refine summable_of_sum_range_le (fun n => norm_nonneg _) (c := T) (fun M => ?_)
    refine le_trans (le_of_eq ?_) (htail M)
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _)]
  have hle : ∑' n, -(a (n + K) * w (n + K)) ≤ ∑' n, |a (n + K)| * w (n + K) := by
    refine hs'.neg.tsum_le_tsum (fun n => ?_) habs
    have := neg_abs_le (a (n + K))
    have h := mul_le_mul_of_nonneg_right (neg_le.mp (le_trans (neg_le_abs (a (n + K))) le_rfl)) (hw (n + K))
    nlinarith [abs_nonneg (a (n + K)), hw (n + K), neg_abs_le (a (n + K)), le_abs_self (a (n + K)),
      neg_le_abs (a (n + K))]
  have hT : ∑' n, |a (n + K)| * w (n + K) ≤ T := habs.tsum_le_of_sum_range_le htail
  rw [tsum_neg] at hle
  linarith



/-- envelope: |a k| w_k ≤ (4/c²) e^{-c}^(k+1) when |a k| ≤ (k+1)^2, w_k = ∫_(1,∞) log t e^{-c(k+1)t}. -/
theorem w1_env (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2) (k : ℕ) :
    |a k| * (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
      ≤ (4 / c ^ 2) * Real.exp (-c) ^ (k + 1) := by
  have hb : 0 < c * ((k : ℝ) + 1) := by positivity
  have hw := logexp_weight_le (c * (k + 1)) hb
  have hw0 : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hpow : Real.exp (-c) ^ (k + 1) = Real.exp (-(c * (k + 1))) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hpow]
  have hk1 : (1 : ℝ) ≤ k + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  calc |a k| * (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
      ≤ ((k : ℝ) + 1) ^ 2 * (4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 2) :=
        mul_le_mul (ha k) hw hw0 (by positivity)
    _ = (4 / c ^ 2) * Real.exp (-(c * (k + 1))) := by field_simp

/-- THE RANK-ONE ANALYTIC CLOSE FROM THE T_n CERTIFICATE, any self-dual ε = -1 weight-2 pair whose real kernel is a
    q-series Σ a_k e^{-c(k+1)t} on (1,∞) with |a_k| ≤ k+1: a head lower bound lo on Σ_{k<K} a_k w_k and a tail bound
    T < lo (w_k = ∫_(1,∞) log t e^{-c(k+1)t}) give analytic order EXACTLY 1 at s = 1. This is certify_T.py, in the kernel. -/
theorem rank_one_of_T_cert (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0))
    (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)))
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K,
      a k * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ M, ∑ n ∈ Finset.range M,
      |a (n + K)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hgeo : Summable (fun k : ℕ => (4 / c ^ 2) * Real.exp (-c) ^ (k + 1)) := by
    have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have := (summable_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left (4 / c ^ 2 * Real.exp (-c))
    refine this.congr fun k => ?_
    ring
  have habs : Summable (fun k => |a k| * w k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (hw0 k)) (fun k => w1_env a c hc ha k) hgeo
  have hs : Summable (fun k => a k * w k) := by
    refine Summable.of_norm ?_
    refine habs.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 k)]
  -- the per-term functions and the swap
  set f : ℕ → ℝ → ℝ := fun k t => a k * (Real.log t * Real.exp (-(c * (k + 1) * t))) with hfdef
  have hi : ∀ k, IntegrableOn (f k) (Ioi 1) := fun k =>
    (logexp_integrable (c * (k + 1)) (by positivity)).const_mul (a k)
  have hnorm : ∀ k, ∫ t in Ioi (1 : ℝ), ‖f k t‖ = |a k| * w k := by
    intro k
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hfdef, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (Real.log_nonneg (le_of_lt ht)), abs_of_pos (Real.exp_pos _)]
  have hsn : Summable fun k => ∫ t in Ioi (1 : ℝ), ‖f k t‖ := by
    simp_rw [hnorm]; exact habs
  have hswap := logmoment_swap f hi hsn
  have hint1 : ∫ t in Ioi (1 : ℝ), Real.log t * F t = ∑' k, a k * w k := by
    have e1 : ∫ t in Ioi (1 : ℝ), Real.log t * F t = ∫ t in Ioi (1 : ℝ), ∑' k, f k t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [hfdef]
      rw [hser t ht, ← tsum_mul_left]
      congr 1; funext k; ring
    rw [e1, hswap]
    congr 1; funext k
    simp only [hfdef]
    rw [integral_const_mul]
  have hpos : 0 < ∫ t in Ioi (1 : ℝ), Real.log t * F t := by
    rw [hint1]
    exact tsum_pos_of_head_and_tail a w hw0 hs K lo T hhead (fun M => by
      refine le_trans (le_of_eq ?_) (htail M)
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hwdef]) hlt
  refine selfdual_order_one_of_logint P hfg h0 hg hk he F hF ?_
  rw [logmoment_half F hFE hint]
  positivity



/-- W1 HEAD LOWER BOUND, any rate b > 0 and any cut X ≥ 1: ∫_(1,∞) log t e^{-bt} ≥ log X · e^{-bX} / b
    (drop (1,X], use log t ≥ log X beyond X). For E_5 (b = c = 2π/√800, X = 4) this gives w_0 ≥ 2.566. -/
theorem logexp_weight_ge (b X : ℝ) (hb : 0 < b) (hX : 1 ≤ X) :
    Real.log X * Real.exp (-(b * X)) / b ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) := by
  have hdomI : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 1) := by
    have := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num) (by norm_num)
      hb).mono_set (Ioi_subset_Ioi zero_le_one)
    simpa [Real.rpow_one] using this
  have hfI : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
    refine hdomI.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 < t := ht
      have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _),
        Real.rpow_one, show -(b * t) = -b * t by ring]
      exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le
  -- ∫_(1,∞) ≥ ∫_(X,∞) ≥ ∫_(X,∞) log X e^{-bt} = log X e^{-bX}/b
  have hnn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ Real.log t * Real.exp (-(b * t)) := fun t ht =>
    mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hsub : ∫ t in Ioi X, Real.log t * Real.exp (-(b * t)) ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) :=
    setIntegral_mono_set hfI (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Filter.Eventually.of_forall (Ioi_subset_Ioi hX))
  refine le_trans ?_ hsub
  have hexpI : IntegrableOn (fun t => Real.log X * Real.exp (-b * t)) (Ioi X) :=
    (integrableOn_exp_mul_Ioi (a := -b) (by linarith) X).const_mul _
  have hfX : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi X) := hfI.mono_set (Ioi_subset_Ioi hX)
  have hmono := setIntegral_mono_on hexpI hfX measurableSet_Ioi (fun t ht => by
    have htX : X < t := ht
    rw [show -(b * t) = -b * t by ring]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) htX.le) (Real.exp_pos _).le)
  refine le_trans (le_of_eq ?_) hmono
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -b < 0) X]
  rw [show -(b * X) = -b * X by ring]
  field_simp



theorem expneg_le_quad (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Real.quadratic_le_exp_of_nonneg hx)

/-- envelope at a rational floor: for b ≥ b0 > 0, 4 e^{-b}/b² ≤ 4 / (b0² (1 + b0 + b0²/2)). -/
theorem env_num (b b0 : ℝ) (hb0 : 0 < b0) (h : b0 ≤ b) :
    4 * Real.exp (-b) / b ^ 2 ≤ 4 / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2)) := by
  have hb : 0 < b := lt_of_lt_of_le hb0 h
  have he : Real.exp (-b) ≤ 1 / (1 + b0 + b0 ^ 2 / 2) := by
    refine le_trans (expneg_le_quad b hb.le) ?_
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : 0 < 1 + b0 + b0 ^ 2 / 2 := by positivity
  have he' : Real.exp (-b) * (1 + b0 + b0 ^ 2 / 2) ≤ 1 := by
    rw [le_div_iff₀ hq] at he; linarith
  have hsq : b0 ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith [Real.exp_pos (-b), sq_nonneg b0]

/-- THE T_5 NUMERIC CERTIFICATE + RANK-ONE CLOSE, any self-dual ε = -1 weight-2 pair whose kernel is
    Σ a_k e^{-c(k+1)t} with c ∈ [0.2221, 0.2222] (E_5: c = 2π/√800 = 0.22214...) and coefficient sign pattern of E_5
    below index 30 (a_0 = 1; only a_8 ≥ -3, a_12 ≥ -6, a_16 ≥ -2 may be negative): analytic order EXACTLY 1. -/
theorem rank_one_of_E5_pattern (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0))
    (a : ℕ → ℝ) (c : ℝ) (hc1 : 2221 / 10000 ≤ c) (hc2 : c ≤ 2222 / 10000) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)))
    (ha0 : a 0 = 1) (ha8 : -3 ≤ a 8) (ha12 : -6 ≤ a 12) (ha16 : -2 ≤ a 16) (ha28 : -10 ≤ a 28)
    (hsign : ∀ k, k < 30 → k ≠ 0 → k ≠ 8 → k ≠ 12 → k ≠ 16 → k ≠ 28 → 0 ≤ a k) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  -- weight bounds
  have hwle : ∀ k : ℕ, w k ≤ 4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 2 := fun k =>
    logexp_weight_le (c * (k + 1)) (by positivity)
  have W0 : 17 / 10 ≤ w 0 := by
    have h := logexp_weight_ge (c * ((0 : ℕ) + 1)) 2 (by positivity) (by norm_num)
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    have hl : (6931 / 10000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hE : 1 - 2 * c ≤ Real.exp (-(c * 2)) := by
      have := Real.add_one_le_exp (-(c * 2)); linarith
    have hpos : (0 : ℝ) < 1 - 2 * c := by linarith
    have key : 17 / 10 ≤ Real.log 2 * Real.exp (-(c * 2)) / c := by
      rw [le_div_iff₀ hc]
      nlinarith [mul_le_mul hl.le hE hpos.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    simpa [w] using le_trans key h
  have W8 : w 8 ≤ 21 / 100 := by
    refine le_trans (hwle 8) (le_trans (env_num _ (9 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W12 : w 12 ≤ 6 / 100 := by
    refine le_trans (hwle 12) (le_trans (env_num _ (13 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W16 : w 16 ≤ 24 / 1000 := by
    refine le_trans (hwle 16) (le_trans (env_num _ (17 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W28 : w 28 ≤ 35 / 10000 := by
    refine le_trans (hwle 28) (le_trans (env_num _ (29 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  -- head
  set L : ℕ → ℝ := fun k => if k = 0 then w 0 else if k = 8 then -3 * w 8 else if k = 12 then -6 * w 12
    else if k = 16 then -2 * w 16 else if k = 28 then -10 * w 28 else 0 with hL
  have hterm : ∀ k ∈ Finset.range 30, L k ≤ a k * w k := by
    intro k hk
    have hk30 : k < 30 := Finset.mem_range.mp hk
    simp only [hL]
    by_cases e0 : k = 0
    · subst e0; simp [ha0]
    by_cases e8 : k = 8
    · subst e8; simp; nlinarith [hw0 8]
    by_cases e12 : k = 12
    · subst e12; simp; nlinarith [hw0 12]
    by_cases e16 : k = 16
    · subst e16; simp; nlinarith [hw0 16]
    by_cases e28 : k = 28
    · subst e28; simp; nlinarith [hw0 28]
    simp only [e0, e8, e12, e16, e28, if_false]
    exact mul_nonneg (hsign k hk30 e0 e8 e12 e16 e28) (hw0 k)
  have hLsum : ∑ k ∈ Finset.range 30, L k = w 0 - 3 * w 8 - 6 * w 12 - 2 * w 16 - 10 * w 28 := by
    simp [hL, Finset.sum_range_succ]; ring
  have hhead : (31 / 50 : ℝ) ≤ ∑ k ∈ Finset.range 30,
      a k * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
    have := Finset.sum_le_sum hterm
    rw [hLsum] at this
    show (31 / 50 : ℝ) ≤ ∑ k ∈ Finset.range 30, a k * w k
    linarith
  -- tail
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrq : r ≤ 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) := by
    refine le_trans (expneg_le_quad c hc.le) ?_
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hr1 : r < 1 := lt_of_le_of_lt hrq (by norm_num)
  have hC : 4 / c ^ 2 ≤ 4 / (2221 / 10000) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  have htail : ∀ M, ∑ n ∈ Finset.range M,
      |a (n + 30)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 30 : ℕ) + 1) * t)) ≤ 9 / 20 := by
    intro M
    have hgeo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    calc ∑ n ∈ Finset.range M, |a (n + 30)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 30 : ℕ) + 1) * t))
        ≤ ∑ n ∈ Finset.range M, (4 / c ^ 2) * r ^ 31 * r ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          have := w1_env a c hc ha (n + 30)
          refine le_trans this (le_of_eq ?_)
          rw [hr, mul_assoc, ← pow_add]; ring_nf
      _ = (4 / c ^ 2) * r ^ 31 * ∑ n ∈ Finset.range M, r ^ n := by rw [Finset.mul_sum]
      _ ≤ (4 / c ^ 2) * r ^ 31 * (1 - r)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact hgeo.sum_le_tsum _ (fun n _ => pow_nonneg hr0 n)
      _ ≤ (4 / (2221 / 10000) ^ 2) * (1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2)) ^ 31 *
            (1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2))⁻¹ := by
          have h1 : (1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) : ℝ) ≤ 1 - r := by linarith
          have hpos : (0 : ℝ) < 1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) := by norm_num
          gcongr
      _ ≤ 9 / 20 := by norm_num
  exact rank_one_of_T_cert P hfg h0 hg hk he F hF hFE hint a c hc ha hser 30 (31 / 50) (9 / 20) hhead htail
    (by norm_num)

end T5Cert


/-- The E_5 rate c = 2π/√800 (conductor 800) lies in [0.2221, 0.2222] - the c-hypotheses of rank_one_of_E5_pattern. -/
theorem cE5_bounds :
    (2221 / 10000 : ℝ) ≤ 2 * Real.pi / Real.sqrt 800 ∧ 2 * Real.pi / Real.sqrt 800 ≤ 2222 / 10000 := by
  have hs1 : (28284 / 1000 : ℝ) ≤ Real.sqrt 800 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 800 ≤ 28285 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 800 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith



/-- RANK-ONE WEAK BSD ASSEMBLY, any curve W over ℚ. -/
theorem weakBSD_of_order_one (W : WeierstrassCurve ℚ) (Lam G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Lam) (hG : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Lam s * G s = W.toAffine.LSeries s)
    (hord : meromorphicOrderAt Lam 1 = 1) (hG1 : G 1 ≠ 0)
    (hr : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine ⟨fun s => Lam s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hGo : meromorphicOrderAt G 1 = 0 :=
    meromorphicOrderAt_eq_zero_of_analytic (L := G) (hG.analyticAt 1) hG1
  have hmul : meromorphicOrderAt (fun s => Lam s * G s) 1 = meromorphicOrderAt Lam 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hGo, hr]
  rfl

/-- THE E_5 RANK-ONE WEAK BSD CLOSE, reduced to its two last inputs: (PAIR) an ε = -1 self-dual weight-2 WeakFEPair
    P whose completed function times an entire G with G(1) ≠ 0 is E_5's L-series past Re s = 3/2, with real kernel F
    satisfying the FE, log-moment integrability and the q-series F t = Σ a_n e^{-c n t} (c = 2π/√800, a_n = E_5's
    Mathlib coefficients); (RANK) rank E_5(ℚ) = 1. Everything else - the T_5 certificate, every coefficient fact,
    the c bounds, order one, the assembly - is proved here. -/
theorem E5_weakBSD_of_pair_and_rank (P : WeakFEPair ℂ) (G : ℂ → ℂ)
    (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = E5Q.toAffine.LSeries s)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : MeasureTheory.IntegrableOn (fun t => Real.log t * F t) (Set.Ioi 0))
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, ((E5Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-((2 * Real.pi / Real.sqrt 800) * (k + 1) * t)))
    (hrank : Module.finrank ℤ E5Q.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E5Q.toAffine := by
  obtain ⟨f1, f9, f13, f17, f29, frest⟩ := E5_pattern_facts
  obtain ⟨hc1, hc2⟩ := cE5_bounds
  have hord : meromorphicOrderAt P.Λ 1 = 1 := by
    refine rank_one_of_E5_pattern P hfg h0 hg hk he F hF hFE hint
      (fun k => ((E5Q.LFunction (k + 1) : ℤ) : ℝ)) (2 * Real.pi / Real.sqrt 800) hc1 hc2 ?_ hser ?_ ?_ ?_ ?_ ?_ ?_
    · intro k
      have := E5_abs_le_sq (k + 1)
      have h' : |((E5Q.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast this
      simpa using h'
    · simp [f1]
    · exact_mod_cast f9
    · exact_mod_cast f13
    · exact_mod_cast f17
    · exact_mod_cast f29
    · intro k hk30 e0 e8 e12 e16 e28
      have := frest (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact_mod_cast this
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact weakBSD_of_order_one E5Q P.Λ G hΛ hG hmatch hord hG1 hrank

#print axioms E5_weakBSD_of_pair_and_rank


/- /solve#3 step 1: THE E5 CLOSE with RANK discharged by the race agent's E5_rank_one_final.
Only open input left: the ε = -1 self-dual WeakFEPair (PAIR). -/
theorem E5R_E_eq : E5R.E = E5Q.toAffine := by
  unfold E5R.E E5Q; norm_num

theorem E5_weakBSD_of_pair (P : WeakFEPair ℂ) (G : ℂ → ℂ)
    (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = E5Q.toAffine.LSeries s)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : MeasureTheory.IntegrableOn (fun t => Real.log t * F t) (Set.Ioi 0))
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, ((E5Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-((2 * Real.pi / Real.sqrt 800) * (k + 1) * t))) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E5Q.toAffine :=
  E5_weakBSD_of_pair_and_rank P G hfg h0 hg hk he hG hG1 hmatch F hF hFE hint hser
    (by rw [← E5R_E_eq]; exact E5_rank_one_final)

#print axioms E5_weakBSD_of_pair

/-! E9L: the completed L-function of y^2 = x^3 - 9x (conductor 288) as the χ12-twist of the 32a1 CM form,
built from 18 scaled CM theta blocks, matched to Mathlib's L-series on Re s > 3/2. Reuses the E32 close
(cached module) and the 36a1 scaled-pair machinery (copied verbatim below). -/
set_option linter.style.longLine false
set_option linter.unusedVariables false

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



/-- SUM-OF-BLOCKS template for a character-twisted CM L-function: a finite family of scaled CM pairs,
    block i with shifts (a i, b i) and complex weight w i (e.g. χ_n of the residue class). -/
noncomputable def blockLambda {ι : Type*} (S : Finset ι) (w : ι → ℂ) (a b : ι → UnitAddCircle)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (s : ℂ) : ℂ :=
  ∑ i ∈ S, w i * (cmFEPairS (a i) (b i) α β hα hβ).Λ s

/-- Every block sum is entire (the first analytic wall of the twisted close, for ANY weights and shifts). -/
theorem blockLambda_differentiable {ι : Type*} (S : Finset ι) (w : ι → ℂ) (a b : ι → UnitAddCircle)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Differentiable ℂ (blockLambda S w a b α β hα hβ) := by
  intro s
  unfold blockLambda
  exact DifferentiableAt.fun_sum (fun i _ =>
    (differentiableAt_const _).mul (cmFEPairS_differentiable _ _ _ _ _ _ s))
/-! ## E9 (y^2 = x^3 - 9x): the χ20-twisted Gaussian-lattice L-function as 18 scaled CM blocks. -/

namespace E5L
open HurwitzZeta Filter Asymptotics

/-- χ20 = Kronecker symbol (20/·) = (3/·) on odd n, as a function of n mod 20. -/
def chi5Z (n : ℤ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0

def chi5 (n : ℕ) : ℤ := chi5Z (n : ℤ)

lemma chi5Z_add20 (a k : ℤ) : chi5Z (a + 20 * k) = chi5Z a := by
  unfold chi5Z; rw [show a + 20 * k = a + 5 * (4 * k) by ring, Int.add_mul_emod_self_left]

/-- block weight: residue class (r, q) of (x mod 20, y mod 20). -/
def W5 (r q : ℤ) : ℤ := if Normd r q then chi5Z (r ^ 2 + q ^ 2) else 0

/-- the twisted coefficient c5 n = χ20(n) · c32(n). -/
def c5 (n : ℕ) : ℤ := chi5 n * hc n

/-- the twisted lattice summand. -/
noncomputable def lat5 (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then ((chi5Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℂ) /
    (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) ^ s else 0

lemma c5_zero : c5 0 = 0 := by simp [c5, chi5, chi5Z]

theorem c5_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), lat5 s b = LSeries.term (fun m => (c5 m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (lat5 s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (lat5 s) b
        = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold lat5
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c5 n : ℤ) : ℂ) = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℂ) := by
      rw [c5, chi5, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c5_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold lat5
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c5_eq {s : ℂ} (hs : Summable (lat5 s)) :
    LSeries (fun m => (c5 m : ℂ)) s = ∑' ab, lat5 s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [c5_fiber_tsum] at h
  exact h.tsum_eq

/-! ### one scaled block, generic in the residue class (r, q), r odd -/

theorem blk_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r q : ℤ) :
    Summable fun mn : ℤ × ℤ => |((20 * mn.2 + r : ℤ) : ℝ)| /
      ((((20 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + q : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![20 * mn.2 + r, 20 * mn.1 + q]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem blk_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 20 : ℝ) : ℂ) / ((Real.pi * (400 * (y / 20) ^ 2 + 400 * (x / 20) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (400 * (y / 20) ^ 2 + 400 * (x / 20) ^ 2) = Real.pi * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma blk_norm_term (m n r q : ℤ) (hr : r % 2 = 1) {σ : ℝ} :
    ‖(((n : ℝ) + (r : ℝ) / 20 : ℝ) : ℂ)‖ /
        (Real.pi * (400 * ((m : ℝ) + (q : ℝ) / 20) ^ 2 + 400 * ((n : ℝ) + (r : ℝ) / 20) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 20 *
        (|((20 * n + r : ℤ) : ℝ)| / ((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (400 * ((m : ℝ) + (q : ℝ) / 20) ^ 2 + 400 * ((n : ℝ) + (r : ℝ) / 20) ^ 2) =
      Real.pi * ((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + (r : ℝ) / 20 : ℝ) : ℂ)‖ = |((20 * n + r : ℤ) : ℝ)| / 20 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + (r : ℝ) / 20 = (20 * n + r) / 20 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((20 * n + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (20 * n + r : ℤ) ≠ 0 by omega)
    have : 0 < (((20 * n + r : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((20 * m + q : ℤ) : ℝ))]
  · have h2 : ((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

/-- the block kernel: evenKernel in y (shift q/20), oddKernel in x (shift r/20), both scaled by 400. -/
noncomputable def blkK (r q : ℤ) (t : ℝ) : ℂ :=
  ((evenKernel ((((q : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
    oddKernel ((((r : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) : ℝ) : ℂ)

theorem blk_mellin (r q : ℤ) (hr : r % 2 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((20 * mn.2 + r : ℤ) : ℝ) : ℂ) /
          (((((20 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (blkK r q) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (r : ℝ) / 20 : ℝ) : ℂ)‖ /
      (Real.pi * (400 * ((mn.1 : ℝ) + (q : ℝ) / 20) ^ 2 + 400 * ((mn.2 : ℝ) + (r : ℝ) / 20) ^ 2)) ^ s.re := by
    have := ((blk_summable hs r q).mul_left (Real.pi ^ (-s.re) / 20))
    refine this.congr fun mn => ?_
    rw [blk_norm_term _ _ _ _ hr]
  have h := theta_product_mellinS ((q : ℝ) / 20) ((r : ℝ) / 20) 400 400 (by norm_num) (by norm_num)
    (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((20 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + q : ℤ) : ℝ)) ^ 2 := by
    have : ((20 * mn.2 + r : ℤ) : ℝ) ≠ 0 := by
      have : (20 * mn.2 + r : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := blk_term_scale (((20 * mn.2 + r : ℤ) : ℝ)) (((20 * mn.1 + q : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (r : ℝ) / 20) = ((20 * mn.2 + r : ℤ) : ℝ) / 20 := by push_cast; ring
  have e2 : Real.pi * (400 * ((mn.1 : ℝ) + (q : ℝ) / 20) ^ 2 + 400 * (((20 * mn.2 + r : ℤ) : ℝ) / 20) ^ 2) =
      Real.pi * (400 * (((20 * mn.1 + q : ℤ) : ℝ) / 20) ^ 2 + 400 * (((20 * mn.2 + r : ℤ) : ℝ) / 20) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! ### the residue-class split -/

/-- the 18 residue classes (x mod 20, y mod 20) carrying Normd (two of them have weight 0). -/
def S5 : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 20).filter (fun i => Normd i.1 i.2)

lemma mem_S5 {i : ℤ × ℤ} : i ∈ S5 ↔ (0 ≤ i.1 ∧ i.1 < 20) ∧ (0 ≤ i.2 ∧ i.2 < 20) ∧ Normd i.1 i.2 := by
  unfold S5
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, and_assoc]

noncomputable def blkF (s : ℂ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℂ :=
  if (ab.1 % 20, ab.2 % 20) = i then lat5 s ab else 0

theorem lat5_eq_sum (s : ℂ) (ab : ℤ × ℤ) : lat5 s ab = ∑ i ∈ S5, blkF s i ab := by
  unfold blkF
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold lat5
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S5]
    unfold Normd at *
    simp only
    omega

lemma lat5_block (s : ℂ) (r q : ℤ) (hr : 0 ≤ r ∧ r < 20) (hq : 0 ≤ q ∧ q < 20) (m n : ℤ) :
    lat5 s (20 * n + r, 20 * m + q) = (W5 r q : ℂ) *
      ((((20 * n + r : ℤ) : ℝ) : ℂ) /
        (((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s) := by
  have hN : Normd (20 * n + r) (20 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi5Z ((20 * n + r) ^ 2 + (20 * m + q) ^ 2) = chi5Z (r ^ 2 + q ^ 2) := by
    rw [show (20 * n + r) ^ 2 + (20 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 20 * (20 * n ^ 2 + 2 * n * r + 20 * m ^ 2 + 2 * m * q) by ring, chi5Z_add20]
  unfold lat5 W5
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

theorem blkF_hasSum {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ) (hi : i ∈ S5) :
    HasSum (blkF s i) ((W5 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S5] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  have hr2 : r % 2 = 1 := hN.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (20 * mn.2 + r, 20 * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hoff : ∀ ab ∉ Set.range e, blkF s (r, q) ab = 0 := by
    intro ab hab
    unfold blkF
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / 20, ab.1 / 20), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := ((blk_mellin r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (W5 r q : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkF s (r, q) (20 * mn.2 + r, 20 * mn.1 + q) = _
  unfold blkF
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), lat5_block s r q hr hq mn.1 mn.2]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]

theorem lat5_hasSum {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (lat5 s) (∑ i ∈ S5, (W5 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => blkF_hasSum hs i hi)
  convert h using 1
  funext ab
  exact lat5_eq_sum s ab

/-! ### the completed L-function: 18 weighted scaled CM pairs (blockLambda), times an entire normalizer -/

noncomputable def Lam5 (s : ℂ) : ℂ :=
  blockLambda S5 (fun i => (W5 i.1 i.2 : ℂ)) (fun i => ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle)) 400 400 (by norm_num) (by norm_num) s

theorem Lam5_differentiable : Differentiable ℂ Lam5 :=
  blockLambda_differentiable _ _ _ _ _ _ _ _

theorem Lam5_eq (s : ℂ) : Lam5 s = ∑ i ∈ S5, (W5 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s := by
  unfold Lam5 blockLambda
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

noncomputable def G5 (s : ℂ) : ℂ := 20 * Gnorm (Complex.log ((Real.pi : ℝ) : ℂ)) s

theorem G5_differentiable : Differentiable ℂ G5 :=
  (differentiable_const _).mul (Gnorm_differentiable _)

theorem E5_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    Lam5 s * G5 s = LSeries (fun n => (c5 n : ℂ)) s := by
  have H := lat5_hasSum hs
  rw [lseries_c5_eq H.summable, H.tsum_eq, Lam5_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  unfold G5 Gnorm
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

/-- THE ANALYTIC MATCH (no arithmetic input): an entire function equal to the χ20-twisted 32a Dirichlet
    series on Re s > 3/2. -/
theorem E5_analytic : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((chi5 n * hc n : ℤ) : ℂ)) s :=
  ⟨fun s => Lam5 s * G5 s, Lam5_differentiable.mul G5_differentiable, fun s hs => E5_hB hs⟩


/-! ### the q-series: heat-kernel side of the same 18 blocks -/

noncomputable def latq (t : ℝ) (ab : ℤ × ℤ) : ℝ :=
  if Normd ab.1 ab.2 then ((chi5Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℝ) *
    Real.exp (-(Real.pi * (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℝ) * t)) else 0

theorem q5_fiber (t : ℝ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latq t b = (c5 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  rw [tsum_subtype (latN ⁻¹' {n}) (latq t)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (latq t) b
        = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℝ) * Real.exp (-(Real.pi * n * t)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_mul]
    have hc' : ((c5 n : ℤ) : ℝ) = ∑ b ∈ hcS n, ((chi5Z (n : ℤ) * b.1 : ℤ) : ℝ) := by
      rw [c5, chi5, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

lemma latq_block (t : ℝ) (r q : ℤ) (m n : ℤ) :
    latq t (20 * n + r, 20 * m + q) = (W5 r q : ℝ) * (((20 * n + r : ℤ) : ℝ) *
      Real.exp (-(Real.pi * ((((20 * n + r : ℤ) : ℝ)) ^ 2 + (((20 * m + q : ℤ) : ℝ)) ^ 2) * t))) := by
  have hN : Normd (20 * n + r) (20 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi5Z ((20 * n + r) ^ 2 + (20 * m + q) ^ 2) = chi5Z (r ^ 2 + q ^ 2) := by
    rw [show (20 * n + r) ^ 2 + (20 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 20 * (20 * n ^ 2 + 2 * n * r + 20 * m ^ 2 + 2 * m * q) by ring, chi5Z_add20]
  unfold latq W5
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

noncomputable def blkQ (t : ℝ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℝ :=
  if (ab.1 % 20, ab.2 % 20) = i then latq t ab else 0

theorem latq_eq_sum (t : ℝ) (ab : ℤ × ℤ) : latq t ab = ∑ i ∈ S5, blkQ t i ab := by
  unfold blkQ
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold latq
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S5]
    unfold Normd at *
    simp only
    omega

theorem blkQ_hasSum {t : ℝ} (ht : 0 < t) (i : ℤ × ℤ) (hi : i ∈ S5) :
    HasSum (blkQ t i) (20 * ((W5 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S5] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (20 * mn.2 + r, 20 * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hoff : ∀ ab ∉ Set.range e, blkQ t (r, q) ab = 0 := by
    intro ab hab
    unfold blkQ
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / 20, ab.1 / 20), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := (theta_product_hasSumS ((q : ℝ) / 20) ((r : ℝ) / 20) 400 400 (by norm_num) (by norm_num) ht).mul_left
    (20 * (W5 r q : ℝ))
  rw [← mul_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkQ t (r, q) (20 * mn.2 + r, 20 * mn.1 + q) = _
  unfold blkQ
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), latq_block t r q mn.1 mn.2]
  have hx : -Real.pi * ((mn.1 : ℝ) + (q : ℝ) / 20) ^ 2 * (400 * t) +
      -Real.pi * ((mn.2 : ℝ) + (r : ℝ) / 20) ^ 2 * (400 * t) =
      -(Real.pi * ((((20 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + q : ℤ) : ℝ)) ^ 2) * t) := by
    push_cast; ring
  rw [← hx, Real.exp_add]
  push_cast
  ring

theorem latq_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (latq t) (∑ i ∈ S5, 20 * ((W5 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))) := by
  have h := hasSum_sum (fun i hi => blkQ_hasSum ht i hi)
  convert h using 1
  funext ab
  exact latq_eq_sum t ab

theorem F5_qseries (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ S5, (W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))
      = (1 / 20) * ∑' n : ℕ, (c5 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q5_fiber] at h2
  rw [h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem F5_qseries_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (c5 n : ℝ) * Real.exp (-(Real.pi * n * t)))
      (20 * ∑ i ∈ S5, (W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t))) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q5_fiber] at h2
  rw [Finset.mul_sum]
  exact h2

theorem F5_qseries_x (x : ℝ) (hx : 0 < x) :
    (∑ i ∈ S5, (W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) x *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) x))
      = (1 / 20) * ∑' n : ℕ, (c5 n : ℝ) * Real.exp (-(Real.pi * n * x / 400)) := by
  have h := F5_qseries (x / 400) (by positivity)
  rw [show (400 : ℝ) * (x / 400) = x by ring] at h
  rw [h]
  congr 1
  refine tsum_congr (fun n => ?_)
  congr 2
  ring

end E5L

#print axioms E5L.F5_qseries
#print axioms E5L.F5_qseries_hasSum
#print axioms E5L.F5_qseries_x

/-! ### the peer link: c5 n = E5Q.LFunction n for n ≥ 1 -/

theorem E32_LFunction_eq_hc (n : ℕ) : E32Q.LFunction n = hc n := by
  have hprime : ∀ p, p.Prime → p ≠ 2 → E32Q.LFunction p = hcA6 p := by
    intro p hp hp2
    haveI hF : Fact p.Prime := ⟨hp⟩
    rw [hcA6_odd_prime p hp2]
    have hap := E32_ap_formula p hF.out hp2
    simp only at hap
    rw [hap]
    have hcnt := E32_red_count_odd p hp2
    simp only at hcnt
    rw [hcnt]
    push_cast
    ring
  refine E32_wallA hcA6 hm6 (fun p hp => ?_) (fun p hp k => ?_) n
  · by_cases h2 : p = 2
    · subst h2
      have a := E32_LFunction_ppow_zero 1 le_rfl
      rw [pow_one] at a
      rw [a]; show (0 : ℤ) = hc 2; rw [hc_even (by decide)]
    · exact hprime p hp h2
  · by_cases h2 : p = 2
    · subst h2
      show hc (2 ^ (k + 2)) = hc 2 * hc (2 ^ (k + 1)) - (if (2 : ℕ) = 2 then 0 else 2) * hc (2 ^ k)
      rw [hc_even ⟨2 ^ (k + 1), by ring⟩, hc_even (by decide : Even 2)]
      simp
    · rw [if_neg h2]; exact hrec6 p hp h2 k

theorem chi5_bridge (n : ℕ) : χ5 n = E5L.chi5 n := by
  have h1 : χ5 n = quadraticChar (ZMod 5) ((n % 5 : ℕ) : ZMod 5) := by
    rw [ZMod.natCast_mod]; rfl
  have h2 : E5L.chi5 n = E5L.chi5Z ((n % 5 : ℕ) : ℤ) := by
    unfold E5L.chi5 E5L.chi5Z
    have : ((n % 5 : ℕ) : ℤ) % 5 = (n : ℤ) % 5 := by omega
    rw [this]
  rw [h1, h2]
  have hk : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize n % 5 = k at hk ⊢
  interval_cases k <;> first | decide | rfl | (simp [E5L.chi5Z]; decide)

theorem c5_eq_E5_LFunction (n : ℕ) (hn : n ≠ 0) : E5L.c5 n = E5Q.LFunction n := by
  rw [E5_coeff_match_final n hn, E32_LFunction_eq_hc, E5L.c5, chi5_bridge]

/-- the q-series with Mathlib's own E5 coefficients. -/
theorem F5_qseries_E5 (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t) *
        oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) (400 * t)))
      = (1 / 20) * ∑' n : ℕ, (E5Q.LFunction n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  rw [E5L.F5_qseries t ht]
  congr 1
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [E5L.c5_zero]
  · rw [c5_eq_E5_LFunction n h.ne']

#print axioms E32_LFunction_eq_hc
#print axioms chi5_bridge
#print axioms c5_eq_E5_LFunction
#print axioms F5_qseries_E5


section E5Bridge
open Filter Asymptotics MeasureTheory Set Real
/-! e5p_bridge: a general self-dual eps = -1 weight-2 WeakFEPair from any real kernel with the
    functional equation F(1/x) = -x^2 F(x) and exponential decay, plus the log-moment integrability. -/

theorem kernel_top_bigO (F : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) (r : ℝ) :
    (fun x : ℝ => ((F x : ℂ) - 0)) =O[atTop] (fun x : ℝ => x ^ r) := by
  have h1 : (fun x : ℝ => ((F x : ℂ) - 0)) =O[atTop] (fun x => F x) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp [Complex.norm_real]
  exact h1.trans (hdec.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO)

noncomputable def selfDualPair (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) : WeakFEPair ℂ where
  f x := (F x : ℂ)
  g x := (F x : ℂ)
  k := 2
  ε := -1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := by norm_num
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    rw [hFE x hx', smul_eq_mul, show (x ^ (2 : ℝ)) = x ^ (2 : ℕ) by norm_cast]
    push_cast; ring
  hf_top r := kernel_top_bigO F hc hdec r
  hg_top r := kernel_top_bigO F hc hdec r

theorem selfDualPair_f (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    (selfDualPair F hcont hFE hc hdec).g = (selfDualPair F hcont hFE hc hdec).f ∧
    (selfDualPair F hcont hFE hc hdec).f₀ = 0 ∧ (selfDualPair F hcont hFE hc hdec).g₀ = 0 ∧
    (selfDualPair F hcont hFE hc hdec).k = 2 ∧ (selfDualPair F hcont hFE hc hdec).ε = -1 ∧
    ∀ x, (selfDualPair F hcont hFE hc hdec).f x = (F x : ℂ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem logF_integrableOn_Ioi_one (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0)) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    IntegrableOn (fun t => Real.log t * F t) (Ioi 1) := by
  have hco : ContinuousOn (fun t => Real.log t * F t) (Ici 1) := by
    refine ContinuousOn.mul ?_ (hcont.mono fun x (hx : 1 ≤ x) => show 0 < x by linarith)
    exact Real.continuousOn_log.mono fun x (hx : 1 ≤ x) => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
  refine integrable_of_isBigO_exp_neg (b := c / 2) (by linarith) hco ?_
  have hl : (fun t => Real.log t) =O[atTop] (fun t => Real.exp (c / 2 * t)) :=
    isLittleO_log_id_atTop.isBigO.trans
      (((isLittleO_pow_exp_pos_mul_atTop 1 (by linarith : 0 < c / 2)).isBigO).congr_left fun t => pow_one t)
  refine (hl.mul hdec).congr_right fun t => ?_
  rw [← Real.exp_add]; ring_nf

theorem logF_integrableOn (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    IntegrableOn (fun t => Real.log t * F t) (Ioi 0) := by
  set g : ℝ → ℝ := fun t => Real.log t * F t with hg
  have hi1 := logF_integrableOn_Ioi_one F hcont hc hdec
  set h : ℝ → ℝ := (Ioi (1 : ℝ)).indicator g with hh
  have hhI : IntegrableOn h (Ioi 0) := by
    have : Integrable h := (integrable_indicator_iff measurableSet_Ioi).2 hi1
    exact this.integrableOn
  have ht := (integrableOn_Ioi_comp_rpow_iff' h (p := -1) (by norm_num)).2 hhI
  have hlow : IntegrableOn g (Ioc 0 1) := by
    have ht' : IntegrableOn (fun x : ℝ => x ^ ((-1 : ℝ) - 1) • h (x ^ (-1 : ℝ))) (Ioc 0 1) :=
      ht.mono_set Ioc_subset_Ioi_self
    refine ht'.congr_fun (fun x hx => ?_) measurableSet_Ioc
    obtain ⟨hx0, hx1⟩ := hx
    have hinv : x ^ (-1 : ℝ) = 1 / x := by rw [Real.rpow_neg_one, one_div]
    have hp : x ^ ((-1 : ℝ) - 1) = 1 / x ^ 2 := by
      rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast, one_div]
    simp only [smul_eq_mul, hinv, hp, hh, hg]
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · simp
    · have hm : (1 / x) ∈ Ioi (1 : ℝ) := by
        show 1 < 1 / x; rw [lt_div_iff₀ hx0]; linarith
      rw [Set.indicator_of_mem hm, hFE x hx0, one_div x, Real.log_inv]
      have : x ^ 2 ≠ 0 := by positivity
      field_simp
  have := hlow.union hi1
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at this


/-- THE E_5 PAIR WIRING, any kernel in race normalization: a real kernel Fr with the root-number -1 law
    Fr(1/x) = -(M x²) Fr(M x) (from G(x) = -M F(M x) and the cmFEPair FE), continuous, exponentially decaying, with
    q-series Fr(x) = κ Σ a_k e^{-(c/√M)(k+1) x} and Mellin match mellin Fr · Gr = L on Re s > 3/2, yields every
    PAIR hypothesis of E5_weakBSD_of_pair (for the normalized kernel F t = κ⁻¹ Fr(√M t)). -/
theorem pair_of_scaled_kernel (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0) (hc : 0 < c)
    (a : ℕ → ℝ) (Lfun Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, a k * Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = Lfun s) :
    ∃ (P : WeakFEPair ℂ) (G : ℂ → ℂ) (F : ℝ → ℝ),
      P.g = P.f ∧ P.f₀ = 0 ∧ P.g₀ = 0 ∧ P.k = 2 ∧ P.ε = -1 ∧
      Differentiable ℂ G ∧ G 1 ≠ 0 ∧ (∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = Lfun s) ∧
      (∀ x, P.f x = (F x : ℂ)) ∧ (∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) ∧
      IntegrableOn (fun t => Real.log t * F t) (Ioi 0) ∧
      (∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t))) := by
  set u := Real.sqrt M with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr hM
  have huu : u * u = M := Real.mul_self_sqrt hM.le
  set F : ℝ → ℝ := fun t => κ⁻¹ * Fr (u * t) with hFdef
  -- continuity
  have hmap : Set.MapsTo (fun t : ℝ => u * t) (Ioi 0) (Ioi 0) := fun t ht => by
    have : (0 : ℝ) < t := ht
    show 0 < u * t; positivity
  have hcF : ContinuousOn F (Ioi 0) :=
    continuousOn_const.mul (hcont.comp (continuous_const.mul continuous_id).continuousOn hmap)
  -- unit FE
  have hFEF : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x := by
    intro x hx
    have hy : 0 < x / u := by positivity
    have h := hFE (x / u) hy
    have e1 : 1 / (x / u) = u * (1 / x) := by field_simp
    have e2 : M * (x / u) = u * x := by rw [← huu]; field_simp
    have e3 : M * (x / u) ^ 2 = x ^ 2 := by rw [← huu]; field_simp
    rw [e1, e2, e3] at h
    simp only [hFdef]
    rw [h]; ring
  -- decay
  have hdecF : (fun x => F x) =O[atTop] (fun x => Real.exp (-(d * u) * x)) := by
    have ht : Tendsto (fun x : ℝ => u * x) atTop atTop := tendsto_id.const_mul_atTop hu0
    have h1 := (hdec.comp_tendsto ht).const_mul_left κ⁻¹
    refine h1.congr_left (fun x => rfl) |>.congr_right (fun x => ?_)
    simp only [Function.comp]; ring_nf
  have hdu : 0 < d * u := by positivity
  -- q-series
  have hserF : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)) := by
    intro t ht
    simp only [hFdef]
    rw [hser (u * t) (by positivity), ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    congr 1; funext k; congr 2
    field_simp
  -- the pair
  refine ⟨selfDualPair F hcF hFEF hdu hdecF, fun s => (κ : ℂ) * (u : ℂ) ^ s * Gr s, F, ?_⟩
  obtain ⟨hfg, h0, hg, hk, he, hf⟩ := selfDualPair_f F hcF hFEF hdu hdecF
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  refine ⟨hfg, h0, hg, hk, he, ?_, ?_, ?_, hf, hFEF, logF_integrableOn F hcF hFEF hdu hdecF, hserF⟩
  · exact (differentiable_const _).mul ((differentiable_id.const_cpow (Or.inl huC))) |>.mul hGr
  · refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hκ) ?_) hGr1
    rw [Complex.cpow_one]; exact huC
  · intro s hs
    rw [WeakFEPair.Λ_eq_mellin_of_zero' _ h0 hg]
    have hfun : (selfDualPair F hcF hFEF hdu hdecF).f = fun x => ((κ⁻¹ : ℝ) : ℂ) • ((Fr (u * x) : ℝ) : ℂ) := by
      funext x; rw [hf x]; simp only [hFdef, smul_eq_mul]; push_cast; ring
    rw [hfun, mellin_const_smul, mellin_comp_mul_left (fun x => ((Fr x : ℝ) : ℂ)) s hu0]
    rw [← hmatch s hs]
    have hcp : (u : ℂ) ^ (-s) * (u : ℂ) ^ s = 1 := by
      rw [Complex.cpow_neg, inv_mul_cancel₀]
      rw [Complex.cpow_def_of_ne_zero huC]; exact Complex.exp_ne_zero _
    simp only [smul_eq_mul]
    push_cast
    have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    calc (κ : ℂ)⁻¹ * ((u : ℂ) ^ (-s) * mellin (fun x => ((Fr x : ℝ) : ℂ)) s) * ((κ : ℂ) * (u : ℂ) ^ s * Gr s)
        = ((κ : ℂ)⁻¹ * κ) * ((u : ℂ) ^ (-s) * (u : ℂ) ^ s) * (mellin (fun x => ((Fr x : ℝ) : ℂ)) s * Gr s) := by
          ring
      _ = mellin (fun x => ((Fr x : ℝ) : ℂ)) s * Gr s := by rw [inv_mul_cancel₀ hκC, hcp]; ring

end E5Bridge

section E5Blocks
open HurwitzZeta Filter Asymptotics


/-- one scaled block evenKernel(a, λx)·oddKernel(b, λx) decays exponentially. -/
theorem block_decay (a b : UnitAddCircle) (l : ℝ) (hl : 0 < l) :
    ∃ c > 0, (fun x : ℝ => evenKernel a (l * x) * oddKernel b (l * x)) =O[atTop] fun x => Real.exp (-c * x) := by
  obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub a
  obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel b
  -- evenKernel is bounded at infinity
  have hEb : (fun x => evenKernel a x) =O[atTop] (fun _ => (1 : ℝ)) := by
    have h1 : (fun x : ℝ => Real.exp (-p * x)) =O[atTop] (fun _ => (1 : ℝ)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))).isBigO_one ℝ
    have := (hE.trans h1).add (isBigO_const_const (if a = 0 then (1 : ℝ) else 0) one_ne_zero atTop)
    simpa using this
  have hprod : (fun x => evenKernel a x * oddKernel b x) =O[atTop] fun x => Real.exp (-q * x) := by
    simpa using hEb.mul hO
  have htend : Tendsto (fun x : ℝ => l * x) atTop atTop := tendsto_id.const_mul_atTop hl
  refine ⟨q * l, by positivity, ?_⟩
  have := hprod.comp_tendsto htend
  refine this.congr_right (fun x => ?_)
  simp only [Function.comp]; ring_nf

/-- THE DECAY INPUT of the E_5 self-dual pair, any finite weighted family of scaled theta blocks:
    Σ_i w_i evenKernel(a_i, λx) oddKernel(b_i, λx) = O(e^{-cx}) for some c > 0. -/
theorem block_sum_decay {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a b : ι → UnitAddCircle) (l : ℝ) (hl : 0 < l) :
    ∃ c > 0, (fun x : ℝ => ∑ i ∈ S, w i * (evenKernel (a i) (l * x) * oddKernel (b i) (l * x)))
      =O[atTop] fun x => Real.exp (-c * x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simpa using isBigO_zero _ _⟩
  | insert j T hj ih =>
    obtain ⟨c1, hc1, h1⟩ := ih
    obtain ⟨c2, hc2, h2⟩ := block_decay (a j) (b j) l hl
    refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
    have hm : ∀ c, min c1 c2 ≤ c →
        (fun x : ℝ => Real.exp (-c * x)) =O[atTop] fun x => Real.exp (-(min c1 c2) * x) := by
      intro c hc
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
        one_mul]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsum : (fun x : ℝ => ∑ i ∈ insert j T, w i * (evenKernel (a i) (l * x) * oddKernel (b i) (l * x)))
        = fun x => w j * (evenKernel (a j) (l * x) * oddKernel (b j) (l * x)) +
          ∑ i ∈ T, w i * (evenKernel (a i) (l * x) * oddKernel (b i) (l * x)) := by
      funext x; rw [Finset.sum_insert hj]
    rw [hsum]
    exact ((h2.trans (hm c2 (min_le_right _ _))).const_mul_left (w j)).add
      (h1.trans (hm c1 (min_le_left _ _)))



/-- CONTINUITY INPUT of the E_5 self-dual pair, any finite weighted family of scaled theta blocks: the block sum
    x ↦ Σ_i w_i evenKernel(a_i, l x) oddKernel(b_i, l x) is continuous on (0,∞), also after rescaling x ↦ u x. -/
theorem block_sum_continuousOn {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a b : ι → UnitAddCircle) (l u : ℝ)
    (hl : 0 < l) (hu : 0 < u) :
    ContinuousOn (fun x : ℝ => ∑ i ∈ S, w i * (evenKernel (a i) (l * (u * x)) * oddKernel (b i) (l * (u * x))))
      (Set.Ioi 0) := by
  refine continuousOn_finset_sum S fun i _ => ?_
  have hmap : Set.MapsTo (fun x : ℝ => l * (u * x)) (Set.Ioi 0) (Set.Ioi 0) := fun x hx => by
    have : (0 : ℝ) < x := hx
    show 0 < l * (u * x); positivity
  have hlin : ContinuousOn (fun x : ℝ => l * (u * x)) (Set.Ioi 0) :=
    (continuous_const.mul (continuous_const.mul continuous_id)).continuousOn
  exact continuousOn_const.mul (((continuousOn_evenKernel (a i)).comp hlin hmap).mul
    ((continuousOn_oddKernel (b i)).comp hlin hmap))

end E5Blocks

/-! ## E5 FINAL: weak BSD for y^2 = x^3 - 25x from the kernel functional equation. -/
section E5Final
open HurwitzZeta Filter Asymptotics MeasureTheory Set

theorem E5F_mellinConvergent_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    MellinConvergent P.f s := by
  have h := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  unfold MellinConvergent at h ⊢
  refine h.congr_fun_ae ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hnull] with x hx0 hx1
  congr 1
  show P.f_modif x = P.f x
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

theorem E5F_blkK_mc (r q : ℤ) (s : ℂ) : MellinConvergent (E5L.blkK r q) s :=
  E5F_mellinConvergent_of_zero (cmFEPairS ((((q : ℝ) / 20 : ℝ)) : UnitAddCircle)
    ((((r : ℝ) / 20 : ℝ)) : UnitAddCircle) 400 400 (by norm_num) (by norm_num)) rfl rfl s

theorem E5F_mellin_sum (s : ℂ) :
    mellin (fun t => ∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℂ) * E5L.blkK i.1 i.2 t) s = E5L.Lam5 s := by
  rw [E5L.Lam5_eq]
  unfold mellin
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [smul_eq_mul]; ring
  · intro i _
    have h := (E5F_blkK_mc i.1 i.2 s).const_smul (E5L.W5 i.1 i.2 : ℂ)
    unfold MellinConvergent at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]; try ring

noncomputable def Fr5 (x : ℝ) : ℝ := ∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) x * oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) x)

theorem Fr5_cast400 (t : ℝ) :
    ((Fr5 (400 * t) : ℝ) : ℂ) = ∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℂ) * E5L.blkK i.1 i.2 t := by
  simp only [Fr5, E5L.blkK, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]

theorem Fr5_mellin (s : ℂ) : mellin (fun x => ((Fr5 x : ℝ) : ℂ)) s = (400 : ℂ) ^ s * E5L.Lam5 s := by
  have h := mellin_comp_mul_left (fun x => ((Fr5 x : ℝ) : ℂ)) s (by norm_num : (0 : ℝ) < 400)
  simp only [Fr5_cast400] at h
  rw [E5F_mellin_sum, smul_eq_mul] at h
  have h4' : ((400 : ℝ) : ℂ) = (400 : ℂ) := by norm_num
  rw [h4'] at h
  have h4 : (400 : ℂ) ≠ 0 := by norm_num
  have hc : (400 : ℂ) ^ s * (400 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  rw [h, ← mul_assoc, hc, one_mul]

theorem E5F_LSeries_c5 (s : ℂ) :
    _root_.LSeries (fun n => (E5L.c5 n : ℂ)) s = E5Q.toAffine.LSeries s := by
  show _root_.LSeries (fun n => (E5L.c5 n : ℂ)) s = _root_.LSeries (fun n => ((E5Q.LFunction n : ℤ) : ℂ)) s
  unfold _root_.LSeries
  congr 1; funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, c5_eq_E5_LFunction n hn]

theorem Fr5_match (s : ℂ) (hs : 3 / 2 < s.re) :
    mellin (fun x => ((Fr5 x : ℝ) : ℂ)) s * ((400 : ℂ) ^ (-s) * E5L.G5 s) = E5Q.toAffine.LSeries s := by
  rw [Fr5_mellin]
  have h4 : (400 : ℂ) ≠ 0 := by norm_num
  have hc : (400 : ℂ) ^ s * (400 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  calc (400 : ℂ) ^ s * E5L.Lam5 s * ((400 : ℂ) ^ (-s) * E5L.G5 s)
      = ((400 : ℂ) ^ s * (400 : ℂ) ^ (-s)) * (E5L.Lam5 s * E5L.G5 s) := by ring
    _ = _root_.LSeries (fun n => (E5L.c5 n : ℂ)) s := by rw [hc, one_mul, E5L.E5_hB hs]
    _ = E5Q.toAffine.LSeries s := E5F_LSeries_c5 s

theorem Fr5_ser (x : ℝ) (hx : 0 < x) :
    Fr5 x = (1 / 20) * ∑' k : ℕ, ((E5Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 800 / Real.sqrt 800 * (k + 1) * x)) := by
  have hs : Real.sqrt 800 * Real.sqrt 800 = 800 := Real.mul_self_sqrt (by norm_num)
  have hT : (∑' k : ℕ, ((E5Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 800 / Real.sqrt 800 * (k + 1) * x))) =
      ∑' k : ℕ, ((E5L.c5 (k + 1) : ℤ) : ℝ) * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) * (x / 400))) := by
    refine tsum_congr (fun k => ?_)
    rw [c5_eq_E5_LFunction (k + 1) (Nat.succ_ne_zero k), div_div, hs]
    congr 1; congr 1; push_cast; ring
  rw [hT]
  have H := E5L.F5_qseries_hasSum (x / 400) (by positivity)
  rw [show (400 : ℝ) * (x / 400) = x by ring] at H
  have h0 := H.summable.tsum_eq_zero_add
  rw [H.tsum_eq] at h0
  simp only [E5L.c5_zero, Int.cast_zero, zero_mul, zero_add] at h0
  unfold Fr5
  linear_combination (1 / 20 : ℝ) * h0

theorem Fr5_cont : ContinuousOn Fr5 (Ioi 0) := by
  have h := block_sum_continuousOn E5L.S5 (fun i => (E5L.W5 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle))
    1 1 one_pos one_pos
  refine h.congr (fun x _ => ?_)
  simp only [Fr5, one_mul]

theorem Fr5_decay : ∃ d > 0, (fun x => Fr5 x) =O[atTop] (fun x => Real.exp (-d * x)) := by
  obtain ⟨d, hd, h⟩ := block_sum_decay E5L.S5 (fun i => (E5L.W5 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle))
    1 one_pos
  exact ⟨d, hd, h.congr_left (fun x => by simp only [Fr5, one_mul])⟩

theorem Gr5_diff : Differentiable ℂ (fun s : ℂ => (400 : ℂ) ^ (-s) * E5L.G5 s) :=
  (differentiable_id.neg.const_cpow (Or.inl (by norm_num))).mul E5L.G5_differentiable

theorem Gr5_one : (400 : ℂ) ^ (-(1 : ℂ)) * E5L.G5 1 ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  · unfold E5L.G5; exact mul_ne_zero (by norm_num) (Gnorm_one_ne_zero _)

theorem E5_weakBSD_of_FE (hFE : ∀ x : ℝ, 0 < x → Fr5 (1 / x) = -(800 * x ^ 2) * Fr5 (800 * x)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E5Q.toAffine := by
  obtain ⟨d, hd, hdec⟩ := Fr5_decay
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr5 800 (1 / 20) (2 * Real.pi / Real.sqrt 800) (by norm_num) (by norm_num)
      (by positivity) (fun k => ((E5Q.LFunction (k + 1) : ℤ) : ℝ)) (fun s => E5Q.toAffine.LSeries s)
      (fun s => (400 : ℂ) ^ (-s) * E5L.G5 s) Fr5_cont hFE hd hdec Fr5_ser Gr5_diff Gr5_one Fr5_match
  exact E5_weakBSD_of_pair P G hfg h0 hg hk he hG hG1 hm F hF hFEF hint hserF

end E5Final

/-! GAP A piece 15: per-term ζ-form of the dual lattice coefficient and the list-sum HasSum engine. -/

open HurwitzZeta Real Complex

noncomputable def ζ20 : ℂ := cexp (2 * Real.pi * I / 20)

theorem ζ20_pow (k : ℕ) : ζ20 ^ k = cexp (2 * Real.pi * I * k / 20) := by
  unfold ζ20; rw [← Complex.exp_nat_mul]; congr 1; ring

theorem expζ (k : ℤ) : cexp (2 * Real.pi * I * k / 20) = ζ20 ^ ((k % 20).toNat) := by
  have hk : k = 20 * (k / 20) + k % 20 := by omega
  have h0 : 0 ≤ k % 20 := Int.emod_nonneg k (by norm_num)
  rw [ζ20_pow]
  have : ((((k % 20).toNat : ℕ) : ℤ) : ℂ) = ((k % 20 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg h0]
  have e : 2 * (Real.pi : ℂ) * I * (k : ℂ) / 20 =
      ((k / 20 : ℤ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I * ((k % 20 : ℤ) : ℂ) / 20 := by
    conv_lhs => rw [hk]
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  congr 1
  rw [← this]; push_cast; ring

/-- the list-sum HasSum engine -/
theorem hasSum_list_map {α β : Type*} (L : List α) (f : α → β → ℂ) (g : α → ℂ)
    (h : ∀ t ∈ L, HasSum (f t) (g t)) : HasSum (fun b => (L.map (fun t => f t b)).sum) (L.map g).sum := by
  induction L with
  | nil => simpa using hasSum_zero
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun t ht => h t (by simp [ht])))

/-- one dual term in ζ-form: e(p m/20)·e^{-πm²x}·(−i n e(q n/20) e^{−πn²x}) = −i n ζ^((pm+qn) mod 20) e^{−π(m²+n²)x} -/
theorem dual_term (p q m n : ℤ) (x : ℝ) :
    (cexp (2 * π * I * ((p : ℝ) / 20 : ℝ) * m) * rexp (-π * m ^ 2 * x)) *
      (-I * n * cexp (2 * π * I * ((q : ℝ) / 20 : ℝ) * n) * rexp (-π * n ^ 2 * x)) =
    -I * n * ζ20 ^ (((p * m + q * n) % 20).toNat) * rexp (-π * (m ^ 2 + n ^ 2) * x) := by
  rw [← expζ]
  have e1 : cexp (2 * π * I * ((p : ℝ) / 20 : ℝ) * m) * cexp (2 * π * I * ((q : ℝ) / 20 : ℝ) * n) =
      cexp (2 * π * I * ((p * m + q * n : ℤ) : ℂ) / 20) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : (rexp (-π * m ^ 2 * x) : ℂ) * (rexp (-π * n ^ 2 * x) : ℂ) = (rexp (-π * (m ^ 2 + n ^ 2) * x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [← e1, ← e2]
  ring

theorem cos_terms_norm_summable (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => ‖cexp (2 * π * I * a * n) * rexp (-π * n ^ 2 * t)‖ := by
  have h := summable_abs_iff.2 (hasSum_int_evenKernel 0 ht).summable
  refine h.congr (fun n => ?_)
  rw [norm_mul, Complex.norm_exp]
  have : (2 * ↑π * I * ↑a * ↑n : ℂ).re = 0 := by simp
  rw [this, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp

theorem sin_terms_norm_summable (b : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => ‖-I * n * cexp (2 * π * I * b * n) * rexp (-π * n ^ 2 * t)‖ := by
  have h := summable_abs_iff.2 (hasSum_int_oddKernel 0 ht).summable
  refine h.congr (fun n => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
  have : (2 * ↑π * I * ↑b * ↑n : ℂ).re = 0 := by simp
  rw [this, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_intCast]
  simp [abs_mul]

theorem dual_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => (cexp (2 * π * I * a * mn.1) * rexp (-π * mn.1 ^ 2 * t)) *
        (-I * mn.2 * cexp (2 * π * I * b * mn.2) * rexp (-π * mn.2 ^ 2 * t)))
      ((cosKernel a t : ℂ) * (sinKernel b t : ℂ)) := by
  have hs := summable_mul_of_summable_norm (cos_terms_norm_summable a ht) (sin_terms_norm_summable b ht)
  have H := HasSum.mul (hasSum_int_cosKernel a ht) (hasSum_int_sinKernel b ht) hs
  exact H

def T : List (ℤ × ℕ × ℕ) := [(1, 0, 1), (0, 2, 19), (0, 0, 5), (-1, 2, 3), (1, 0, 9), (-1, 2, 7), (1, 0, 13), (0, 2, 11), (1, 0, 17), (1, 2, 15), (-1, 4, 1), (-1, 6, 19), (1, 4, 5), (0, 6, 3), (-1, 4, 9), (0, 6, 7), (0, 4, 13), (-1, 6, 11), (0, 4, 17), (1, 6, 15), (0, 8, 1), (1, 10, 19), (1, 8, 5), (1, 10, 3), (0, 8, 9), (1, 10, 7), (-1, 8, 13), (1, 10, 11), (-1, 8, 17), (0, 10, 15), (0, 12, 1), (-1, 14, 19), (1, 12, 5), (0, 14, 3), (0, 12, 9), (0, 14, 7), (-1, 12, 13), (-1, 14, 11), (-1, 12, 17), (1, 14, 15), (-1, 16, 1), (0, 18, 19), (1, 16, 5), (-1, 18, 3), (-1, 16, 9), (-1, 18, 7), (0, 16, 13), (0, 18, 11), (0, 16, 17), (1, 18, 15)]
noncomputable def SD (r1 r2 : ℕ) : ℂ := (T.map (fun t => (t.1 : ℂ) * ζ20 ^ ((t.2.1 * r1 + t.2.2 * r2) % 20))).sum


/-! GAP A piece 16: the dual kernel Gk (built from the table T) as a lattice sum with coefficient
−i·n·S(m mod 20, n mod 20)·e^{−π(m²+n²)x}. -/

noncomputable def Gk (x : ℝ) : ℂ :=
  (T.map (fun t => (t.1 : ℂ) * ((cosKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
    sinKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))).sum

theorem zeta_exp_congr (p q : ℕ) (m n : ℤ) :
    ζ20 ^ ((((p : ℤ) * m + (q : ℤ) * n) % 20).toNat) =
      ζ20 ^ ((p * (m % 20).toNat + q * (n % 20).toNat) % 20) := by
  have hm : 0 ≤ m % 20 := Int.emod_nonneg m (by norm_num)
  have hn : 0 ≤ n % 20 := Int.emod_nonneg n (by norm_num)
  congr 1
  have h1 : ((p : ℤ) * m + (q : ℤ) * n) % 20 = ((p : ℤ) * (m % 20) + (q : ℤ) * (n % 20)) % 20 := by
    have : (p : ℤ) * m + (q : ℤ) * n ≡ (p : ℤ) * (m % 20) + (q : ℤ) * (n % 20) [ZMOD 20] :=
      Int.ModEq.add (Int.ModEq.mul_left _ (Int.mod_modEq m 20).symm)
        (Int.ModEq.mul_left _ (Int.mod_modEq n 20).symm)
    exact this
  rw [h1]
  have h2 : (p : ℤ) * (m % 20) + (q : ℤ) * (n % 20) = (((p * (m % 20).toNat + q * (n % 20).toNat) : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn]
  rw [h2]; omega
  

theorem Gk_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => -I * mn.2 * SD (mn.1 % 20).toNat (mn.2 % 20).toNat *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)) (Gk x) := by
  have H := hasSum_list_map T
    (fun t (mn : ℤ × ℤ) => (t.1 : ℂ) * ((cexp (2 * π * I * ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) * mn.1) *
        rexp (-π * mn.1 ^ 2 * x)) *
      (-I * mn.2 * cexp (2 * π * I * ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) * mn.2) * rexp (-π * mn.2 ^ 2 * x))))
    (fun t => (t.1 : ℂ) * ((cosKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
      sinKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))
    (fun t _ => by
      have := (dual_product_hasSum ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20) ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20) hx).mul_left (t.1 : ℂ)
      push_cast at this ⊢
      exact this)
  refine H.congr_fun ?_
  intro mn
  simp only [dual_term, SD]
  have hf : ∀ t : ℤ × ℕ × ℕ, (t.1 : ℂ) * (-I * (mn.2 : ℂ) * ζ20 ^ (((t.2.1 : ℤ) * mn.1 + (t.2.2 : ℤ) * mn.2) % 20).toNat *
      ((rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) : ℝ) : ℂ)) =
      ((t.1 : ℂ) * ζ20 ^ ((t.2.1 * (mn.1 % 20).toNat + t.2.2 * (mn.2 % 20).toNat) % 20)) *
        (-I * (mn.2 : ℂ) * ((rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) : ℝ) : ℂ)) := by
    intro t; rw [zeta_exp_congr]; ring
  rw [List.map_congr_left (fun t _ => hf t), List.sum_map_mul_right]
  ring

def chi5i (n : ℤ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1
def chi4i (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
noncomputable def R (r1 r2 : ℕ) : ℂ :=
  if r1 % 2 = 1 ∧ r2 % 2 = 1 then ((-10 * chi4i (r2 : ℤ) * chi5i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) : ℤ) : ℂ) * ζ20 ^ 5
  else if r1 % 2 = 0 ∧ r2 % 2 = 0 then ((-10 * chi5i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) * (-1) ^ (r2 / 2) : ℤ) : ℂ)
  else 0


/-! GAP A piece 17: the residue formula R read back in the integers m, n (parity split). -/

theorem ζ20_five' : ζ20 ^ 5 = I := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 5 / 20 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem chi5_half_congr (m n : ℤ) (hp : (m % 2 = n % 2)) :
    chi5i ((((m % 20).toNat ^ 2 + (n % 20).toNat ^ 2) / 2 : ℕ) : ℤ) = chi5i ((m ^ 2 + n ^ 2) / 2) := by
  have ha : 0 ≤ m % 20 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 20 := Int.emod_nonneg n (by norm_num)
  set a := m % 20 with ha'
  set b := n % 20 with hb'
  have hm : m = 20 * (m / 20) + a := by omega
  have hn : n = 20 * (n / 20) + b := by omega
  set q := m / 20
  set q' := n / 20
  have hcast : ((((a.toNat ^ 2 + b.toNat ^ 2) / 2 : ℕ)) : ℤ) = (a ^ 2 + b ^ 2) / 2 := by
    push_cast [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; rfl
  rw [hcast]
  have hsq : m ^ 2 + n ^ 2 = (a ^ 2 + b ^ 2) + (20 * (q * a + q' * b + 10 * q ^ 2 + 10 * q' ^ 2)) * 2 := by
    rw [hm, hn]; ring
  rw [hsq, Int.add_mul_ediv_right _ _ two_ne_zero]
  unfold chi5i
  have : ((a ^ 2 + b ^ 2) / 2 + 20 * (q * a + q' * b + 10 * q ^ 2 + 10 * q' ^ 2)) % 5 = ((a ^ 2 + b ^ 2) / 2) % 5 := by omega
  rw [this]

theorem R_eq (m n : ℤ) :
    -I * (n : ℂ) * R (m % 20).toNat (n % 20).toNat =
      (if m % 2 = 1 ∧ n % 2 = 1 then ((-10 * n * chi4i n * chi5i ((m ^ 2 + n ^ 2) / 2) : ℤ) : ℂ) else 0) +
      (if m % 2 = 0 ∧ n % 2 = 0 then ((10 * n * chi5i ((m ^ 2 + n ^ 2) / 2) * (-1) ^ ((n % 20).toNat / 2) : ℤ) : ℂ) * I else 0) := by
  have ha : 0 ≤ m % 20 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 20 := Int.emod_nonneg n (by norm_num)
  have p1 : ((m % 20).toNat % 2 = 1 ↔ m % 2 = 1) := by omega
  have p2 : ((n % 20).toNat % 2 = 1 ↔ n % 2 = 1) := by omega
  have p3 : ((m % 20).toNat % 2 = 0 ↔ m % 2 = 0) := by omega
  have p4 : ((n % 20).toNat % 2 = 0 ↔ n % 2 = 0) := by omega
  have c4 : chi4i (((n % 20).toNat : ℕ) : ℤ) = chi4i n := by
    unfold chi4i; rw [Int.toNat_of_nonneg hb]
    have : n % 20 % 4 = n % 4 := by omega
    rw [this]
  unfold R
  by_cases ho : m % 2 = 1 ∧ n % 2 = 1
  · rw [if_pos (by rw [p1, p2]; exact ho), if_pos ho, if_neg (by omega), c4,
      chi5_half_congr m n (by omega), ζ20_five']
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [if_neg (by rw [p1, p2]; exact ho), if_neg ho]
    by_cases he : m % 2 = 0 ∧ n % 2 = 0
    · rw [if_pos (by rw [p3, p4]; exact he), if_pos he, chi5_half_congr m n (by omega)]
      push_cast; ring
    · rw [if_neg (by rw [p3, p4]; exact he), if_neg he]; ring



/-! GAP A piece 18: the even/even half of the dual coefficient sums to ZERO (odd under n ↦ −n). -/

noncomputable def Ceven (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 0 ∧ mn.2 % 2 = 0 then
    ((10 * mn.2 * chi5i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) * (-1) ^ ((mn.2 % 20).toNat / 2) : ℤ) : ℂ) * I *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem negpow_congr (n : ℤ) (hn : n % 2 = 0) :
    ((-1 : ℤ) ^ (((-n) % 20).toNat / 2)) = (-1) ^ ((n % 20).toNat / 2) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (n % 20).toNat / 2)]
  congr 1
  omega

theorem Ceven_odd (x : ℝ) (m n : ℤ) : Ceven x (m, -n) = -Ceven x (m, n) := by
  unfold Ceven
  simp only
  by_cases h : m % 2 = 0 ∧ n % 2 = 0
  · rw [if_pos ⟨h.1, by omega⟩, if_pos h, negpow_congr n h.2]
    push_cast; ring
  · rw [if_neg (by omega), if_neg h]; ring

theorem Ceven_tsum_zero (x : ℝ) : ∑' mn : ℤ × ℤ, Ceven x mn = 0 := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (v.1, -v.2), fun v => (v.1, -v.2), fun v => by simp, fun v => by simp⟩
  have h := Equiv.tsum_eq e (Ceven x)
  have h2 : ∑' mn : ℤ × ℤ, Ceven x (e mn) = -∑' mn : ℤ × ℤ, Ceven x mn := by
    rw [← tsum_neg]; refine tsum_congr (fun mn => ?_)
    show Ceven x (mn.1, -mn.2) = -Ceven x mn
    exact Ceven_odd x mn.1 mn.2
  rw [h2] at h
  have : (2 : ℂ) * ∑' mn : ℤ × ℤ, Ceven x mn = 0 := by linear_combination -h
  simpa using this



/-! GAP A piece 19: Gk splits as (odd/odd part) + (even/even part = 0); the odd/odd part reindexed by
(a, b) ↦ (a − b, a + b) is −10·Σ hw(a,b)·χ₅(a²+b²)·e^{−2π(a²+b²)x}. -/

noncomputable def Codd (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 1 ∧ mn.2 % 2 = 1 then
    ((-10 * mn.2 * chi4i mn.2 * chi5i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) : ℤ) : ℂ) * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem coef_split (x : ℝ) (hSD : ∀ r1 r2 : ℕ, r1 < 20 → r2 < 20 → SD r1 r2 = R r1 r2) (mn : ℤ × ℤ) :
    -I * mn.2 * SD (mn.1 % 20).toNat (mn.2 % 20).toNat * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) =
      Codd x mn + Ceven x mn := by
  rw [hSD _ _ (by omega) (by omega), R_eq]
  unfold Codd Ceven
  split_ifs <;> ring

theorem Gk_eq_odd_tsum {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 20 → r2 < 20 → SD r1 r2 = R r1 r2)
    (hsum : Summable (Ceven x)) : Gk x = ∑' mn, Codd x mn := by
  have H := Gk_hasSum hx
  have H' : HasSum (fun mn => Codd x mn + Ceven x mn) (Gk x) := H.congr_fun (fun mn => (coef_split x hSD mn).symm)
  have hodd : Summable (Codd x) := by
    have := H'.summable.sub hsum
    simpa using this
  rw [← H'.tsum_eq, Summable.tsum_add hodd hsum, Ceven_tsum_zero, add_zero]

/-- the odd/odd reindex -/
theorem Codd_reindex (x : ℝ) :
    ∑' mn, Codd x mn = ∑' ab : ℤ × ℤ, Codd x (ab.1 - ab.2, ab.1 + ab.2) := by
  have hinj : Function.Injective (fun ab : ℤ × ℤ => (ab.1 - ab.2, ab.1 + ab.2)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  refine (hinj.tsum_eq ?_).symm
  intro mn hmn
  by_cases h : mn.1 % 2 = 1 ∧ mn.2 % 2 = 1
  · exact ⟨((mn.1 + mn.2) / 2, (mn.2 - mn.1) / 2), by simp only; exact Prod.ext (by omega) (by omega)⟩
  · exact absurd (show Codd x mn = 0 by unfold Codd; rw [if_neg h]) hmn

theorem Codd_at (x : ℝ) (a b : ℤ) :
    Codd x (a - b, a + b) = ((-10 * ((a + b) * chi4i (a + b)) * chi5i (a ^ 2 + b ^ 2) : ℤ) : ℂ) *
      rexp (-π * (2 * (a ^ 2 + b ^ 2)) * x) := by
  unfold Codd
  simp only
  have hq : ((a - b) ^ 2 + (a + b) ^ 2) / 2 = a ^ 2 + b ^ 2 := by
    rw [show (a - b) ^ 2 + (a + b) ^ 2 = (a ^ 2 + b ^ 2) * 2 by ring, Int.mul_ediv_cancel _ two_ne_zero]
  by_cases h : (a + b) % 2 = 1
  · rw [if_pos ⟨by omega, h⟩, hq]
    push_cast; ring_nf
  · rw [if_neg (by omega)]
    have : chi4i (a + b) = 0 := by unfold chi4i; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; simp



/-! GAP A piece 20: summability, orbit collapse, norm grouping ⇒
Gk x = −40·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}. -/

theorem gauss1_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun a : ℤ => (1 + |(a : ℝ)|) * rexp (-π * (a : ℝ) ^ 2 * t)) := by
  have h1 : Summable (fun a : ℤ => rexp (-π * (a : ℝ) ^ 2 * t)) := by
    have := (hasSum_int_evenKernel 0 ht).summable; simpa using this
  have h2 : Summable (fun a : ℤ => |(a : ℝ)| * rexp (-π * (a : ℝ) ^ 2 * t)) := by
    have := summable_abs_iff.2 (hasSum_int_oddKernel 0 ht).summable
    refine this.congr (fun a => ?_)
    simp [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (h1.add h2).congr (fun a => ?_)
  ring

theorem gauss_abs_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * t)) := by
  have hu := gauss1_summable ht
  have hp : Summable (fun v : ℤ × ℤ => ((1 + |(v.1 : ℝ)|) * rexp (-π * (v.1 : ℝ) ^ 2 * t)) *
      ((1 + |(v.2 : ℝ)|) * rexp (-π * (v.2 : ℝ) ^ 2 * t))) :=
    Summable.mul_of_nonneg hu hu (fun a => by positivity) (fun a => by positivity)
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) hp
  have e : rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * t) =
      rexp (-π * (v.1 : ℝ) ^ 2 * t) * rexp (-π * (v.2 : ℝ) ^ 2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have ha : (0 : ℝ) ≤ |(v.1 : ℝ)| := abs_nonneg _
  have hb : (0 : ℝ) ≤ |(v.2 : ℝ)| := abs_nonneg _
  have hc : (((|v.1| + |v.2| : ℤ)) : ℝ) ≤ (1 + |(v.1 : ℝ)|) * (1 + |(v.2 : ℝ)|) := by
    push_cast; nlinarith
  have hx := Real.exp_pos (-π * (v.1 : ℝ) ^ 2 * t)
  have hy := Real.exp_pos (-π * (v.2 : ℝ) ^ 2 * t)
  calc (((|v.1| + |v.2| : ℤ)) : ℝ) * (rexp (-π * (v.1 : ℝ) ^ 2 * t) * rexp (-π * (v.2 : ℝ) ^ 2 * t))
      ≤ ((1 + |(v.1 : ℝ)|) * (1 + |(v.2 : ℝ)|)) * (rexp (-π * (v.1 : ℝ) ^ 2 * t) * rexp (-π * (v.2 : ℝ) ^ 2 * t)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem chi5i_abs (n : ℤ) : |(chi5i n : ℝ)| ≤ 1 := by
  unfold chi5i; split_ifs <;> norm_num

def chi4z (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

def hw (v : ℤ × ℤ) : ℤ := (v.1 + v.2) * chi4z (v.1 + v.2)

def r1e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (-v.2, v.1), fun v => (v.2, -v.1), fun v => by simp, fun v => by simp⟩
def r2e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (-v.1, -v.2), fun v => (-v.1, -v.2), fun v => by simp, fun v => by simp⟩
def r3e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (v.2, -v.1), fun v => (-v.2, v.1), fun v => by simp, fun v => by simp⟩

theorem orbit_weight (x y : ℤ) (h : Normd x y) :
    hw (x, y) + hw (-y, x) + hw (-x, -y) + hw (y, -x) = 4 * x := by
  unfold Normd at h
  unfold hw chi4z
  simp only
  split_ifs <;> omega

theorem hw_bound (v : ℤ × ℤ) : |(hw v : ℝ)| ≤ (|v.1| + |v.2| : ℤ) := by
  unfold hw chi4z
  split_ifs <;> push_cast <;> simp only [mul_one, mul_neg, mul_zero, abs_neg, abs_zero] <;>
    first | positivity | (rw [abs_le]; constructor <;> cases abs_cases (v.1 : ℝ) <;> cases abs_cases (v.2 : ℝ) <;> linarith)

/-- pointwise: each odd point is exactly one rotation of a Normd point -/
theorem orbit_split (g : ℤ × ℤ → ℂ) (v : ℤ × ℤ) :
    (hw v : ℂ) * g v =
      (if Normd v.1 v.2 then (hw v : ℂ) * g v else 0) +
      (if Normd v.2 (-v.1) then (hw v : ℂ) * g v else 0) +
      (if Normd (-v.1) (-v.2) then (hw v : ℂ) * g v else 0) +
      (if Normd (-v.2) v.1 then (hw v : ℂ) * g v else 0) := by
  obtain ⟨a, b⟩ := v
  simp only
  by_cases hp : (a + b) % 2 = 1
  · have e := exists_normalized_rotation a b hp
    have u := normalized_rotation_unique a b
    rcases e with h | h | h | h
    · have n2 : ¬ Normd b (-a) := by unfold Normd at *; omega
      have n3 : ¬ Normd (-a) (-b) := by unfold Normd at *; omega
      have n4 : ¬ Normd (-b) a := by unfold Normd at *; omega
      rw [if_pos h, if_neg n2, if_neg n3, if_neg n4]; ring
    · have n1 : ¬ Normd a b := by unfold Normd at *; omega
      have n2 : ¬ Normd b (-a) := by unfold Normd at *; omega
      have n3 : ¬ Normd (-a) (-b) := by unfold Normd at *; omega
      rw [if_neg n1, if_neg n2, if_neg n3, if_pos h]; ring
    · have n1 : ¬ Normd a b := by unfold Normd at *; omega
      have n2 : ¬ Normd b (-a) := by unfold Normd at *; omega
      have n4 : ¬ Normd (-b) a := by unfold Normd at *; omega
      rw [if_neg n1, if_neg n2, if_pos h, if_neg n4]; ring
    · have n1 : ¬ Normd a b := by unfold Normd at *; omega
      have n3 : ¬ Normd (-a) (-b) := by unfold Normd at *; omega
      have n4 : ¬ Normd (-b) a := by unfold Normd at *; omega
      rw [if_neg n1, if_pos h, if_neg n3, if_neg n4]; ring
  · have : hw (a, b) = 0 := by unfold hw chi4z; rw [if_neg (by simp only; omega), if_neg (by simp only; omega)]; ring
    rw [this]; simp



/-! GAP A piece 14: the orbit identity summed over the whole lattice. -/
theorem piece_summable (g : ℤ × ℤ → ℂ) (hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖))
    (c : ℤ × ℤ → Prop) [DecidablePred c] :
    Summable (fun v : ℤ × ℤ => if c v then (hw v : ℂ) * g v else 0) := by
  refine Summable.of_norm_bounded hS (fun v => ?_)
  split_ifs
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (hw_bound v) (norm_nonneg _)
  · simp only [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)

theorem orbit_tsum (g : ℤ × ℤ → ℂ) (hg : ∀ v : ℤ × ℤ, g (-v.2, v.1) = g v)
    (hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖)) :
    ∑' v : ℤ × ℤ, (hw v : ℂ) * g v = 4 * ∑' v : ℤ × ℤ, (if Normd v.1 v.2 then (v.1 : ℂ) * g v else 0) := by
  have g2 : ∀ v : ℤ × ℤ, g (-v.1, -v.2) = g v := by
    intro v; have := hg (-v.2, v.1); simp only [neg_neg] at this; rw [this, hg]
  have g3 : ∀ v : ℤ × ℤ, g (v.2, -v.1) = g v := by
    intro v; have := g2 (-v.2, v.1); simp only [neg_neg] at this; rw [this, hg]
  have s1 := piece_summable g hS (fun v => Normd v.1 v.2)
  have s2 := piece_summable g hS (fun v => Normd v.2 (-v.1))
  have s3 := piece_summable g hS (fun v => Normd (-v.1) (-v.2))
  have s4 := piece_summable g hS (fun v => Normd (-v.2) v.1)
  rw [tsum_congr (orbit_split g), Summable.tsum_add ((s1.add s2).add s3) s4, Summable.tsum_add (s1.add s2) s3, Summable.tsum_add s1 s2]
  rw [← Equiv.tsum_eq r1e (fun v => if Normd v.2 (-v.1) then (hw v : ℂ) * g v else 0),
      ← Equiv.tsum_eq r2e (fun v => if Normd (-v.1) (-v.2) then (hw v : ℂ) * g v else 0),
      ← Equiv.tsum_eq r3e (fun v => if Normd (-v.2) v.1 then (hw v : ℂ) * g v else 0)]
  simp only [r1e, r2e, r3e, Equiv.coe_fn_mk, neg_neg]
  -- each rotated piece is Σ' [Normd w] hw(rot w) g w
  have q : ∀ (f : ℤ × ℤ → ℤ × ℤ) (hf : ∀ w, g (f w) = g w),
      (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw (f w) : ℂ) * g (f w) else 0) =
      (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw (f w) : ℂ) * g w else 0) := by
    intro f hf; funext w; rw [hf]
  have e2 := q (fun w => (-w.2, w.1)) hg
  have e3 := q (fun w => (-w.1, -w.2)) g2
  have e4 := q (fun w => (w.2, -w.1)) g3
  try simp only at e2 e3 e4
  rw [e2, e3, e4]
  have t1 : Summable (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw w : ℂ) * g w else 0) := s1
  have bnd : ∀ (f : ℤ × ℤ → ℤ × ℤ), (∀ w, |(hw (f w) : ℝ)| ≤ ((|w.1| + |w.2| : ℤ) : ℝ)) →
      Summable (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw (f w) : ℂ) * g w else 0) := by
    intro f hb
    refine Summable.of_norm_bounded hS (fun w => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_intCast]; exact mul_le_mul_of_nonneg_right (hb w) (norm_nonneg _)
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
  have b2 := bnd (fun w => (-w.2, w.1)) (fun w => by
    have := hw_bound (-w.2, w.1); simp only [abs_neg] at this; push_cast at this ⊢; linarith [abs_nonneg (w.1 : ℝ)])
  have b3 := bnd (fun w => (-w.1, -w.2)) (fun w => by
    have := hw_bound (-w.1, -w.2); simp only [abs_neg] at this; push_cast at this ⊢; linarith)
  have b4 := bnd (fun w => (w.2, -w.1)) (fun w => by
    have := hw_bound (w.2, -w.1); simp only [abs_neg] at this; push_cast at this ⊢; linarith [abs_nonneg (w.1 : ℝ)])
  try simp only at b2 b3 b4
  rw [← Summable.tsum_add t1 b2, ← Summable.tsum_add (t1.add b2) b3, ← Summable.tsum_add ((t1.add b2).add b3) b4, ← tsum_mul_left]
  refine tsum_congr (fun w => ?_)
  obtain ⟨x, y⟩ := w
  try simp only
  split_ifs with h
  · have := orbit_weight x y h
    have hc : ((hw (x, y) : ℂ) + (hw (-y, x) : ℂ) + (hw (-x, -y) : ℂ) + (hw (y, -x) : ℂ)) = 4 * (x : ℂ) := by
      exact_mod_cast this
    linear_combination g (x, y) * hc
  · simp



/-! GAP A piece 21: Gk_qseries — Gk x = −40·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}. -/

theorem Ceven_summable {x : ℝ} (hx : 0 < x) : Summable (Ceven x) := by
  refine Summable.of_norm_bounded ((gauss_abs_summable hx).mul_left 10) (fun v => ?_)
  unfold Ceven
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc := chi5i_abs ((v.1 ^ 2 + v.2 ^ 2) / 2)
    have hk : |((10 * v.2 * chi5i ((v.1 ^ 2 + v.2 ^ 2) / 2) * (-1) ^ ((v.2 % 20).toNat / 2) : ℤ) : ℝ)| ≤
        10 * ((|v.1| + |v.2| : ℤ) : ℝ) := by
      push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have h1 := abs_nonneg (v.1 : ℝ)
      have h2 := abs_nonneg (v.2 : ℝ)
      have h3 : |(10 : ℝ)| = 10 := by norm_num
      rw [h3]
      nlinarith [abs_nonneg ((chi5i ((v.1 ^ 2 + v.2 ^ 2) / 2) : ℤ) : ℝ)]
    have he := Real.exp_pos (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x)
    calc _ ≤ 10 * ((|v.1| + |v.2| : ℤ) : ℝ) * rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x) :=
          mul_le_mul_of_nonneg_right hk he.le
      _ = _ := by ring
  · simp only [norm_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.exp_pos _).le)

theorem chi4_same : chi4z = chi4i := by funext n; rfl

theorem hcS_fiber (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), (if Normd b.1.1 b.1.2 then ((b.1.1 : ℤ) : ℂ) else 0) = (hc n : ℂ) := by
  rw [tsum_subtype (latN ⁻¹' {n}) (fun b : ℤ × ℤ => if Normd b.1 b.2 then ((b.1 : ℤ) : ℂ) else 0)]
  rw [tsum_eq_sum (s := hcS n)]
  · rw [hc_def, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mem_hcS] at hb
    have hin : b ∈ latN ⁻¹' {n} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
    rw [Set.indicator_of_mem hin, if_pos hb.2]
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin, if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem normd_group (w : ℕ → ℂ)
    (hs : Summable (fun v : ℤ × ℤ => if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0)) :
    ∑' v : ℤ × ℤ, (if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0) = ∑' n : ℕ, (hc n : ℂ) * w n := by
  have h := hs.hasSum.tsum_fiberwise latN
  have hfib : ∀ n : ℕ, ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)),
      (if Normd b.1.1 b.1.2 then (b.1.1 : ℂ) * w (latN b.1) else 0) = (hc n : ℂ) * w n := by
    intro n
    have : ∀ b : (latN ⁻¹' {n} : Set (ℤ × ℤ)),
        (if Normd b.1.1 b.1.2 then (b.1.1 : ℂ) * w (latN b.1) else 0) =
          (if Normd b.1.1 b.1.2 then ((b.1.1 : ℤ) : ℂ) else 0) * w n := by
      rintro ⟨b, hb⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
      simp only [hb]; split_ifs <;> simp
    rw [tsum_congr this, tsum_mul_right, hcS_fiber]
  simp only [hfib] at h
  exact h.tsum_eq.symm

theorem latN_cast (v : ℤ × ℤ) : ((latN v : ℕ) : ℤ) = v.1 ^ 2 + v.2 ^ 2 := by
  unfold latN; rw [Int.toNat_of_nonneg (by positivity)]

theorem Gk_qseries {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 20 → r2 < 20 → SD r1 r2 = R r1 r2) :
    Gk x = -40 * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) := by
  set w : ℕ → ℂ := fun n => ((chi5i n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) with hw'
  set g : ℤ × ℤ → ℂ := fun v => w (latN v) with hg'
  have hgv : ∀ v : ℤ × ℤ, g v = ((chi5i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℂ) * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) := by
    intro v; simp only [hg', hw']
    rw [latN_cast]
    congr 2
    have : ((latN v : ℕ) : ℝ) = (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 := by exact_mod_cast latN_cast v
    rw [this]; ring
  have hrot : ∀ v : ℤ × ℤ, g (-v.2, v.1) = g v := by
    intro v; rw [hgv, hgv]; simp only [Int.cast_neg, neg_sq]; ring_nf
  have hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖) := by
    refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (gauss_abs_summable (t := 2 * x) (by linarith))
    rw [hgv, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc := chi5i_abs (v.1 ^ 2 + v.2 ^ 2)
    have he := Real.exp_pos (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x)
    have hle : |((chi5i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℝ)| * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) ≤
        rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x)) := by
      rw [show -π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x) = -π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x by ring]
      nlinarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [Gk_eq_odd_tsum hx hSD (Ceven_summable hx), Codd_reindex]
  have hpt : ∀ ab : ℤ × ℤ, Codd x (ab.1 - ab.2, ab.1 + ab.2) = (-10 : ℂ) * ((hw ab : ℂ) * g ab) := by
    intro ab
    rw [Codd_at, hgv]
    unfold hw; rw [chi4_same]
    push_cast; ring
  rw [tsum_congr hpt, tsum_mul_left, orbit_tsum g hrot hS]
  have hs2 : Summable (fun v : ℤ × ℤ => if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0) := by
    refine Summable.of_norm_bounded (hS.mul_left 1) (fun v => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_intCast]
      have : |(v.1 : ℝ)| ≤ ((|v.1| + |v.2| : ℤ) : ℝ) := by push_cast; linarith [abs_nonneg (v.2 : ℝ)]
      simp only [hg'] at *
      nlinarith [norm_nonneg (w (latN v))]
    · simp only [norm_zero]; positivity
  rw [normd_group w hs2]
  simp only [hw']
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext n; push_cast; ring

theorem ζ20_pow_ten : ζ20 ^ 10 = -1 := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 10 / 20 = Real.pi * I by ring, Complex.exp_pi_mul_I]

theorem ζ20_sq_add_one_ne : ζ20 ^ 2 + 1 ≠ 0 := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 2 / 20 = ((Real.pi / 5 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, Complex.zero_im] at him
  have : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

theorem ζ20_phi : ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1 = 0 := by
  have h : (ζ20 ^ 2 + 1) * (ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1) = 0 := by
    have : (ζ20 ^ 2 + 1) * (ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1) = ζ20 ^ 10 + 1 := by ring
    rw [this, ζ20_pow_ten]; ring
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 ζ20_sq_add_one_ne
  · exact h1

set_option maxHeartbeats 0 in
theorem S_all (r1 r2 : ℕ) (h1 : r1 < 20) (h2 : r2 < 20) : SD r1 r2 = R r1 r2 := by
  have hΦ := ζ20_phi
  interval_cases r1 <;> interval_cases r2
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [SD, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ

theorem Gk_qseries_final {x : ℝ} (hx : 0 < x) :
    Gk x = -40 * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) :=
  Gk_qseries hx (fun r1 r2 h1 h2 => S_all r1 r2 h1 h2)



/-! GAP A piece 23: THE E5 KERNEL FUNCTIONAL EQUATION. Fk (the f-side, evenKernel·oddKernel) satisfies
Fk(1/x) = x²·Gk(x) blockwise (cmFEPair FE), and with the F-side q-series (peer: F5_qseries_x at 800x)
Fk(1/x) = −(800x²)·Fk(800x). -/

noncomputable def Fk (x : ℝ) : ℂ :=
  (T.map (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
    oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))).sum

theorem Fk_inv {x : ℝ} (hx : 0 < x) : Fk (1 / x) = ((x ^ (2 : ℝ) : ℝ) : ℂ) * Gk x := by
  unfold Fk Gk
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  have h := (cmFEPair ((((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ)) : UnitAddCircle)
    ((((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ)) : UnitAddCircle)).h_feq x hx
  simp only [cmFEPair, one_mul, smul_eq_mul] at h
  rw [h]; ring

/-- THE KERNEL FE, from the two q-series. -/
theorem Fk_FE (hF : ∀ x : ℝ, 0 < x → Fk (800 * x) = (1 / 20) * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)))
    (hG : ∀ x : ℝ, 0 < x → Gk x = -40 * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)))
    {x : ℝ} (hx : 0 < x) : Fk (1 / x) = -(800 * ((x : ℂ) ^ 2)) * Fk (800 * x) := by
  rw [Fk_inv hx, hG x hx, hF x hx]
  have : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by
    rw [Real.rpow_two]; push_cast; ring
  rw [this]; ring



/-! GAP A piece 24: the f-side block at 800x as a lattice sum over its mod-20 residue class. -/

theorem blk_hasSum (p q : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => ((((20 * mn.2 + q : ℤ) : ℝ) / 20 *
        rexp (-(2 * π * ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) * x)) : ℝ) : ℂ))
      (((evenKernel ((((p : ℤ) : ℝ) / 20 : ℝ)) (800 * x) * oddKernel ((((q : ℤ) : ℝ) / 20 : ℝ)) (800 * x) : ℝ) : ℂ)) := by
  have h := theta_product_hasSum ((((p : ℤ) : ℝ) / 20)) ((((q : ℤ) : ℝ) / 20)) (t := 800 * x) (by positivity)
  have h' := Complex.ofRealCLM.hasSum h
  refine h'.congr_fun ?_
  intro mn
  simp only [Complex.ofRealCLM_apply]
  congr 1
  have e1 : ((mn.2 : ℝ) + ((q : ℤ) : ℝ) / 20) = (((20 * mn.2 + q : ℤ) : ℝ)) / 20 := by push_cast; ring
  have e2 : ((mn.1 : ℝ) + ((p : ℤ) : ℝ) / 20) = (((20 * mn.1 + p : ℤ) : ℝ)) / 20 := by push_cast; ring
  rw [e1, e2]
  rw [show rexp (-(2 * π * ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) * x)) =
      rexp (-π * ((((20 * mn.1 + p : ℤ) : ℝ)) / 20) ^ 2 * (800 * x)) *
        rexp (-π * ((((20 * mn.2 + q : ℤ) : ℝ)) / 20) ^ 2 * (800 * x)) by
    rw [← Real.exp_add]; congr 1; ring]
  ring

/-- the residue-class indicator form -/
theorem blk_class_hasSum (p q : ℕ) (hp : p < 20) (hq : q < 20) {x : ℝ} (hx : 0 < x) :
    HasSum (fun XY : ℤ × ℤ => if XY.1 % 20 = q ∧ XY.2 % 20 = p then
        ((((XY.1 : ℝ) / 20 * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x))) : ℝ) : ℂ) else 0)
      (((evenKernel ((((p : ℤ) : ℝ) / 20 : ℝ)) (800 * x) * oddKernel ((((q : ℤ) : ℝ) / 20 : ℝ)) (800 * x) : ℝ) : ℂ)) := by
  let φ : ℤ × ℤ → ℤ × ℤ := fun mn => (20 * mn.2 + q, 20 * mn.1 + p)
  have hφ : Function.Injective φ := by
    intro a b h; simp only [φ, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  rw [← hφ.hasSum_iff]
  · refine (blk_hasSum p q hx).congr_fun ?_
    intro mn
    simp only [φ, Function.comp]
    rw [if_pos (by constructor <;> omega)]
    try (push_cast; try ring_nf)
  · intro XY hXY
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hXY
    exact ⟨((XY.2 - p) / 20, (XY.1 - q) / 20), by simp only [φ]; exact Prod.ext (by omega) (by omega)⟩

def chi5n (n : ℕ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

theorem T_residue : ∀ r1 < 20, ∀ r2 < 20,
    (T.map (fun t => if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0)).sum =
      (if r1 % 2 = 1 ∧ r2 % 2 = 0 ∧ (r1 + r2) % 4 = 1 then chi5n (r1 ^ 2 + r2 ^ 2) else 0) := by
  decide



/-! GAP A piece 26: the f-side q-series Fk(800x) = (1/20)·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}. -/

theorem T_bounds : ∀ t ∈ T, t.2.1 < 20 ∧ t.2.2 < 20 := by decide

theorem chi5_sq_congr (X Y : ℤ) :
    chi5i (X ^ 2 + Y ^ 2) = chi5n ((X % 20).toNat ^ 2 + (Y % 20).toNat ^ 2) := by
  have ha : 0 ≤ X % 20 := Int.emod_nonneg X (by norm_num)
  have hb : 0 ≤ Y % 20 := Int.emod_nonneg Y (by norm_num)
  have hX : X = 20 * (X / 20) + X % 20 := by omega
  have hY : Y = 20 * (Y / 20) + Y % 20 := by omega
  set a := X % 20
  set b := Y % 20
  set q := X / 20
  set q' := Y / 20
  have hsq : X ^ 2 + Y ^ 2 = (a ^ 2 + b ^ 2) + 5 * (8 * (q * a + q' * b) + 80 * (q ^ 2 + q' ^ 2)) := by
    rw [hX, hY]; ring
  unfold chi5i chi5n
  have hcast : (((a.toNat ^ 2 + b.toNat ^ 2 : ℕ)) : ℤ) = a ^ 2 + b ^ 2 := by
    push_cast [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; rfl
  have h5 : (X ^ 2 + Y ^ 2) % 5 = (((a.toNat ^ 2 + b.toNat ^ 2 : ℕ) % 5 : ℕ) : ℤ) := by
    rw [hsq, Int.natCast_mod, hcast]; omega
  rw [h5]
  generalize ((a.toNat ^ 2 + b.toNat ^ 2) % 5) = k
  have : k % 5 = k ∨ True := Or.inr trivial
  split_ifs <;> first | rfl | omega

theorem Fterm_eq (X Y : ℤ) (v : ℂ) :
    (T.map (fun t => (t.1 : ℂ) * (if X % 20 = ((t.2.2 : ℕ) : ℤ) ∧ Y % 20 = ((t.2.1 : ℕ) : ℤ) then v else 0))).sum =
      if Normd X Y then ((chi5i (X ^ 2 + Y ^ 2) : ℤ) : ℂ) * v else 0 := by
  have ha : 0 ≤ X % 20 := Int.emod_nonneg X (by norm_num)
  have hb : 0 ≤ Y % 20 := Int.emod_nonneg Y (by norm_num)
  set r1 := (X % 20).toNat with hr1
  set r2 := (Y % 20).toNat with hr2
  have e1 : X % 20 = (r1 : ℤ) := by rw [hr1, Int.toNat_of_nonneg ha]
  have e2 : Y % 20 = (r2 : ℤ) := by rw [hr2, Int.toNat_of_nonneg hb]
  have key := T_residue r1 (by omega) r2 (by omega)
  have hmap : (T.map (fun t => (t.1 : ℂ) * (if X % 20 = ((t.2.2 : ℕ) : ℤ) ∧ Y % 20 = ((t.2.1 : ℕ) : ℤ) then v else 0))) =
      T.map (fun t => (((if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0 : ℤ)) : ℂ) * v) := by
    apply List.map_congr_left
    intro t _
    rw [e1, e2]
    by_cases h : r1 = t.2.2 ∧ r2 = t.2.1
    · rw [if_pos (by exact_mod_cast h), if_pos h]
    · rw [if_neg (by intro h'; exact h ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩), if_neg h]; simp
  rw [hmap, List.sum_map_mul_right]
  have hcast : (T.map (fun t => (((if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0 : ℤ)) : ℂ))).sum =
      (((T.map (fun t => if r1 = t.2.2 ∧ r2 = t.2.1 then t.1 else 0)).sum : ℤ) : ℂ) := by
    rw [Int.cast_list_sum, List.map_map]; rfl
  rw [hcast, key, chi5_sq_congr]
  have hN : Normd X Y ↔ (r1 % 2 = 1 ∧ r2 % 2 = 0 ∧ (r1 + r2) % 4 = 1) := by
    unfold Normd; omega
  by_cases h : Normd X Y
  · rw [if_pos (hN.1 h), if_pos h]
  · rw [if_neg (fun h' => h (hN.2 h')), if_neg h]; simp



/-! GAP A piece 27: Fk(800x) = (1/20)·Σ' n, χ₅(n)·hc(n)·e^{−2πnx}, and THE KERNEL FE, unconditional. -/

theorem Fk_qseries {x : ℝ} (hx : 0 < x) :
    Fk (800 * x) = (1 / 20) * ∑' n : ℕ, ((chi5i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) := by
  set v : ℤ × ℤ → ℂ := fun XY => ((((XY.1 : ℝ) / 20 * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x))) : ℝ) : ℂ)
    with hv
  have H := hasSum_list_map T
    (fun t (XY : ℤ × ℤ) => (t.1 : ℂ) * (if XY.1 % 20 = ((t.2.2 : ℕ) : ℤ) ∧ XY.2 % 20 = ((t.2.1 : ℕ) : ℤ) then v XY else 0))
    (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) (800 * x) *
      oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) (800 * x) : ℝ) : ℂ))
    (fun t ht => (blk_class_hasSum t.2.1 t.2.2 (T_bounds t ht).1 (T_bounds t ht).2 hx).mul_left (t.1 : ℂ))
  have H2 : HasSum (fun XY : ℤ × ℤ => if Normd XY.1 XY.2 then (XY.1 : ℂ) * ((chi5i (XY.1 ^ 2 + XY.2 ^ 2) : ℤ) : ℂ) *
      (((1 / 20 : ℝ) * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x)) : ℝ) : ℂ) else 0) (Fk (800 * x)) := by
    refine H.congr_fun ?_
    intro XY
    rw [Fterm_eq]
    split_ifs
    · simp only [hv]; push_cast; ring
    · rfl
  set w : ℕ → ℂ := fun n => ((chi5i n : ℤ) : ℂ) * (((1 / 20 : ℝ) * rexp (-(2 * π * n * x)) : ℝ) : ℂ) with hw
  have hpt : ∀ XY : ℤ × ℤ, (if Normd XY.1 XY.2 then (XY.1 : ℂ) * ((chi5i (XY.1 ^ 2 + XY.2 ^ 2) : ℤ) : ℂ) *
      (((1 / 20 : ℝ) * rexp (-(2 * π * ((XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2) * x)) : ℝ) : ℂ) else 0) =
      (if Normd XY.1 XY.2 then (XY.1 : ℂ) * w (latN XY) else 0) := by
    intro XY
    split_ifs
    · simp only [hw]
      rw [latN_cast]
      have : ((latN XY : ℕ) : ℝ) = (XY.1 : ℝ) ^ 2 + (XY.2 : ℝ) ^ 2 := by exact_mod_cast latN_cast XY
      rw [this]; ring
    · rfl
  have H3 := H2.congr_fun (fun XY => (hpt XY).symm)
  rw [← H3.tsum_eq, normd_group w H3.summable]
  simp only [hw]
  rw [← tsum_mul_left]
  congr 1; funext n; push_cast; ring

/-- THE E5 KERNEL FUNCTIONAL EQUATION (ε = −1, level 800), sorry-free. -/
theorem E5_kernel_FE {x : ℝ} (hx : 0 < x) : Fk (1 / x) = -(800 * ((x : ℂ) ^ 2)) * Fk (800 * x) :=
  Fk_FE (fun y hy => Fk_qseries hy) (fun y hy => Gk_qseries_final hy) hx



/-! THE E5 CLOSE: seam the T-list kernel Fk to the peer's S5 block sum Fr5, transport E5_kernel_FE,
feed E5_weakBSD_of_FE. -/

def NormdR (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1
instance (x y : ℤ) : Decidable (NormdR x y) := by unfold NormdR; infer_instance
def chi5ZR (n : ℤ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1
def W5R (r q : ℤ) : ℤ := if NormdR r q then chi5ZR (r ^ 2 + q ^ 2) else 0
noncomputable def S5R : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 20).filter (fun i => NormdR i.1 i.2)

theorem T_weights : ∀ t ∈ T, t.1 = W5R (t.2.2 : ℤ) (t.2.1 : ℤ) := by decide
theorem T_set : S5R = (T.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).toFinset := by decide
theorem T_nodup : (T.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).Nodup := by decide

theorem T_S5_seam (g : ℤ → ℤ → ℂ) :
    (T.map (fun t => (t.1 : ℂ) * g (t.2.2 : ℤ) (t.2.1 : ℤ))).sum = ∑ i ∈ S5R, (W5R i.1 i.2 : ℂ) * g i.1 i.2 := by
  rw [T_set, List.sum_toFinset _ T_nodup, List.map_map]
  congr 1

theorem S5R_eq : S5R = E5L.S5 := by
  ext i; simp [S5R, E5L.S5, NormdR, Normd]

theorem chi5ZR_eq (n : ℤ) : chi5ZR n = E5L.chi5Z n := by
  unfold chi5ZR E5L.chi5Z
  split_ifs <;> omega

theorem W5R_eq (r q : ℤ) : W5R r q = E5L.W5 r q := by
  unfold W5R E5L.W5
  have : NormdR r q ↔ Normd r q := Iff.rfl
  by_cases h : Normd r q
  · rw [if_pos (this.2 h), if_pos h, chi5ZR_eq]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

theorem Fk_eq_Fr5 (x : ℝ) : Fk x = ((Fr5 x : ℝ) : ℂ) := by
  have h := T_S5_seam (fun r q => ((evenKernel (((q : ℝ) / 20 : ℝ) : UnitAddCircle) x *
    oddKernel (((r : ℝ) / 20 : ℝ) : UnitAddCircle) x : ℝ) : ℂ))
  unfold Fk
  have e : (T.map (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
      oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))) =
      (T.map (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle) x *
        oddKernel ((((t.2.2 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle) x : ℝ) : ℂ))) := rfl
  rw [e, h, S5R_eq]
  unfold Fr5
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [W5R_eq]
  push_cast
  ring

theorem Fr5_FE (x : ℝ) (hx : 0 < x) :
    Fr5 (1 / x) = -(800 * x ^ 2) * Fr5 (800 * x) := by
  have h := E5_kernel_FE hx
  rw [Fk_eq_Fr5, Fk_eq_Fr5] at h
  have h' : ((Fr5 (1 / x) : ℝ) : ℂ) = ((-(800 * x ^ 2) * Fr5 (800 * x) : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  exact Complex.ofReal_injective h'

/-- WEAK BSD FOR y² = x³ − 25x (rank 1): no hypotheses. -/
theorem E5_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E5Q.toAffine :=
  E5_weakBSD_of_FE Fr5_FE

#print axioms E5_weakBSD

end FinBase


open IsDedekindDomain WithZero IsDiscreteValuationRing

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace E13T

section E13part
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

def E13Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -169, 0⟩

theorem E13Q_Δ : E13Q.Δ = 308915776 := by
  simp [E13Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance E13_isIntegral (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (E13Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -169, 0⟩, by
    ext <;> simp [E13Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;>
      first | rfl | norm_cast | (push_cast; rfl) | simp⟩⟩

theorem E13_good_at (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (h13 : ((13 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((E13Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hD : ((308915776 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((13 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases v.isPrime.mem_or_mem this with h' | h'
    · exact h2 (v.isPrime.mem_of_pow_mem 6 h')
    · exact h13 (v.isPrime.mem_of_pow_mem 6 h')
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (E13Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E13Q_Δ, map_ofNat]
    have := dvr_val_unit v hD
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

theorem E13_LFunction_rec (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h13 : p ≠ 13) (k : ℕ) :
    E13Q.LFunction (p ^ (k + 2)) =
      E13Q.LFunction p * E13Q.LFunction (p ^ (k + 1)) - (p : ℤ) * E13Q.LFunction (p ^ k) := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have := WeierstrassCurve.LFunction_rec_of_good E13Q v
    (E13_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 13 (by norm_num) (Ne.symm h13))) k
  simpa only [hpv] using this
end E13part

section E13two
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem E13Q_c₄ : E13Q.c₄ = 8112 := by
  simp [E13Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem E13_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E13Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E13Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (2 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h2 := dvr_val_two v hv
  have h13 := hu 4826809 (by decide)
  have h713 := hu 507 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E13Q_Δ, E13Q_c₄, map_ofNat]
  constructor
  · rw [show (308915776 : v.adicCompletion ℚ) = 2 ^ 6 * ((4826809 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h13, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (8112 : v.adicCompletion ℚ) = 2 ^ 4 * ((507 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h713, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem E13_localEulerFactor_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (k : ℕ) (hk : 1 ≤ k) :
    (E13Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_hasGoodReduction_minimal _ _ (E13_vals_at_two v hv).1)
    (not_hasMultiplicativeReduction_minimal _ _ (E13_vals_at_two v hv).1 (E13_vals_at_two v hv).2)
    (fun h => not_hasMultiplicativeReduction_minimal _ _ (E13_vals_at_two v hv).1 (E13_vals_at_two v hv).2
      h.toHasMultiplicativeReduction)
    (by rw [card_residueField_adicCompletionIntegers_rat]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

theorem E13_LFunction_two_pow (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    E13Q.LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := E13_localEulerFactor_two v hv k hk
    rwa [hcard v, hp2] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E13Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))

theorem E13_LFunction_ppow_two (k : ℕ) (hk : 1 ≤ k) : E13Q.LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact E13_LFunction_two_pow v hv hp2 k hk
end E13two

section E13thirteen
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
theorem E13_vals_at_thirteen (hv : v.asIdeal = Ideal.span {((13 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (h13 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 13 = exp (-1 : ℤ)) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E13Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E13Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (13 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h64 := hu 64 (by decide)
  have h48 := hu 48 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E13Q_Δ, E13Q_c₄, map_ofNat]
  constructor
  · rw [show (308915776 : v.adicCompletion ℚ) = 13 ^ 6 * ((64 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h13, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (8112 : v.adicCompletion ℚ) = 13 ^ 2 * ((48 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h13, h48, mul_one, ← WithZero.exp_nsmul]; norm_num
end E13thirteen

instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

noncomputable def χ13 : ℕ →* ℤ :=
  (quadraticChar (ZMod 13)).toMonoidHom.comp (Nat.castRingHom (ZMod 13)).toMonoidHom

theorem χ13_sq (p : ℕ) (h13 : p ≠ 13) (hp : p.Prime) : χ13 p * χ13 p = 1 := by
  have hne : ((p : ℕ) : ZMod 13) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact h13 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h).symm
  change quadraticChar (ZMod 13) (p : ZMod 13) * quadraticChar (ZMod 13) (p : ZMod 13) = 1
  rw [← sq]; exact quadraticChar_sq_one hne


section E13thirteenB
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_thirteen (hv : v.asIdeal = Ideal.span {((13 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 13 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 13) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((13 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((13 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((13 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((13 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

theorem E13_LFunction_thirteen_pow (hv : v.asIdeal = Ideal.span {((13 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp13 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 13) (k : ℕ) (hk : 1 ≤ k) :
    E13Q.LFunction (13 ^ k) = 0 := by
  have hvals := E13_vals_at_thirteen v hv (dvr_val_thirteen v hv)
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : (E13Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  have h13p : Nat.Prime 13 := by norm_num
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 h13p v ?ht k]
  · rwa [hcard v, hp13] at hloc
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E13Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) (by norm_num : 1 < 13)
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 13 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp h13p).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp13.symm)))

theorem E13_LFunction_ppow_thirteen (k : ℕ) (hk : 1 ≤ k) : E13Q.LFunction (13 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
    (⟨13, by norm_num⟩ : Nat.Primes)
  have hp13 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 13 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((13 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp13]; rfl
  exact E13_LFunction_thirteen_pow v hv hp13 k hk
end E13thirteenB

/-- W2(b) BAD PRIMES, sorry-free: the twist at 2 and 13 for every power. -/
theorem E13_bad_twist_full (p k : ℕ) (hp : p.Prime) (hbad : ¬ (p ≠ 2 ∧ p ≠ 13)) :
    E13Q.LFunction (p ^ k) = χ13 p ^ k * E32Q.LFunction (p ^ k) := by
  have hp169 : p = 2 ∨ p = 13 := by tauto
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(WeierstrassCurve.LFunction_isMultiplicative E13Q).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one]
  · rcases hp169 with rfl | rfl
    · rw [E13_LFunction_ppow_two k hk, E32_LFunction_ppow_zero k hk, mul_zero]
    · have h13 : χ13 13 = 0 := by
        change quadraticChar (ZMod 13) ((13 : ℕ) : ZMod 13) = 0
        rw [show ((13 : ℕ) : ZMod 13) = 0 by decide]
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [E13_LFunction_ppow_thirteen k hk, h13, zero_pow (by omega), zero_mul]

/- /solve#2 step 10: E_13's a_p as Mathlib's point count, every p ∤ 10. With E32_ap_formula, E13_ap_twist reduces
to the count identity #Ẽ₅(F_p) - p - 1 = χ₅(p)·(#Ẽ₁(F_p) - p - 1) on the minimal reductions. -/
theorem E13_ap_formula (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h13 : p ≠ 13) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E13Q.LFunction p = (p : ℤ) + 1 -
      Nat.card (((E13Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E13Q v
    (E13_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 13 (by norm_num) (Ne.symm h13)))
  rw [hpv] at h
  exact h


theorem chi13_reciprocity (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp13 : p ≠ 13) :
    quadraticChar (ZMod p) (13 : ZMod p) = χ13 p := by
  have h := legendreSym.quadratic_reciprocity_one_mod_four (p := 13) (q := p) (by norm_num) hp2
  unfold legendreSym at h
  change quadraticChar (ZMod p) (13 : ZMod p) = quadraticChar (ZMod 13) ((p : ℕ) : ZMod 13)
  have e1 : (((13 : ℕ) : ℤ) : ZMod p) = (13 : ZMod p) := by push_cast; rfl
  have e2 : (((p : ℕ) : ℤ) : ZMod 13) = ((p : ℕ) : ZMod 13) := by push_cast; rfl
  rw [e1, e2] at h
  exact h

section E13redAll
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem E13_red_count_all (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp13 : p ≠ 13) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E13Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(13 : ZMod p) ^ 2) * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2n := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h13n := hnot 13 (by norm_num) (Ne.symm hp13)
  have hgood := E13_good_at w h2n h13n
  have hD : ((308915776 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((13 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ w.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem this with h' | h'
    · exact h2n (w.isPrime.mem_of_pow_mem 6 h')
    · exact h13n (w.isPrime.mem_of_pow_mem 6 h')
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, ((-169 : ℤ) : R), 0⟩
  have hEq : W'.baseChange K = E13Q.baseChange K := by
    ext <;> simp only [W', E13Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;> simp
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, ((-169 : ℤ) : ZMod p), 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp only [W', E, WeierstrassCurve.map, map_zero, map_intCast]
  have hDp : (308915776 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 ^ 6 * 13 ^ 6 : ℕ) : ZMod p) = 0 := by push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.Prime.dvd_mul hpF.out).1 this with h' | h'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow h'))
    · exact hp13 ((Nat.prime_dvd_prime_iff_eq hpF.out (by norm_num)).1 (hpF.out.dvd_of_dvd_pow h'))
  have hEΔ : E.Δ = 308915776 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit hDp)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact hDp this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E13Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E13Q_Δ, map_ofNat]
    simpa using dvr_val_unit w hD
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w h2n
  have hc1 : (W'.baseChange K).a₁ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc2 : (W'.baseChange K).a₂ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc3 : (W'.baseChange K).a₃ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hc6 : (W'.baseChange K).a₆ = 0 := by simp [W', WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have J := card_point_minimal_reduction_A4 R W' hc1 hc2 hc3 hc6 hW hv2
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E13Q.baseChange K).minimal R).reduction R).toAffine.Point =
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
  constructor <;> intro h <;> linear_combination h
end E13redAll

#print axioms E13_red_count_all

/- /solve#2 step 15: W2(b) CLOSE - E_13 = 32a ⊗ χ₅ on every L-coefficient, no sorry in the chain. -/
section W2bFinal
open Finset

theorem E13_count_twist_final (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp13 : p ≠ 13) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card (((E13Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ13 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  haveI hpF : Fact p.Prime := ⟨hp⟩
  intro v
  have h13 := E13_red_count_all p hp2 hp13
  have h1 := E32_red_count_odd p hp2
  simp only at h13 h1
  rw [h13, h1]
  have h13ne : (13 : ZMod p) ≠ 0 := by
    intro h
    have : ((13 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp13 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)
  have ht := affine_count_twist p hp2 (13 : ZMod p) h13ne
  rw [← chi13_reciprocity p hp2 hp13]
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  rw [hfil]
  push_cast
  linear_combination -ht

theorem E13_ap_twist_final (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h13 : p ≠ 13) :
    E13Q.LFunction p = χ13 p * E32Q.LFunction p := by
  rw [E13_ap_formula p hp h2 h13, E32_ap_formula p hp h2]
  exact E13_count_twist_final p hp h2 h13

/-- **W2(b) CLOSED**: every Dirichlet coefficient of L(E₅) is χ₅ times that of L(32a). -/
theorem E13_coeff_match_final (n : ℕ) (hn : n ≠ 0) : E13Q.LFunction n = χ13 n * E32Q.LFunction n :=
  LFunction_twist E13Q E32Q χ13 (fun p => p ≠ 2 ∧ p ≠ 13) (fun p => (p : ℤ))
    (fun p hp hg => χ13_sq p hg.2 hp)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => E13_LFunction_rec p hp hg.1 hg.2 k)
    (fun p hp hg => E13_ap_twist_final p hp hg.1 hg.2)
    (fun p k hp hb => E13_bad_twist_full p k hp hb) n hn
end W2bFinal

theorem χ13_val (n : ℕ) : χ13 n = quadraticChar (ZMod 13) (n : ZMod 13) := rfl

theorem quadChar13_tri (a : ZMod 13) :
    quadraticChar (ZMod 13) a = 0 ∨ quadraticChar (ZMod 13) a = 1 ∨ quadraticChar (ZMod 13) a = -1 := by
  by_cases h : a = 0
  · left; rw [h, quadraticChar_zero]
  · right; exact quadraticChar_dichotomy h

/-- E_13 COEFFICIENT BOUND: |a_n(E_13)| ≤ n². -/
theorem E13_abs_le_sq (n : ℕ) : |E13Q.LFunction n| ≤ (n : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [E13_coeff_match_final n hn.ne', abs_mul]
  have hχ : |χ13 n| ≤ 1 := by
    rw [χ13_val]
    rcases quadChar13_tri (n : ZMod 13) with h | h | h <;> simp [h]
  have := E32_abs_le_sq n
  calc |χ13 n| * |E32Q.LFunction n| ≤ 1 * |E32Q.LFunction n| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (n : ℤ) ^ 2 := by linarith


end E13T




open IsDedekindDomain WithZero IsDiscreteValuationRing

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 200000

open E13T

namespace E13L
open HurwitzZeta Filter Asymptotics

/-- χ20 = Kronecker symbol (52/·) = (3/·) on odd n, as a function of n mod 52. -/
def chi13Z (n : ℤ) : ℤ :=
  if n % 13 = 0 then 0 else if n % 13 = 1 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 12 then 1 else -1

def chi13 (n : ℕ) : ℤ := chi13Z (n : ℤ)

lemma chi13Z_add20 (a k : ℤ) : chi13Z (a + 52 * k) = chi13Z a := by
  unfold chi13Z; rw [show a + 52 * k = a + 13 * (4 * k) by ring, Int.add_mul_emod_self_left]

/-- block weight: residue class (r, q) of (x mod 52, y mod 52). -/
def W13 (r q : ℤ) : ℤ := if Normd r q then chi13Z (r ^ 2 + q ^ 2) else 0

/-- the twisted coefficient c13 n = χ20(n) · c32(n). -/
def c13 (n : ℕ) : ℤ := chi13 n * hc n

/-- the twisted lattice summand. -/
noncomputable def lat13 (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then ((chi13Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℂ) /
    (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) ^ s else 0

lemma c13_zero : c13 0 = 0 := by simp [c13, chi13, chi13Z]

theorem c13_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), lat13 s b = LSeries.term (fun m => (c13 m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (lat13 s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (lat13 s) b
        = ∑ b ∈ hcS n, ((chi13Z (n : ℤ) * b.1 : ℤ) : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold lat13
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c13 n : ℤ) : ℂ) = ∑ b ∈ hcS n, ((chi13Z (n : ℤ) * b.1 : ℤ) : ℂ) := by
      rw [c13, chi13, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c13_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold lat13
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c13_eq {s : ℂ} (hs : Summable (lat13 s)) :
    LSeries (fun m => (c13 m : ℂ)) s = ∑' ab, lat13 s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [c13_fiber_tsum] at h
  exact h.tsum_eq

/-! ### one scaled block, generic in the residue class (r, q), r odd -/

theorem blk_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r q : ℤ) :
    Summable fun mn : ℤ × ℤ => |((52 * mn.2 + r : ℤ) : ℝ)| /
      ((((52 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((52 * mn.1 + q : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![52 * mn.2 + r, 52 * mn.1 + q]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem blk_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 52 : ℝ) : ℂ) / ((Real.pi * (2704 * (y / 52) ^ 2 + 2704 * (x / 52) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 52 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (2704 * (y / 52) ^ 2 + 2704 * (x / 52) ^ 2) = Real.pi * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma blk_norm_term (m n r q : ℤ) (hr : r % 2 = 1) {σ : ℝ} :
    ‖(((n : ℝ) + (r : ℝ) / 52 : ℝ) : ℂ)‖ /
        (Real.pi * (2704 * ((m : ℝ) + (q : ℝ) / 52) ^ 2 + 2704 * ((n : ℝ) + (r : ℝ) / 52) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 52 *
        (|((52 * n + r : ℤ) : ℝ)| / ((((52 * n + r : ℤ) : ℝ)) ^ 2 + (((52 * m + q : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((52 * n + r : ℤ) : ℝ)) ^ 2 + (((52 * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (2704 * ((m : ℝ) + (q : ℝ) / 52) ^ 2 + 2704 * ((n : ℝ) + (r : ℝ) / 52) ^ 2) =
      Real.pi * ((((52 * n + r : ℤ) : ℝ)) ^ 2 + (((52 * m + q : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + (r : ℝ) / 52 : ℝ) : ℂ)‖ = |((52 * n + r : ℤ) : ℝ)| / 52 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + (r : ℝ) / 52 = (52 * n + r) / 52 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((52 * n + r : ℤ) : ℝ)) ^ 2 + (((52 * m + q : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((52 * n + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (52 * n + r : ℤ) ≠ 0 by omega)
    have : 0 < (((52 * n + r : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((52 * m + q : ℤ) : ℝ))]
  · have h2 : ((((52 * n + r : ℤ) : ℝ)) ^ 2 + (((52 * m + q : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

/-- the block kernel: evenKernel in y (shift q/52), oddKernel in x (shift r/52), both scaled by 2704. -/
noncomputable def blkK (r q : ℤ) (t : ℝ) : ℂ :=
  ((evenKernel ((((q : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t) *
    oddKernel ((((r : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t) : ℝ) : ℂ)

theorem blk_mellin (r q : ℤ) (hr : r % 2 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 52 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((52 * mn.2 + r : ℤ) : ℝ) : ℂ) /
          (((((52 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((52 * mn.1 + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (blkK r q) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (r : ℝ) / 52 : ℝ) : ℂ)‖ /
      (Real.pi * (2704 * ((mn.1 : ℝ) + (q : ℝ) / 52) ^ 2 + 2704 * ((mn.2 : ℝ) + (r : ℝ) / 52) ^ 2)) ^ s.re := by
    have := ((blk_summable hs r q).mul_left (Real.pi ^ (-s.re) / 52))
    refine this.congr fun mn => ?_
    rw [blk_norm_term _ _ _ _ hr]
  have h := theta_product_mellinS ((q : ℝ) / 52) ((r : ℝ) / 52) 2704 2704 (by norm_num) (by norm_num)
    (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((52 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((52 * mn.1 + q : ℤ) : ℝ)) ^ 2 := by
    have : ((52 * mn.2 + r : ℤ) : ℝ) ≠ 0 := by
      have : (52 * mn.2 + r : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := blk_term_scale (((52 * mn.2 + r : ℤ) : ℝ)) (((52 * mn.1 + q : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (r : ℝ) / 52) = ((52 * mn.2 + r : ℤ) : ℝ) / 52 := by push_cast; ring
  have e2 : Real.pi * (2704 * ((mn.1 : ℝ) + (q : ℝ) / 52) ^ 2 + 2704 * (((52 * mn.2 + r : ℤ) : ℝ) / 52) ^ 2) =
      Real.pi * (2704 * (((52 * mn.1 + q : ℤ) : ℝ) / 52) ^ 2 + 2704 * (((52 * mn.2 + r : ℤ) : ℝ) / 52) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! ### the residue-class split -/

/-- the 338 residue classes (x mod 52, y mod 52) carrying Normd (two of them have weight 0). -/
def S13 : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 52 ×ˢ Finset.Ico (0 : ℤ) 52).filter (fun i => Normd i.1 i.2)

lemma mem_S13 {i : ℤ × ℤ} : i ∈ S13 ↔ (0 ≤ i.1 ∧ i.1 < 52) ∧ (0 ≤ i.2 ∧ i.2 < 52) ∧ Normd i.1 i.2 := by
  unfold S13
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, and_assoc]

noncomputable def blkF (s : ℂ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℂ :=
  if (ab.1 % 52, ab.2 % 52) = i then lat13 s ab else 0

theorem lat13_eq_sum (s : ℂ) (ab : ℤ × ℤ) : lat13 s ab = ∑ i ∈ S13, blkF s i ab := by
  unfold blkF
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold lat13
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S13]
    unfold Normd at *
    simp only
    omega

lemma lat13_block (s : ℂ) (r q : ℤ) (hr : 0 ≤ r ∧ r < 52) (hq : 0 ≤ q ∧ q < 52) (m n : ℤ) :
    lat13 s (52 * n + r, 52 * m + q) = (W13 r q : ℂ) *
      ((((52 * n + r : ℤ) : ℝ) : ℂ) /
        (((((52 * n + r : ℤ) : ℝ)) ^ 2 + (((52 * m + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s) := by
  have hN : Normd (52 * n + r) (52 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi13Z ((52 * n + r) ^ 2 + (52 * m + q) ^ 2) = chi13Z (r ^ 2 + q ^ 2) := by
    rw [show (52 * n + r) ^ 2 + (52 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 52 * (52 * n ^ 2 + 2 * n * r + 52 * m ^ 2 + 2 * m * q) by ring, chi13Z_add20]
  unfold lat13 W13
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

theorem blkF_hasSum {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ) (hi : i ∈ S13) :
    HasSum (blkF s i) ((W13 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 52 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S13] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  have hr2 : r % 2 = 1 := hN.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 52 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / 52 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (52 * mn.2 + r, 52 * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hoff : ∀ ab ∉ Set.range e, blkF s (r, q) ab = 0 := by
    intro ab hab
    unfold blkF
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / 52, ab.1 / 52), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := ((blk_mellin r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / 52 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (W13 r q : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkF s (r, q) (52 * mn.2 + r, 52 * mn.1 + q) = _
  unfold blkF
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), lat13_block s r q hr hq mn.1 mn.2]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]

theorem lat13_hasSum {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (lat13 s) (∑ i ∈ S13, (W13 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 52 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => blkF_hasSum hs i hi)
  rw [show lat13 s = fun ab => _ from funext (fun ab => lat13_eq_sum s ab)]
  exact h

/-! ### the completed L-function: 338 weighted scaled CM pairs (blockLambda), times an entire normalizer -/

noncomputable def Lam13 (s : ℂ) : ℂ :=
  blockLambda S13 (fun i => (W13 i.1 i.2 : ℂ)) (fun i => ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle)) 2704 2704 (by norm_num) (by norm_num) s

theorem Lam13_differentiable : Differentiable ℂ Lam13 :=
  blockLambda_differentiable _ _ _ _ _ _ _ _

theorem Lam13_eq (s : ℂ) : Lam13 s = ∑ i ∈ S13, (W13 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s := by
  unfold Lam13 blockLambda
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

noncomputable def G13 (s : ℂ) : ℂ := 52 * Gnorm (Complex.log ((Real.pi : ℝ) : ℂ)) s

theorem G13_differentiable : Differentiable ℂ G13 :=
  (differentiable_const _).mul (Gnorm_differentiable _)

theorem E13_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    Lam13 s * G13 s = LSeries (fun n => (c13 n : ℂ)) s := by
  have H := lat13_hasSum hs
  rw [lseries_c13_eq H.summable, H.tsum_eq, Lam13_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  unfold G13 Gnorm
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

/-- THE ANALYTIC MATCH (no arithmetic input): an entire function equal to the χ20-twisted 32a Dirichlet
    series on Re s > 3/2. -/
theorem E13_analytic : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((chi13 n * hc n : ℤ) : ℂ)) s :=
  ⟨fun s => Lam13 s * G13 s, Lam13_differentiable.mul G13_differentiable, fun s hs => E13_hB hs⟩


/-! ### the q-series: heat-kernel side of the same 338 blocks -/

noncomputable def latq (t : ℝ) (ab : ℤ × ℤ) : ℝ :=
  if Normd ab.1 ab.2 then ((chi13Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℝ) *
    Real.exp (-(Real.pi * (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℝ) * t)) else 0

theorem q13_fiber (t : ℝ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), latq t b = (c13 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  rw [tsum_subtype (latN ⁻¹' {n}) (latq t)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (latq t) b
        = ∑ b ∈ hcS n, ((chi13Z (n : ℤ) * b.1 : ℤ) : ℝ) * Real.exp (-(Real.pi * n * t)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_mul]
    have hc' : ((c13 n : ℤ) : ℝ) = ∑ b ∈ hcS n, ((chi13Z (n : ℤ) * b.1 : ℤ) : ℝ) := by
      rw [c13, chi13, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latq
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

lemma latq_block (t : ℝ) (r q : ℤ) (m n : ℤ) :
    latq t (52 * n + r, 52 * m + q) = (W13 r q : ℝ) * (((52 * n + r : ℤ) : ℝ) *
      Real.exp (-(Real.pi * ((((52 * n + r : ℤ) : ℝ)) ^ 2 + (((52 * m + q : ℤ) : ℝ)) ^ 2) * t))) := by
  have hN : Normd (52 * n + r) (52 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi13Z ((52 * n + r) ^ 2 + (52 * m + q) ^ 2) = chi13Z (r ^ 2 + q ^ 2) := by
    rw [show (52 * n + r) ^ 2 + (52 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 52 * (52 * n ^ 2 + 2 * n * r + 52 * m ^ 2 + 2 * m * q) by ring, chi13Z_add20]
  unfold latq W13
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

noncomputable def blkQ (t : ℝ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℝ :=
  if (ab.1 % 52, ab.2 % 52) = i then latq t ab else 0

theorem latq_eq_sum (t : ℝ) (ab : ℤ × ℤ) : latq t ab = ∑ i ∈ S13, blkQ t i ab := by
  unfold blkQ
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold latq
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S13]
    unfold Normd at *
    simp only
    omega

theorem blkQ_hasSum {t : ℝ} (ht : 0 < t) (i : ℤ × ℤ) (hi : i ∈ S13) :
    HasSum (blkQ t i) (52 * ((W13 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t) *
        oddKernel ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S13] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (52 * mn.2 + r, 52 * mn.1 + q)
  have he : Function.Injective e := by
    intro x y h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have hoff : ∀ ab ∉ Set.range e, blkQ t (r, q) ab = 0 := by
    intro ab hab
    unfold blkQ
    rw [if_neg]
    intro hrq
    apply hab
    simp only [Prod.mk.injEq] at hrq
    refine ⟨(ab.2 / 52, ab.1 / 52), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := (theta_product_hasSumS ((q : ℝ) / 52) ((r : ℝ) / 52) 2704 2704 (by norm_num) (by norm_num) ht).mul_left
    (52 * (W13 r q : ℝ))
  rw [← mul_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkQ t (r, q) (52 * mn.2 + r, 52 * mn.1 + q) = _
  unfold blkQ
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), latq_block t r q mn.1 mn.2]
  have hx : -Real.pi * ((mn.1 : ℝ) + (q : ℝ) / 52) ^ 2 * (2704 * t) +
      -Real.pi * ((mn.2 : ℝ) + (r : ℝ) / 52) ^ 2 * (2704 * t) =
      -(Real.pi * ((((52 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((52 * mn.1 + q : ℤ) : ℝ)) ^ 2) * t) := by
    push_cast; ring
  rw [← hx, Real.exp_add]
  push_cast
  ring

theorem latq_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (latq t) (∑ i ∈ S13, 52 * ((W13 i.1 i.2 : ℝ) *
      (evenKernel ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t) *
        oddKernel ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t)))) := by
  have h := hasSum_sum (fun i hi => blkQ_hasSum ht i hi)
  rw [show latq t = fun ab => _ from funext (fun ab => latq_eq_sum t ab)]
  exact h

theorem F13_qseries (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ S13, (W13 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t) *
        oddKernel ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t)))
      = (1 / 52) * ∑' n : ℕ, (c13 n : ℝ) * Real.exp (-(Real.pi * n * t)) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q13_fiber] at h2
  rw [h2.tsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem F13_qseries_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (c13 n : ℝ) * Real.exp (-(Real.pi * n * t)))
      (52 * ∑ i ∈ S13, (W13 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t) *
        oddKernel ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle) (2704 * t))) := by
  have H := latq_hasSum ht
  have h2 := H.tsum_fiberwise latN
  simp only [q13_fiber] at h2
  rw [Finset.mul_sum]
  exact h2

theorem F13_qseries_x (x : ℝ) (hx : 0 < x) :
    (∑ i ∈ S13, (W13 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle) x *
        oddKernel ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle) x))
      = (1 / 52) * ∑' n : ℕ, (c13 n : ℝ) * Real.exp (-(Real.pi * n * x / 2704)) := by
  have h := F13_qseries (x / 2704) (by positivity)
  rw [show (2704 : ℝ) * (x / 2704) = x by ring] at h
  rw [h]
  congr 1
  refine tsum_congr (fun n => ?_)
  congr 2
  ring

end E13L

theorem chi13_bridge (n : ℕ) : χ13 n = E13L.chi13 n := by
  have h1 : χ13 n = quadraticChar (ZMod 13) ((n % 13 : ℕ) : ZMod 13) := by
    rw [ZMod.natCast_mod]; rfl
  have h2 : E13L.chi13 n = E13L.chi13Z ((n % 13 : ℕ) : ℤ) := by
    unfold E13L.chi13 E13L.chi13Z
    have : ((n % 13 : ℕ) : ℤ) % 13 = (n : ℤ) % 13 := by omega
    rw [this]
  rw [h1, h2]
  have hk : n % 13 < 13 := Nat.mod_lt _ (by norm_num)
  generalize n % 13 = k at hk ⊢
  interval_cases k <;> first | decide | rfl | (simp [E13L.chi13Z]; decide)

theorem c13_eq_E13_LFunction (n : ℕ) (hn : n ≠ 0) : E13L.c13 n = E13Q.LFunction n := by
  rw [E13_coeff_match_final n hn, E32_LFunction_eq_hc, E13L.c13, chi13_bridge]

section E13Final
open HurwitzZeta Filter Asymptotics MeasureTheory Set

theorem E13F_mellinConvergent_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    MellinConvergent P.f s := by
  have h := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  unfold MellinConvergent at h ⊢
  refine h.congr_fun_ae ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hnull] with x hx0 hx1
  congr 1
  show P.f_modif x = P.f x
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

theorem E13F_blkK_mc (r q : ℤ) (s : ℂ) : MellinConvergent (E13L.blkK r q) s :=
  E13F_mellinConvergent_of_zero (cmFEPairS ((((q : ℝ) / 52 : ℝ)) : UnitAddCircle)
    ((((r : ℝ) / 52 : ℝ)) : UnitAddCircle) 2704 2704 (by norm_num) (by norm_num)) rfl rfl s

theorem E13F_mellin_sum (s : ℂ) :
    mellin (fun t => ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) * E13L.blkK i.1 i.2 t) s = E13L.Lam13 s := by
  rw [E13L.Lam13_eq]
  unfold mellin
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [smul_eq_mul]; ring
  · intro i _
    have h := (E13F_blkK_mc i.1 i.2 s).const_smul (E13L.W13 i.1 i.2 : ℂ)
    unfold MellinConvergent at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]; try ring

noncomputable def Fr13 (x : ℝ) : ℝ := ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle) x * oddKernel ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle) x)

theorem Fr13_cast400 (t : ℝ) :
    ((Fr13 (2704 * t) : ℝ) : ℂ) = ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) * E13L.blkK i.1 i.2 t := by
  simp only [Fr13, E13L.blkK, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]

theorem Fr13_mellin (s : ℂ) : mellin (fun x => ((Fr13 x : ℝ) : ℂ)) s = (2704 : ℂ) ^ s * E13L.Lam13 s := by
  have h := mellin_comp_mul_left (fun x => ((Fr13 x : ℝ) : ℂ)) s (by norm_num : (0 : ℝ) < 2704)
  simp only [Fr13_cast400] at h
  rw [E13F_mellin_sum, smul_eq_mul] at h
  have h4' : ((2704 : ℝ) : ℂ) = (2704 : ℂ) := by norm_num
  rw [h4'] at h
  have h4 : (2704 : ℂ) ≠ 0 := by norm_num
  have hc : (2704 : ℂ) ^ s * (2704 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  rw [h, ← mul_assoc, hc, one_mul]

theorem E13F_LSeries_c13 (s : ℂ) :
    _root_.LSeries (fun n => (E13L.c13 n : ℂ)) s = E13Q.toAffine.LSeries s := by
  show _root_.LSeries (fun n => (E13L.c13 n : ℂ)) s = _root_.LSeries (fun n => ((E13Q.LFunction n : ℤ) : ℂ)) s
  unfold _root_.LSeries
  congr 1; funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, c13_eq_E13_LFunction n hn]

theorem Fr13_match (s : ℂ) (hs : 3 / 2 < s.re) :
    mellin (fun x => ((Fr13 x : ℝ) : ℂ)) s * ((2704 : ℂ) ^ (-s) * E13L.G13 s) = E13Q.toAffine.LSeries s := by
  rw [Fr13_mellin]
  have h4 : (2704 : ℂ) ≠ 0 := by norm_num
  have hc : (2704 : ℂ) ^ s * (2704 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  calc (2704 : ℂ) ^ s * E13L.Lam13 s * ((2704 : ℂ) ^ (-s) * E13L.G13 s)
      = ((2704 : ℂ) ^ s * (2704 : ℂ) ^ (-s)) * (E13L.Lam13 s * E13L.G13 s) := by ring
    _ = _root_.LSeries (fun n => (E13L.c13 n : ℂ)) s := by rw [hc, one_mul, E13L.E13_hB hs]
    _ = E13Q.toAffine.LSeries s := E13F_LSeries_c13 s

theorem Fr13_ser (x : ℝ) (hx : 0 < x) :
    Fr13 x = (1 / 52) * ∑' k : ℕ, ((E13Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 5408 / Real.sqrt 5408 * (k + 1) * x)) := by
  have hs : Real.sqrt 5408 * Real.sqrt 5408 = 5408 := Real.mul_self_sqrt (by norm_num)
  have hT : (∑' k : ℕ, ((E13Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 5408 / Real.sqrt 5408 * (k + 1) * x))) =
      ∑' k : ℕ, ((E13L.c13 (k + 1) : ℤ) : ℝ) * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) * (x / 2704))) := by
    refine tsum_congr (fun k => ?_)
    rw [c13_eq_E13_LFunction (k + 1) (Nat.succ_ne_zero k), div_div, hs]
    congr 1; congr 1; push_cast; ring
  rw [hT]
  have H := E13L.F13_qseries_hasSum (x / 2704) (by positivity)
  rw [show (2704 : ℝ) * (x / 2704) = x by ring] at H
  have h0 := H.summable.tsum_eq_zero_add
  rw [H.tsum_eq] at h0
  simp only [E13L.c13_zero, Int.cast_zero, zero_mul, zero_add] at h0
  unfold Fr13
  linear_combination (1 / 52 : ℝ) * h0

theorem Fr13_cont : ContinuousOn Fr13 (Ioi 0) := by
  have h := block_sum_continuousOn E13L.S13 (fun i => (E13L.W13 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle))
    1 1 one_pos one_pos
  refine h.congr (fun x _ => ?_)
  simp only [Fr13, one_mul]

theorem Fr13_decay : ∃ d > 0, (fun x => Fr13 x) =O[atTop] (fun x => Real.exp (-d * x)) := by
  obtain ⟨d, hd, h⟩ := block_sum_decay E13L.S13 (fun i => (E13L.W13 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle))
    1 one_pos
  exact ⟨d, hd, h.congr_left (fun x => by simp only [Fr13, one_mul])⟩

theorem Gr13_diff : Differentiable ℂ (fun s : ℂ => (2704 : ℂ) ^ (-s) * E13L.G13 s) :=
  (differentiable_id.neg.const_cpow (Or.inl (by norm_num))).mul E13L.G13_differentiable

theorem Gr13_one : (2704 : ℂ) ^ (-(1 : ℂ)) * E13L.G13 1 ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  · unfold E13L.G13; exact mul_ne_zero (by norm_num) (Gnorm_one_ne_zero _)

end E13Final






open IsDedekindDomain WithZero IsDiscreteValuationRing



set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option maxHeartbeats 1000000

set_option maxRecDepth 200000



open E13T



namespace E13K

open HurwitzZeta Real Complex



noncomputable def ζ52 : ℂ := cexp (2 * Real.pi * I / 52)

theorem ζ52_pow (k : ℕ) : ζ52 ^ k = cexp (2 * Real.pi * I * k / 52) := by
  unfold ζ52; rw [← Complex.exp_nat_mul]; congr 1; ring

theorem expζ (k : ℤ) : cexp (2 * Real.pi * I * k / 52) = ζ52 ^ ((k % 52).toNat) := by
  have hk : k = 52 * (k / 52) + k % 52 := by omega
  have h0 : 0 ≤ k % 52 := Int.emod_nonneg k (by norm_num)
  rw [ζ52_pow]
  have : ((((k % 52).toNat : ℕ) : ℤ) : ℂ) = ((k % 52 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg h0]
  have e : 2 * (Real.pi : ℂ) * I * (k : ℂ) / 52 =
      ((k / 52 : ℤ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I * ((k % 52 : ℤ) : ℂ) / 52 := by
    conv_lhs => rw [hk]
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  congr 1
  rw [← this]; push_cast; ring


theorem dual_term (p q m n : ℤ) (x : ℝ) :
    (cexp (2 * π * I * ((p : ℝ) / 52 : ℝ) * m) * rexp (-π * m ^ 2 * x)) *
      (-I * n * cexp (2 * π * I * ((q : ℝ) / 52 : ℝ) * n) * rexp (-π * n ^ 2 * x)) =
    -I * n * ζ52 ^ (((p * m + q * n) % 52).toNat) * rexp (-π * (m ^ 2 + n ^ 2) * x) := by
  rw [← expζ]
  have e1 : cexp (2 * π * I * ((p : ℝ) / 52 : ℝ) * m) * cexp (2 * π * I * ((q : ℝ) / 52 : ℝ) * n) =
      cexp (2 * π * I * ((p * m + q * n : ℤ) : ℂ) / 52) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : (rexp (-π * m ^ 2 * x) : ℂ) * (rexp (-π * n ^ 2 * x) : ℂ) = (rexp (-π * (m ^ 2 + n ^ 2) * x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [← e1, ← e2]
  ring

theorem zeta_exp_congr (p q : ℕ) (m n : ℤ) :
    ζ52 ^ ((((p : ℤ) * m + (q : ℤ) * n) % 52).toNat) =
      ζ52 ^ ((p * (m % 52).toNat + q * (n % 52).toNat) % 52) := by
  have hm : 0 ≤ m % 52 := Int.emod_nonneg m (by norm_num)
  have hn : 0 ≤ n % 52 := Int.emod_nonneg n (by norm_num)
  congr 1
  have h1 : ((p : ℤ) * m + (q : ℤ) * n) % 52 = ((p : ℤ) * (m % 52) + (q : ℤ) * (n % 52)) % 52 := by
    have : (p : ℤ) * m + (q : ℤ) * n ≡ (p : ℤ) * (m % 52) + (q : ℤ) * (n % 52) [ZMOD 52] :=
      Int.ModEq.add (Int.ModEq.mul_left _ (Int.mod_modEq m 52).symm)
        (Int.ModEq.mul_left _ (Int.mod_modEq n 52).symm)
    exact this
  rw [h1]
  have h2 : (p : ℤ) * (m % 52) + (q : ℤ) * (n % 52) = (((p * (m % 52).toNat + q * (n % 52).toNat) : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn]
  rw [h2]; omega
  

/-! E13K new piece 1: the dual kernel Gk as the 338-class Finset block sum, and its lattice HasSum with
coefficient −i·n·SD(m mod 52, n mod 52). -/

noncomputable def SD (r1 r2 : ℕ) : ℂ :=
  ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) * ζ52 ^ ((i.2.toNat * r1 + i.1.toNat * r2) % 52)

noncomputable def Gk (x : ℝ) : ℂ :=
  ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) *
    ((cosKernel (((i.2 : ℝ) / 52 : ℝ)) x * sinKernel (((i.1 : ℝ) / 52 : ℝ)) x : ℝ) : ℂ)

theorem zeta_exp_congr' (p q m n : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ζ52 ^ (((p * m + q * n) % 52).toNat) =
      ζ52 ^ ((p.toNat * (m % 52).toNat + q.toNat * (n % 52).toNat) % 52) := by
  obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le hq
  simp only [Int.toNat_natCast]
  exact zeta_exp_congr p' q' m n

theorem Gk_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ => -I * mn.2 * SD (mn.1 % 52).toNat (mn.2 % 52).toNat *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)) (Gk x) := by
  have H := hasSum_sum (s := E13L.S13) (fun i _ =>
    (dual_product_hasSum ((i.2 : ℝ) / 52) ((i.1 : ℝ) / 52) hx).mul_left (E13L.W13 i.1 i.2 : ℂ))
  have hG : Gk x = ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) *
      ((cosKernel (((i.2 : ℝ) / 52 : ℝ)) x : ℂ) * (sinKernel (((i.1 : ℝ) / 52 : ℝ)) x : ℂ)) := by
    unfold Gk; simp only [Complex.ofReal_mul]
  rw [hG]
  have hf : (fun mn : ℤ × ℤ => -I * mn.2 * SD (mn.1 % 52).toNat (mn.2 % 52).toNat *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)) = fun mn : ℤ × ℤ => ∑ i ∈ E13L.S13, (E13L.W13 i.1 i.2 : ℂ) *
      ((cexp (2 * π * I * (((i.2 : ℝ) / 52 : ℝ) : ℂ) * mn.1) * rexp (-π * mn.1 ^ 2 * x)) *
        (-I * mn.2 * cexp (2 * π * I * (((i.1 : ℝ) / 52 : ℝ) : ℂ) * mn.2) * rexp (-π * mn.2 ^ 2 * x))) := by
    funext mn
    simp only [SD, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := E13L.mem_S13.1 hi
    rw [dual_term, zeta_exp_congr' i.2 i.1 mn.1 mn.2 hi'.2.1.1 hi'.1.1]
    ring
  rw [hf]
  exact H


def chi13i (n : ℤ) : ℤ :=
  if n % 13 = 0 then 0 else if n % 13 = 1 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 12 then 1 else -1

noncomputable def R (r1 r2 : ℕ) : ℂ :=
  if r1 % 2 = 1 ∧ r2 % 2 = 1 then ((-26 * chi4i (r2 : ℤ) * chi13i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) : ℤ) : ℂ) * ζ52 ^ 13
  else if r1 % 2 = 0 ∧ r2 % 2 = 0 then ((-26 * chi13i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) * (-1) ^ (r2 / 2) : ℤ) : ℂ)
  else 0

/-! GAP A piece 17: the residue formula R read back in the integers m, n (parity split). -/

theorem ζ52_thirteen' : ζ52 ^ 13 = I := by
  rw [ζ52_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 13 / 52 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem chi13_half_congr (m n : ℤ) (hp : (m % 2 = n % 2)) :
    chi13i ((((m % 52).toNat ^ 2 + (n % 52).toNat ^ 2) / 2 : ℕ) : ℤ) = chi13i ((m ^ 2 + n ^ 2) / 2) := by
  have ha : 0 ≤ m % 52 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 52 := Int.emod_nonneg n (by norm_num)
  set a := m % 52 with ha'
  set b := n % 52 with hb'
  have hm : m = 52 * (m / 52) + a := by omega
  have hn : n = 52 * (n / 52) + b := by omega
  set q := m / 52
  set q' := n / 52
  have hcast : ((((a.toNat ^ 2 + b.toNat ^ 2) / 2 : ℕ)) : ℤ) = (a ^ 2 + b ^ 2) / 2 := by
    push_cast [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; rfl
  rw [hcast]
  have hsq : m ^ 2 + n ^ 2 = (a ^ 2 + b ^ 2) + (52 * (q * a + q' * b + 26 * q ^ 2 + 26 * q' ^ 2)) * 2 := by
    rw [hm, hn]; ring
  rw [hsq, Int.add_mul_ediv_right _ _ two_ne_zero]
  unfold chi13i
  have : ((a ^ 2 + b ^ 2) / 2 + 52 * (q * a + q' * b + 26 * q ^ 2 + 26 * q' ^ 2)) % 13 = ((a ^ 2 + b ^ 2) / 2) % 13 := by omega
  rw [this]

theorem R_eq (m n : ℤ) :
    -I * (n : ℂ) * R (m % 52).toNat (n % 52).toNat =
      (if m % 2 = 1 ∧ n % 2 = 1 then ((-26 * n * chi4i n * chi13i ((m ^ 2 + n ^ 2) / 2) : ℤ) : ℂ) else 0) +
      (if m % 2 = 0 ∧ n % 2 = 0 then ((26 * n * chi13i ((m ^ 2 + n ^ 2) / 2) * (-1) ^ ((n % 52).toNat / 2) : ℤ) : ℂ) * I else 0) := by
  have ha : 0 ≤ m % 52 := Int.emod_nonneg m (by norm_num)
  have hb : 0 ≤ n % 52 := Int.emod_nonneg n (by norm_num)
  have p1 : ((m % 52).toNat % 2 = 1 ↔ m % 2 = 1) := by omega
  have p2 : ((n % 52).toNat % 2 = 1 ↔ n % 2 = 1) := by omega
  have p3 : ((m % 52).toNat % 2 = 0 ↔ m % 2 = 0) := by omega
  have p4 : ((n % 52).toNat % 2 = 0 ↔ n % 2 = 0) := by omega
  have c4 : chi4i (((n % 52).toNat : ℕ) : ℤ) = chi4i n := by
    unfold chi4i; rw [Int.toNat_of_nonneg hb]
    have : n % 52 % 4 = n % 4 := by omega
    rw [this]
  unfold R
  by_cases ho : m % 2 = 1 ∧ n % 2 = 1
  · rw [if_pos (by rw [p1, p2]; exact ho), if_pos ho, if_neg (by omega), c4,
      chi13_half_congr m n (by omega), ζ52_thirteen']
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [if_neg (by rw [p1, p2]; exact ho), if_neg ho]
    by_cases he : m % 2 = 0 ∧ n % 2 = 0
    · rw [if_pos (by rw [p3, p4]; exact he), if_pos he, chi13_half_congr m n (by omega)]
      push_cast; ring
    · rw [if_neg (by rw [p3, p4]; exact he), if_neg he]; ring



/-! GAP A piece 18: the even/even half of the dual coefficient sums to ZERO (odd under n ↦ −n). -/

noncomputable def Ceven (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 0 ∧ mn.2 % 2 = 0 then
    ((26 * mn.2 * chi13i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) * (-1) ^ ((mn.2 % 52).toNat / 2) : ℤ) : ℂ) * I *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem negpow_congr (n : ℤ) (hn : n % 2 = 0) :
    ((-1 : ℤ) ^ (((-n) % 52).toNat / 2)) = (-1) ^ ((n % 52).toNat / 2) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (n % 52).toNat / 2)]
  congr 1
  omega

theorem Ceven_odd (x : ℝ) (m n : ℤ) : Ceven x (m, -n) = -Ceven x (m, n) := by
  unfold Ceven
  simp only
  by_cases h : m % 2 = 0 ∧ n % 2 = 0
  · rw [if_pos ⟨h.1, by omega⟩, if_pos h, negpow_congr n h.2]
    push_cast; ring
  · rw [if_neg (by omega), if_neg h]; ring

theorem Ceven_tsum_zero (x : ℝ) : ∑' mn : ℤ × ℤ, Ceven x mn = 0 := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (v.1, -v.2), fun v => (v.1, -v.2), fun v => by simp, fun v => by simp⟩
  have h := Equiv.tsum_eq e (Ceven x)
  have h2 : ∑' mn : ℤ × ℤ, Ceven x (e mn) = -∑' mn : ℤ × ℤ, Ceven x mn := by
    rw [← tsum_neg]; refine tsum_congr (fun mn => ?_)
    show Ceven x (mn.1, -mn.2) = -Ceven x mn
    exact Ceven_odd x mn.1 mn.2
  rw [h2] at h
  have : (2 : ℂ) * ∑' mn : ℤ × ℤ, Ceven x mn = 0 := by linear_combination -h
  simpa using this



/-! GAP A piece 19: Gk splits as (odd/odd part) + (even/even part = 0); the odd/odd part reindexed by
(a, b) ↦ (a − b, a + b) is −26·Σ hw(a,b)·χ₅(a²+b²)·e^{−2π(a²+b²)x}. -/

noncomputable def Codd (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 1 ∧ mn.2 % 2 = 1 then
    ((-26 * mn.2 * chi4i mn.2 * chi13i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) : ℤ) : ℂ) * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem coef_split (x : ℝ) (hSD : ∀ r1 r2 : ℕ, r1 < 52 → r2 < 52 → SD r1 r2 = R r1 r2) (mn : ℤ × ℤ) :
    -I * mn.2 * SD (mn.1 % 52).toNat (mn.2 % 52).toNat * rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x) =
      Codd x mn + Ceven x mn := by
  rw [hSD _ _ (by omega) (by omega), R_eq]
  unfold Codd Ceven
  split_ifs <;> ring

theorem Gk_eq_odd_tsum {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 52 → r2 < 52 → SD r1 r2 = R r1 r2)
    (hsum : Summable (Ceven x)) : Gk x = ∑' mn, Codd x mn := by
  have H := Gk_hasSum hx
  have H' : HasSum (fun mn => Codd x mn + Ceven x mn) (Gk x) := H.congr_fun (fun mn => (coef_split x hSD mn).symm)
  have hodd : Summable (Codd x) := by
    have := H'.summable.sub hsum
    simpa using this
  rw [← H'.tsum_eq, Summable.tsum_add hodd hsum, Ceven_tsum_zero, add_zero]

/-- the odd/odd reindex -/
theorem Codd_reindex (x : ℝ) :
    ∑' mn, Codd x mn = ∑' ab : ℤ × ℤ, Codd x (ab.1 - ab.2, ab.1 + ab.2) := by
  have hinj : Function.Injective (fun ab : ℤ × ℤ => (ab.1 - ab.2, ab.1 + ab.2)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  refine (hinj.tsum_eq ?_).symm
  intro mn hmn
  by_cases h : mn.1 % 2 = 1 ∧ mn.2 % 2 = 1
  · exact ⟨((mn.1 + mn.2) / 2, (mn.2 - mn.1) / 2), by simp only; exact Prod.ext (by omega) (by omega)⟩
  · exact absurd (show Codd x mn = 0 by unfold Codd; rw [if_neg h]) hmn

theorem Codd_at (x : ℝ) (a b : ℤ) :
    Codd x (a - b, a + b) = ((-26 * ((a + b) * chi4i (a + b)) * chi13i (a ^ 2 + b ^ 2) : ℤ) : ℂ) *
      rexp (-π * (2 * (a ^ 2 + b ^ 2)) * x) := by
  unfold Codd
  simp only
  have hq : ((a - b) ^ 2 + (a + b) ^ 2) / 2 = a ^ 2 + b ^ 2 := by
    rw [show (a - b) ^ 2 + (a + b) ^ 2 = (a ^ 2 + b ^ 2) * 2 by ring, Int.mul_ediv_cancel _ two_ne_zero]
  by_cases h : (a + b) % 2 = 1
  · rw [if_pos ⟨by omega, h⟩, hq]
    push_cast; ring_nf
  · rw [if_neg (by omega)]
    have : chi4i (a + b) = 0 := by unfold chi4i; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; simp



theorem chi13i_abs (n : ℤ) : |(chi13i n : ℝ)| ≤ 1 := by
  unfold chi13i; split_ifs <;> norm_num

theorem Ceven_summable {x : ℝ} (hx : 0 < x) : Summable (Ceven x) := by
  refine Summable.of_norm_bounded ((gauss_abs_summable hx).mul_left 26) (fun v => ?_)
  unfold Ceven
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc := chi13i_abs ((v.1 ^ 2 + v.2 ^ 2) / 2)
    have hk : |((26 * v.2 * chi13i ((v.1 ^ 2 + v.2 ^ 2) / 2) * (-1) ^ ((v.2 % 52).toNat / 2) : ℤ) : ℝ)| ≤
        26 * ((|v.1| + |v.2| : ℤ) : ℝ) := by
      push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have h1 := abs_nonneg (v.1 : ℝ)
      have h2 := abs_nonneg (v.2 : ℝ)
      have h3 : |(26 : ℝ)| = 26 := by norm_num
      rw [h3]
      nlinarith [abs_nonneg ((chi13i ((v.1 ^ 2 + v.2 ^ 2) / 2) : ℤ) : ℝ)]
    have he := Real.exp_pos (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x)
    calc _ ≤ 26 * ((|v.1| + |v.2| : ℤ) : ℝ) * rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * x) :=
          mul_le_mul_of_nonneg_right hk he.le
      _ = _ := by ring
  · simp only [norm_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.exp_pos _).le)

theorem Gk_qseries {x : ℝ} (hx : 0 < x) (hSD : ∀ r1 r2 : ℕ, r1 < 52 → r2 < 52 → SD r1 r2 = R r1 r2) :
    Gk x = -104 * ∑' n : ℕ, ((chi13i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) := by
  set w : ℕ → ℂ := fun n => ((chi13i n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) with hw'
  set g : ℤ × ℤ → ℂ := fun v => w (latN v) with hg'
  have hgv : ∀ v : ℤ × ℤ, g v = ((chi13i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℂ) * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) := by
    intro v; simp only [hg', hw']
    rw [latN_cast]
    congr 2
    have : ((latN v : ℕ) : ℝ) = (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 := by exact_mod_cast latN_cast v
    rw [this]; ring
  have hrot : ∀ v : ℤ × ℤ, g (-v.2, v.1) = g v := by
    intro v; rw [hgv, hgv]; simp only [Int.cast_neg, neg_sq]; ring_nf
  have hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖) := by
    refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (gauss_abs_summable (t := 2 * x) (by linarith))
    rw [hgv, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc := chi13i_abs (v.1 ^ 2 + v.2 ^ 2)
    have he := Real.exp_pos (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x)
    have hle : |((chi13i (v.1 ^ 2 + v.2 ^ 2) : ℤ) : ℝ)| * rexp (-π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x) ≤
        rexp (-π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x)) := by
      rw [show -π * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * (2 * x) = -π * (2 * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) * x by ring]
      nlinarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [Gk_eq_odd_tsum hx hSD (Ceven_summable hx), Codd_reindex]
  have hpt : ∀ ab : ℤ × ℤ, Codd x (ab.1 - ab.2, ab.1 + ab.2) = (-26 : ℂ) * ((hw ab : ℂ) * g ab) := by
    intro ab
    rw [Codd_at, hgv]
    unfold hw; rw [chi4_same]
    push_cast; ring
  rw [tsum_congr hpt, tsum_mul_left, orbit_tsum g hrot hS]
  have hs2 : Summable (fun v : ℤ × ℤ => if Normd v.1 v.2 then (v.1 : ℂ) * w (latN v) else 0) := by
    refine Summable.of_norm_bounded (hS.mul_left 1) (fun v => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_intCast]
      have : |(v.1 : ℝ)| ≤ ((|v.1| + |v.2| : ℤ) : ℝ) := by push_cast; linarith [abs_nonneg (v.2 : ℝ)]
      simp only [hg'] at *
      nlinarith [norm_nonneg (w (latN v))]
    · simp only [norm_zero]; positivity
  rw [normd_group w hs2]
  simp only [hw']
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext n; push_cast; ring

/-! E13K new piece 2: THE DUAL RESIDUE FORMULA, symbolically (replaces E5's 400 brute-force residue
certificates). SD(r1, r2) = (i^r2 + i^(2 r1 + 3 r2)) · 13 · χ13(r1² + r2²): CRT splits the 338 classes into
{(1,0),(3,2)} mod 4 times (ZMod 13)², and the ZMod 13 double sum Σ χ(a²+b²) ψ(10(b s + a t)) is the split
hyperbolic form (a+5b)(a−5b) (5² = −1), two twisted Gauss sums, and g² = χ(−1)·13 = 13. -/

theorem ζ52_pow_52 : ζ52 ^ 52 = 1 := by
  rw [ζ52_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 52 / 52 = 2 * Real.pi * I by ring]
  exact Complex.exp_two_pi_mul_I

theorem ζ52_pow_mod (k : ℕ) : ζ52 ^ (k % 52) = ζ52 ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 52, pow_add, pow_mul, ζ52_pow_52, one_pow, mul_one]

theorem ζ52_pow_congr {a b : ℕ} (h : a ≡ b [MOD 52]) : ζ52 ^ a = ζ52 ^ b := by
  rw [← ζ52_pow_mod a, show a % 52 = b % 52 from h, ζ52_pow_mod]

theorem psi13_nat (k : ℕ) : (ZMod.stdAddChar ((k : ℕ) : ZMod 13) : ℂ) = ζ52 ^ (4 * k) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ζ52_pow]
  congr 1; push_cast; ring

theorem chi13_quad (n : ℤ) : E13L.chi13Z n = quadraticChar (ZMod 13) (n : ZMod 13) := by
  have h1 : ((n : ℤ) : ZMod 13) = (((n % 13 : ℤ)) : ZMod 13) := (ZMod.intCast_mod n 13).symm
  have h2 : E13L.chi13Z n = E13L.chi13Z (n % 13) := by
    unfold E13L.chi13Z; rw [Int.emod_emod_of_dvd n (dvd_refl (13 : ℤ))]
  rw [h1, h2]
  have h0 : 0 ≤ n % 13 := Int.emod_nonneg n (by norm_num)
  have h13 : n % 13 < 13 := Int.emod_lt_of_pos n (by norm_num)
  generalize n % 13 = k at h0 h13 ⊢
  interval_cases k <;> decide

/-- the twisted quadratic Gauss sum, any odd prime (weakbsd/solve/gauss_gen.lean, CLEAN). -/
theorem quad_twisted_sum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (ψ : AddChar (ZMod p) ℂ) (b : ZMod p) :
    ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * ψ (a * b) =
      (quadraticChar (ZMod p) b : ℂ) * gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ := by
  set χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero, Int.cast_zero, zero_mul]
    have hne : quadraticChar (ZMod p) ≠ 1 := quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp)
    have h := MulChar.sum_eq_zero_of_ne_one (χ := quadraticChar (ZMod p)) hne
    exact_mod_cast h
  · have hu : IsUnit b := Ne.isUnit hb
    have hg := gaussSum_mulShift χ ψ hu.unit
    have hlhs : gaussSum χ (AddChar.mulShift ψ b) = ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * ψ (a * b) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hχ, AddChar.mulShift_apply, mul_comm]
    rw [← hlhs]
    have hg' : (quadraticChar (ZMod p) b : ℂ) * gaussSum χ (AddChar.mulShift ψ b) = gaussSum χ ψ := by
      simpa [hχ] using hg
    have hsq : (quadraticChar (ZMod p) b : ℂ) * (quadraticChar (ZMod p) b : ℂ) = 1 := by
      have := quadraticChar_sq_one hb
      rw [sq] at this; exact_mod_cast this
    calc gaussSum χ (AddChar.mulShift ψ b)
        = ((quadraticChar (ZMod p) b : ℂ) * (quadraticChar (ZMod p) b : ℂ)) * gaussSum χ (AddChar.mulShift ψ b) := by
          rw [hsq, one_mul]
      _ = (quadraticChar (ZMod p) b : ℂ) * gaussSum χ ψ := by rw [mul_assoc, hg']

theorem gauss13_sq :
    gaussSum ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)) (ZMod.stdAddChar (N := 13)) ^ 2 = 13 := by
  have hne : (quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    intro h
    have h2 := DFunLike.congr_fun h (2 : ZMod 13)
    rw [MulChar.ringHomComp_apply, MulChar.one_apply (Ne.isUnit (by decide : (2 : ZMod 13) ≠ 0))] at h2
    have : quadraticChar (ZMod 13) 2 = -1 := by decide
    rw [this] at h2; norm_num at h2
  have hq : ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod 13)).comp _
  rw [gaussSum_sq hne hq (ZMod.isPrimitive_stdAddChar 13), MulChar.ringHomComp_apply]
  have : quadraticChar (ZMod 13) (-1) = 1 := by decide
  rw [this, ZMod.card]; norm_num

noncomputable def Tm (s t a b : ZMod 13) : ℂ :=
  ((quadraticChar (ZMod 13) (a ^ 2 + b ^ 2) : ℤ) : ℂ) * ZMod.stdAddChar (10 * (b * s + a * t))

theorem B13 (s t : ZMod 13) :
    ∑ a : ZMod 13, ∑ b : ZMod 13, Tm s t a b = 13 * ((quadraticChar (ZMod 13) (s ^ 2 + t ^ 2) : ℤ) : ℂ) := by
  have h13 : (13 : ZMod 13) = 0 := by decide
  set ψ : AddChar (ZMod 13) ℂ := ZMod.stdAddChar with hψ
  obtain ⟨σ, hσ⟩ : ∃ σ : ZMod 13, σ = 10 * (4 * s + 7 * t) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ZMod 13, τ = 10 * (7 * t - 4 * s) := ⟨_, rfl⟩
  let e : ZMod 13 × ZMod 13 ≃ ZMod 13 × ZMod 13 :=
    { toFun := fun p => (p.1 + 5 * p.2, p.1 - 5 * p.2)
      invFun := fun q => (7 * (q.1 + q.2), 4 * (q.1 - q.2))
      left_inv := fun p => by
        refine Prod.ext ?_ ?_
        · show 7 * ((p.1 + 5 * p.2) + (p.1 - 5 * p.2)) = p.1; linear_combination (p.1) * h13
        · show 4 * ((p.1 + 5 * p.2) - (p.1 - 5 * p.2)) = p.2; linear_combination (3 * p.2) * h13
      right_inv := fun q => by
        refine Prod.ext ?_ ?_
        · show 7 * (q.1 + q.2) + 5 * (4 * (q.1 - q.2)) = q.1; linear_combination (2 * q.1 - q.2) * h13
        · show 7 * (q.1 + q.2) - 5 * (4 * (q.1 - q.2)) = q.2; linear_combination (-q.1 + 2 * q.2) * h13 }
  rw [← Fintype.sum_prod_type' (fun a b => Tm s t a b)]
  rw [Fintype.sum_equiv e _ (fun q => (((quadraticChar (ZMod 13) q.1 : ℤ) : ℂ) * ψ (q.1 * σ)) *
      (((quadraticChar (ZMod 13) q.2 : ℤ) : ℂ) * ψ (q.2 * τ))) ?_]
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, quad_twisted_sum 13 (by norm_num) ψ σ, quad_twisted_sum 13 (by norm_num) ψ τ]
    have hg := gauss13_sq
    have hst : σ * τ = -1 * (s ^ 2 + t ^ 2) := by
      rw [hσ, hτ]; linear_combination (377 * t ^ 2 - 123 * s ^ 2) * h13
    have hm1 : quadraticChar (ZMod 13) (-1) = 1 := by decide
    calc ((quadraticChar (ZMod 13) σ : ℂ) * gaussSum ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)) ψ) *
          ((quadraticChar (ZMod 13) τ : ℂ) * gaussSum ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)) ψ)
        = ((quadraticChar (ZMod 13) (σ * τ) : ℤ) : ℂ) *
            gaussSum ((quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 := by
          rw [map_mul]; push_cast; ring
      _ = 13 * ((quadraticChar (ZMod 13) (s ^ 2 + t ^ 2) : ℤ) : ℂ) := by
          rw [hst, map_mul, hm1, one_mul, hψ, hg]; ring
  · intro p
    obtain ⟨a, b⟩ := p
    show Tm s t a b = (((quadraticChar (ZMod 13) (a + 5 * b) : ℤ) : ℂ) * ψ ((a + 5 * b) * σ)) *
      (((quadraticChar (ZMod 13) (a - 5 * b) : ℤ) : ℂ) * ψ ((a - 5 * b) * τ))
    have hq : a ^ 2 + b ^ 2 = (a + 5 * b) * (a - 5 * b) := by linear_combination (2 * b ^ 2) * h13
    have hx : 10 * (b * s + a * t) = (a + 5 * b) * σ + (a - 5 * b) * τ := by
      rw [hσ, hτ]; linear_combination (-(10 * a * t + 30 * b * s)) * h13
    unfold Tm
    rw [hq, map_mul, hx, AddChar.map_add_eq_mul]
    push_cast; ring

theorem sum_range13 (f : ZMod 13 → ℂ) : ∑ a ∈ Finset.range 13, f (a : ZMod 13) = ∑ a : ZMod 13, f a := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => f (a : ZMod 13)) 13]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun i => congrArg f (ZMod.natCast_zmod_val (n := 13) i))

theorem B13r (s t : ZMod 13) :
    ∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13, Tm s t (a : ZMod 13) (b : ZMod 13) =
      13 * ((quadraticChar (ZMod 13) (s ^ 2 + t ^ 2) : ℤ) : ℂ) := by
  calc ∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13, Tm s t (a : ZMod 13) (b : ZMod 13)
      = ∑ a ∈ Finset.range 13, ∑ b : ZMod 13, Tm s t (a : ZMod 13) b :=
        Finset.sum_congr rfl (fun a _ => sum_range13 (fun b => Tm s t (a : ZMod 13) b))
    _ = ∑ a : ZMod 13, ∑ b : ZMod 13, Tm s t a b := sum_range13 (fun a => ∑ b : ZMod 13, Tm s t a b)
    _ = _ := B13 s t

theorem crt52 (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 52) : (13 * (x % 4) + 40 * (x % 13)) % 52 = x := by
  interval_cases x <;> decide

/-- the CRT reindex of the 338 residue classes: (c, a, b) ↦ (13(1+2c) + 40a mod 52, 26c + 40b mod 52). -/
theorem SD_reindex (r1 r2 : ℕ) :
    SD r1 r2 = ∑ y ∈ Finset.range 2 ×ˢ (Finset.range 13 ×ˢ Finset.range 13),
      I ^ (2 * y.1 * r1 + (1 + 2 * y.1) * r2) * Tm (r1 : ZMod 13) (r2 : ZMod 13) (y.2.1 : ZMod 13) (y.2.2 : ZMod 13) := by
  unfold SD
  symm
  refine Finset.sum_nbij' (fun y => ((((13 * (1 + 2 * y.1) + 40 * y.2.1 : ℕ) : ℤ) % 52),
      (((13 * (2 * y.1) + 40 * y.2.2 : ℕ) : ℤ) % 52)))
    (fun i => (((i.1 % 4) / 2).toNat, ((i.1 % 13).toNat, (i.2 % 13).toNat))) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_range] at hy
    rw [E13L.mem_S13]; unfold Normd; simp only; omega
  · intro i hi
    rw [E13L.mem_S13] at hi; unfold Normd at hi
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨c, a, b⟩ := y
    simp only at hy ⊢
    obtain ⟨hc, ha, hb⟩ := hy
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only
    · interval_cases c <;> interval_cases a <;> decide
    · interval_cases c <;> interval_cases a <;> decide
    · interval_cases c <;> interval_cases b <;> decide
  · intro i hi
    rw [E13L.mem_S13] at hi; unfold Normd at hi
    obtain ⟨r, q⟩ := i
    simp only at hi ⊢
    refine Prod.ext ?_ ?_ <;> simp only
    · have e : (((13 * (1 + 2 * (r % 4 / 2).toNat) + 40 * (r % 13).toNat : ℕ) : ℤ)) =
          13 * (r % 4) + 40 * (r % 13) := by push_cast; omega
      rw [e]; exact crt52 r (by omega) (by omega)
    · have e : (((13 * (2 * (r % 4 / 2).toNat) + 40 * (q % 13).toNat : ℕ) : ℤ)) =
          13 * (q % 4) + 40 * (q % 13) := by push_cast; omega
      rw [e]; exact crt52 q (by omega) (by omega)
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨c, a, b⟩ := y
    simp only at hy ⊢
    set r : ℤ := ((13 * (1 + 2 * c) + 40 * a : ℕ) : ℤ) % 52 with hr
    set q : ℤ := ((13 * (2 * c) + 40 * b : ℕ) : ℤ) % 52 with hq
    have hN : Normd r q := by unfold Normd; omega
    have hr13 : ((r : ℤ) : ZMod 13) = (a : ZMod 13) := by
      rw [← ZMod.intCast_mod r 13, show r % ((13 : ℕ) : ℤ) = ((a : ℕ) : ℤ) by omega]; push_cast; rfl
    have hq13 : ((q : ℤ) : ZMod 13) = (b : ZMod 13) := by
      rw [← ZMod.intCast_mod q 13, show q % ((13 : ℕ) : ℤ) = ((b : ℕ) : ℤ) by omega]; push_cast; rfl
    have hW : (E13L.W13 r q : ℂ) = ((quadraticChar (ZMod 13) ((a : ZMod 13) ^ 2 + (b : ZMod 13) ^ 2) : ℤ) : ℂ) := by
      unfold E13L.W13
      rw [if_pos hN, chi13_quad]
      push_cast
      rw [hr13, hq13]
    have hqm : q.toNat ≡ 13 * (2 * c) + 40 * b [MOD 52] := by unfold Nat.ModEq; omega
    have hrm : r.toNat ≡ 13 * (1 + 2 * c) + 40 * a [MOD 52] := by unfold Nat.ModEq; omega
    have hz : ζ52 ^ ((q.toNat * r1 + r.toNat * r2) % 52) =
        I ^ (2 * c * r1 + (1 + 2 * c) * r2) * ZMod.stdAddChar (10 * ((b : ZMod 13) * (r1 : ZMod 13) + (a : ZMod 13) * (r2 : ZMod 13))) := by
      rw [ζ52_pow_mod, ζ52_pow_congr ((hqm.mul_right r1).add (hrm.mul_right r2))]
      rw [show (13 * (2 * c) + 40 * b) * r1 + (13 * (1 + 2 * c) + 40 * a) * r2 =
          13 * (2 * c * r1 + (1 + 2 * c) * r2) + 4 * (10 * (b * r1 + a * r2)) by ring]
      rw [pow_add, pow_mul, ζ52_thirteen', ← psi13_nat]
      push_cast; ring_nf
    rw [hW, hz]
    unfold Tm
    ring

theorem SD_formula (r1 r2 : ℕ) :
    SD r1 r2 = (I ^ r2 + I ^ (2 * r1 + 3 * r2)) * (13 * ((E13L.chi13Z ((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ) : ℤ) : ℂ)) := by
  rw [SD_reindex, Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.sum_product, ← Finset.mul_sum]
  rw [B13r, chi13_quad]
  push_cast
  ring_nf

/-! E13K new piece 3: SD = R on every residue pair (r1, r2) mod 52. -/

theorem chi13_two_mul (k : ℤ) : E13L.chi13Z (2 * k) = -chi13i k := by
  unfold E13L.chi13Z chi13i
  have h : (2 * k) % 13 = (2 * (k % 13)) % 13 := by omega
  rw [h]
  have h0 : 0 ≤ k % 13 := Int.emod_nonneg k (by norm_num)
  have h1 : k % 13 < 13 := Int.emod_lt_of_pos k (by norm_num)
  generalize k % 13 = j at h0 h1 ⊢
  interval_cases j <;> decide

theorem S_all (r1 r2 : ℕ) (h1 : r1 < 52) (h2 : r2 < 52) : SD r1 r2 = R r1 r2 := by
  rw [SD_formula]
  unfold R
  rw [ζ52_thirteen']
  have hI : I ^ (2 * r1 + 3 * r2) = I ^ r2 * (-1) ^ (r1 + r2) := by
    rw [show 2 * r1 + 3 * r2 = r2 + 2 * (r1 + r2) by ring, pow_add, pow_mul, Complex.I_sq]
  have hI4 : I ^ r2 = I ^ (r2 % 4) := by
    conv_lhs => rw [← Nat.mod_add_div r2 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  rw [hI, hI4]
  have e1 : r1 ^ 2 % 2 = r1 % 2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one r1 with h | h <;> rw [h]
  have e2 : r2 ^ 2 % 2 = r2 % 2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one r2 with h | h <;> rw [h]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  rcases (by omega : r1 % 2 = 0 ∨ r1 % 2 = 1) with a1 | a1 <;>
  rcases (by omega : r2 % 4 = 0 ∨ r2 % 4 = 1 ∨ r2 % 4 = 2 ∨ r2 % 4 = 3) with b | b | b | b
  -- r1 even
  · have hn : r1 ^ 2 + r2 ^ 2 = 2 * ((r1 ^ 2 + r2 ^ 2) / 2) := by omega
    have hsq : (((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ)) = 2 * (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hn
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, b, Even.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩, hsq,
      chi13_two_mul, Even.neg_one_pow ⟨r2 / 4, by omega⟩]
    push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega), b, Odd.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩]; ring
  · have hn : r1 ^ 2 + r2 ^ 2 = 2 * ((r1 ^ 2 + r2 ^ 2) / 2) := by omega
    have hsq : (((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ)) = 2 * (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hn
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, b, Even.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩, hsq,
      chi13_two_mul, Odd.neg_one_pow ⟨r2 / 4, by omega⟩, Complex.I_sq]
    push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega), b, Odd.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩]; ring
  -- r1 odd
  · rw [if_neg (by omega), if_neg (by omega), b, Odd.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩]; ring
  · have hn : r1 ^ 2 + r2 ^ 2 = 2 * ((r1 ^ 2 + r2 ^ 2) / 2) := by omega
    have hsq : (((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ)) = 2 * (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hn
    have hc4 : chi4i (r2 : ℤ) = 1 := by unfold chi4i; rw [if_pos (by omega)]
    rw [if_pos ⟨by omega, by omega⟩, b, Even.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩, hsq, chi13_two_mul, hc4]
    push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega), b, Odd.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩]; ring
  · have hn : r1 ^ 2 + r2 ^ 2 = 2 * ((r1 ^ 2 + r2 ^ 2) / 2) := by omega
    have hsq : (((r1 ^ 2 + r2 ^ 2 : ℕ) : ℤ)) = 2 * (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hn
    have hc4 : chi4i (r2 : ℤ) = -1 := by unfold chi4i; rw [if_neg (by omega), if_pos (by omega)]
    rw [if_pos ⟨by omega, by omega⟩, b, Even.neg_one_pow ⟨(r1 + r2) / 2, by omega⟩, hsq, chi13_two_mul, hc4, hI3]
    push_cast; ring

/-! E13K new piece 4: Fr13(1/x) = x²·Gk(x) blockwise, and THE E13 KERNEL FUNCTIONAL EQUATION. -/

theorem Fr13_inv {x : ℝ} (hx : 0 < x) : ((Fr13 (1 / x) : ℝ) : ℂ) = ((x ^ (2 : ℝ) : ℝ) : ℂ) * Gk x := by
  unfold Fr13 Gk
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := (cmFEPair ((((i.2 : ℝ) / 52 : ℝ)) : UnitAddCircle) ((((i.1 : ℝ) / 52 : ℝ)) : UnitAddCircle)).h_feq x hx
  simp only [cmFEPair, one_mul, smul_eq_mul] at h
  rw [Complex.ofReal_mul, h]
  push_cast; ring

theorem Gk_qseries_final {x : ℝ} (hx : 0 < x) :
    Gk x = -104 * ∑' n : ℕ, ((chi13i n * hc n : ℤ) : ℂ) * rexp (-(2 * π * n * x)) :=
  Gk_qseries hx (fun r1 r2 h1 h2 => S_all r1 r2 h1 h2)

end E13K

open HurwitzZeta in
theorem Fr13_FE (x : ℝ) (hx : 0 < x) : Fr13 (1 / x) = -(5408 * x ^ 2) * Fr13 (5408 * x) := by
  have hinv := E13K.Fr13_inv hx
  have hG := E13K.Gk_qseries_final hx
  have hF := E13L.F13_qseries (2 * x) (by positivity)
  have h5408 : Fr13 (5408 * x) =
      (1 / 52) * ∑' n : ℕ, (E13L.c13 n : ℝ) * Real.exp (-(Real.pi * n * (2 * x))) := by
    rw [← hF]; unfold Fr13
    rw [show (2704 : ℝ) * (2 * x) = 5408 * x by ring]
  have hsum : ∑' n : ℕ, ((E13K.chi13i n * hc n : ℤ) : ℂ) * ((Real.exp (-(2 * Real.pi * n * x)) : ℝ) : ℂ) =
      ((∑' n : ℕ, (E13L.c13 n : ℝ) * Real.exp (-(Real.pi * n * (2 * x))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr (fun n => ?_)
    have hc : E13L.c13 n = E13K.chi13i n * hc n := rfl
    rw [hc]; push_cast; ring_nf
  have hx2 : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by rw [Real.rpow_two]; push_cast; ring
  apply Complex.ofReal_injective
  rw [hinv, hG, hsum, h5408, hx2]
  push_cast; ring

#print axioms Fr13_FE




/-! E13 KERNEL + CERTIFICATE. The kernel half (Fr13: 338 scaled CM theta blocks, its functional equation
Fr13(1/x) = −5408x²·Fr13(5408x), continuity, exponential decay, the q-series with Mathlib's own coefficients,
the Mellin match with the L-series) is E13B + E13C; this file adds the T-certificate at K = 100
(lo = 5, T = 2) and assembles the frozen statement E13_kernel_cert. -/

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 400000

open MeasureTheory Set E13T

namespace E13Cert

/-! ### fast coefficient evaluation: hc on the box [-√n, √n]² -/

def hcF (n m : ℕ) : ℤ :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem sq_box (a : ℤ) (m n : ℕ) (hn : n < (m + 1) ^ 2) (h : a ^ 2 ≤ (n : ℤ)) : -(m : ℤ) ≤ a ∧ a ≤ m := by
  have hn' : (n : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast hn
  constructor
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ -a - (m + 1) := by linarith
    have h2 : 0 ≤ -a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ a - (m + 1) := by linarith
    have h2 : 0 ≤ a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]

theorem hc_eq_hcF (n m : ℕ) (hmn : m ≤ n) (hn : n < (m + 1) ^ 2) : hc n = hcF n m := by
  unfold hc hcF
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, hsq, rest⟩
    have ha := sq_box a m n hn (by nlinarith [sq_nonneg b])
    have hb := sq_box b m n hn (by nlinarith [sq_nonneg a])
    exact ⟨⟨ha, hb⟩, hsq, rest⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hsq, rest⟩
    have hm : (m : ℤ) ≤ n := by exact_mod_cast hmn
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hsq, rest⟩

def c13F (n : ℕ) : ℤ := E13L.chi13 n * hcF n (Nat.sqrt n)

theorem c13_eq_F (n : ℕ) : E13L.c13 n = c13F n := by
  unfold E13L.c13 c13F
  rw [hc_eq_hcF n (Nat.sqrt n) (Nat.sqrt_le_self n) (Nat.lt_succ_sqrt' n)]

theorem cF_values : c13F 1 = 1 ∧ c13F 9 = -3 ∧ c13F 25 = -1 ∧ c13F 29 = -10 ∧ c13F 41 = -10 ∧
    c13F 45 = -6 ∧ c13F 49 = -7 ∧ c13F 61 = -10 ∧ c13F 89 = -10 ∧ c13F 97 = -18 := by
  decide +kernel

theorem cF_nonneg0 : ∀ n < 101, (n = 9 ∨ n = 25 ∨ n = 29 ∨ n = 41 ∨ n = 45 ∨ n = 49 ∨ n = 61 ∨ n = 89 ∨
    n = 97) ∨ 0 ≤ c13F n := by
  decide +kernel

theorem cF_nonneg : ∀ n < 101, n ≠ 9 → n ≠ 25 → n ≠ 29 → n ≠ 41 → n ≠ 45 → n ≠ 49 → n ≠ 61 → n ≠ 89 →
    n ≠ 97 → 0 ≤ c13F n := by
  intro n hn h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases cF_nonneg0 n hn with h | h
  · omega
  · exact h

theorem aval (n : ℕ) (hn : n ≠ 0) : E13Q.LFunction n = c13F n := by
  rw [← c13_eq_E13_LFunction n hn, c13_eq_F]

/-! ### weights -/

/-- sharper W1 envelope: ∫_(1,∞) log t · e^{-bt} ≤ 4 e^{-1} e^{-b} / b² (log t ≤ t − 1 ≤ (2/b) e^{(b/2)(t−1) − 1}). -/
theorem logexp_weight_le3 (b : ℝ) (hb : 0 < b) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ 4 * Real.exp (-1) * Real.exp (-b) / b ^ 2 := by
  set g : ℝ → ℝ := fun t => ((2 / b) * Real.exp (-1) * Real.exp (-(b / 2))) * Real.exp ((-(b / 2)) * t) with hg
  have hdom : ∀ t ∈ Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ g t := by
    intro t ht
    have ht1 : 1 < t := ht
    have hl : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hy : (b / 2) * (t - 1) ≤ Real.exp ((b / 2) * (t - 1) - 1) := by
      have := Real.add_one_le_exp ((b / 2) * (t - 1) - 1); linarith
    have hl2 : Real.log t ≤ (2 / b) * Real.exp ((b / 2) * (t - 1) - 1) := by
      have h2b : 0 < 2 / b := by positivity
      calc Real.log t ≤ t - 1 := hl
        _ = (2 / b) * ((b / 2) * (t - 1)) := by field_simp
        _ ≤ (2 / b) * Real.exp ((b / 2) * (t - 1) - 1) := mul_le_mul_of_nonneg_left hy h2b.le
    calc Real.log t * Real.exp (-(b * t))
        ≤ (2 / b) * Real.exp ((b / 2) * (t - 1) - 1) * Real.exp (-(b * t)) :=
          mul_le_mul_of_nonneg_right hl2 (Real.exp_pos _).le
      _ = g t := by
          simp only [hg]
          rw [mul_assoc, ← Real.exp_add, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  have hgI : IntegrableOn g (Ioi 1) := by
    have h := integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 1
    exact h.const_mul _
  have hfI : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
    refine hgI.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _)]
      exact hdom t ht
  refine le_trans (setIntegral_mono_on hfI hgI measurableSet_Ioi hdom) (le_of_eq ?_)
  simp only [hg]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(b / 2) < 0) 1]
  have e2 : Real.exp (-b) = Real.exp (-(b / 2)) * Real.exp (-(b / 2) * 1) := by
    rw [← Real.exp_add]; ring_nf
  rw [e2]
  field_simp
  ring

theorem exp_neg_one_le : Real.exp (-1) ≤ 3 / 8 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

theorem wbound (b b0 : ℝ) (hb0 : 0 < b0) (h : b0 ≤ b) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ (3 / 2) / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2)) := by
  have hb : 0 < b := lt_of_lt_of_le hb0 h
  have h1 := logexp_weight_le3 b hb
  have h2 := env_num b b0 hb0 h
  have h3 := exp_neg_one_le
  have he : 0 ≤ 4 * Real.exp (-b) / b ^ 2 := by positivity
  have e : 4 * Real.exp (-1) * Real.exp (-b) / b ^ 2 = Real.exp (-1) * (4 * Real.exp (-b) / b ^ 2) := by ring
  rw [e] at h1
  have hq : 0 < b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2) := by positivity
  calc _ ≤ Real.exp (-1) * (4 * Real.exp (-b) / b ^ 2) := h1
    _ ≤ (3 / 8) * (4 / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2))) :=
        mul_le_mul h3 h2 he (by norm_num)
    _ = (3 / 2) / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2)) := by ring

theorem cE13_bounds :
    (854 / 10000 : ℝ) ≤ 2 * Real.pi / Real.sqrt 5408 ∧ 2 * Real.pi / Real.sqrt 5408 ≤ 855 / 10000 := by
  have hs1 : (7353 / 100 : ℝ) ≤ Real.sqrt 5408 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 5408 ≤ 7354 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 5408 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-! ### the certificate: head ≥ 5 at K = 100, tail ≤ 2 -/

theorem head_cert (c : ℝ) (hc1 : 854 / 10000 ≤ c) (hc2 : c ≤ 855 / 10000) :
    (5 : ℝ) ≤ ∑ k ∈ Finset.range 100, ((E13Q.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => ((E13Q.LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have ha : ∀ k, a k = (c13F (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v9, v25, v29, v41, v45, v49, v61, v89, v97⟩ := cF_values
  -- weight bounds
  have Wb : ∀ k : ℕ, ∀ u : ℝ, ((k : ℝ) + 1) * (854 / 10000) = u → w k ≤ (3 / 2) / (u ^ 2 * (1 + u + u ^ 2 / 2)) := by
    intro k u hu
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := wbound (c * (k + 1)) u (by rw [← hu]; positivity) (by rw [← hu]; nlinarith)
    simpa [hwdef] using this
  have W0 : 10 ≤ w 0 := by
    have h := logexp_weight_ge (c * ((0 : ℕ) + 1)) 4 (by positivity) (by norm_num)
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    have hl2 := Real.log_two_gt_d9
    have hl : (1386 / 1000 : ℝ) < Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have hE : 1 - 4 * c ≤ Real.exp (-(c * 4)) := by
      have := Real.add_one_le_exp (-(c * 4)); linarith
    have hpos : (0 : ℝ) < 1 - 4 * c := by linarith
    have key : 10 ≤ Real.log 4 * Real.exp (-(c * 4)) / c := by
      rw [le_div_iff₀ hc]
      nlinarith [mul_le_mul hl.le hE hpos.le (by linarith : (0 : ℝ) ≤ Real.log 4)]
    simpa [hwdef] using le_trans key h
  have W8 : w 8 ≤ 1231 / 1000 := le_trans (Wb 8 _ rfl) (by norm_num)
  have W24 : w 24 ≤ 61 / 1000 := le_trans (Wb 24 _ rfl) (by norm_num)
  have W28 : w 28 ≤ 374 / 10000 := le_trans (Wb 28 _ rfl) (by norm_num)
  have W40 : w 40 ≤ 116 / 10000 := le_trans (Wb 40 _ rfl) (by norm_num)
  have W44 : w 44 ≤ 84 / 10000 := le_trans (Wb 44 _ rfl) (by norm_num)
  have W48 : w 48 ≤ 62 / 10000 := le_trans (Wb 48 _ rfl) (by norm_num)
  have W60 : w 60 ≤ 28 / 10000 := le_trans (Wb 60 _ rfl) (by norm_num)
  have W88 : w 88 ≤ 7 / 10000 := le_trans (Wb 88 _ rfl) (by norm_num)
  have W96 : w 96 ≤ 6 / 10000 := le_trans (Wb 96 _ rfl) (by norm_num)
  set L : ℕ → ℝ := fun k => if k = 0 then w 0 else if k = 8 then -3 * w 8 else if k = 24 then -1 * w 24
    else if k = 28 then -10 * w 28 else if k = 40 then -10 * w 40 else if k = 44 then -6 * w 44
    else if k = 48 then -7 * w 48 else if k = 60 then -10 * w 60 else if k = 88 then -10 * w 88
    else if k = 96 then -18 * w 96 else 0 with hL
  have hterm : ∀ k ∈ Finset.range 100, L k ≤ a k * w k := by
    intro k hk
    have hk100 : k < 100 := Finset.mem_range.mp hk
    simp only [hL]
    by_cases e0 : k = 0
    · subst e0; rw [ha]; simp [v1]
    by_cases e8 : k = 8
    · subst e8; rw [ha]; simp [v9]
    by_cases e24 : k = 24
    · subst e24; rw [ha]; simp [v25]
    by_cases e28 : k = 28
    · subst e28; rw [ha]; simp [v29]
    by_cases e40 : k = 40
    · subst e40; rw [ha]; simp [v41]
    by_cases e44 : k = 44
    · subst e44; rw [ha]; simp [v45]
    by_cases e48 : k = 48
    · subst e48; rw [ha]; simp [v49]
    by_cases e60 : k = 60
    · subst e60; rw [ha]; simp [v61]
    by_cases e88 : k = 88
    · subst e88; rw [ha]; simp [v89]
    by_cases e96 : k = 96
    · subst e96; rw [ha]; simp [v97]
    simp only [e0, e8, e24, e28, e40, e44, e48, e60, e88, e96, if_false]
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cF_nonneg (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hLsum : ∑ k ∈ Finset.range 100, L k = w 0 - 3 * w 8 - w 24 - 10 * w 28 - 10 * w 40 - 6 * w 44
      - 7 * w 48 - 10 * w 60 - 10 * w 88 - 18 * w 96 := by
    simp [hL, Finset.sum_range_succ]; ring
  have := Finset.sum_le_sum hterm
  rw [hLsum] at this
  show (5 : ℝ) ≤ ∑ k ∈ Finset.range 100, a k * w k
  linarith

theorem tail_cert (c : ℝ) (hc1 : 854 / 10000 ≤ c) (hc2 : c ≤ 855 / 10000) :
    ∀ M, ∑ n ∈ Finset.range M, |((E13Q.LFunction (n + 100 + 1) : ℤ) : ℝ)| *
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 100 : ℕ) + 1) * t)) ≤ 2 := by
  have hc : 0 < c := by linarith
  set a : ℕ → ℝ := fun k => ((E13Q.LFunction (k + 1) : ℤ) : ℝ) with hadef
  have ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have := E13_abs_le_sq (k + 1)
    have h' : |((E13Q.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast this
    simpa using h'
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrq : r ≤ 1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2) := by
    refine le_trans (expneg_le_quad c hc.le) ?_
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hr1 : r < 1 := lt_of_le_of_lt hrq (by norm_num)
  have hC : 4 / c ^ 2 ≤ 4 / (854 / 10000) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  intro M
  have hgeo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  calc ∑ n ∈ Finset.range M, |((E13Q.LFunction (n + 100 + 1) : ℤ) : ℝ)| *
        ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 100 : ℕ) + 1) * t))
      ≤ ∑ n ∈ Finset.range M, (4 / c ^ 2) * r ^ 101 * r ^ n := by
        refine Finset.sum_le_sum fun n _ => ?_
        have := w1_env a c hc ha (n + 100)
        refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_))
        · simp only [hadef]
        · rw [hr, mul_assoc, ← pow_add]; ring_nf
    _ = (4 / c ^ 2) * r ^ 101 * ∑ n ∈ Finset.range M, r ^ n := by rw [Finset.mul_sum]
    _ ≤ (4 / c ^ 2) * r ^ 101 * (1 - r)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact hgeo.sum_le_tsum _ (fun n _ => pow_nonneg hr0 n)
    _ ≤ (4 / (854 / 10000) ^ 2) * (1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2)) ^ 101 *
          (1 - 1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2))⁻¹ := by
        have h1 : (1 - 1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2) : ℝ) ≤ 1 - r := by linarith
        have hpos : (0 : ℝ) < 1 - 1 / (1 + 854 / 10000 + (854 / 10000) ^ 2 / 2) := by norm_num
        gcongr
    _ ≤ 2 := by norm_num

end E13Cert

open E13Cert in
/-- THE E13 KERNEL + CERTIFICATE HALF, frozen statement, y² = x³ − 169x (conductor 5408). -/
theorem E13_kernel_cert (W : WeierstrassCurve ℚ) (hW : W = ⟨0, 0, 0, -169, 0⟩) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ) (K : ℕ) (lo T : ℝ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) ∧
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) ∧
      (∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo := by
  subst hW
  obtain ⟨d, hd, hdec⟩ := Fr13_decay
  obtain ⟨hc1, hc2⟩ := cE13_bounds
  refine ⟨Fr13, 5408, 1 / 52, 2 * Real.pi / Real.sqrt 5408, d, fun s => (2704 : ℂ) ^ (-s) * E13L.G13 s,
    100, 5, 2, by norm_num, by norm_num, by positivity, hd, Fr13_cont, Fr13_FE, hdec, ?_, Gr13_diff, Gr13_one,
    ?_, ?_, ?_, by norm_num⟩
  · intro x hx
    exact Fr13_ser x hx
  · intro s hs
    exact Fr13_match s hs
  · exact head_cert _ hc1 hc2
  · exact tail_cert _ hc1 hc2

#print axioms E13_kernel_cert




/-- FULL RATIONAL 2-TORSION FOR THE WHOLE CONGRUENT FAMILY, any curve W = y² = x³ - n²x with n ≠ 0 over ℚ: the four
    points O, (0,0), (n,0), (-n,0) are distinct and each has order dividing 2 - the T2 input of En_data_gap for every n. -/
theorem En_two_torsion (W : WeierstrassCurve ℚ) (n : ℚ) (hn : n ≠ 0) (hW : W = ⟨0, 0, 0, -(n ^ 2), 0⟩) :
    ∃ T2 : Finset W.toAffine.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
  classical
  subst hW
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have hns : ∀ x : ℚ, x ^ 3 - n ^ 2 * x = 0 → 3 * x ^ 2 - n ^ 2 ≠ 0 →
      (WeierstrassCurve.toAffine (⟨0, 0, 0, -(n ^ 2), 0⟩ : WeierstrassCurve ℚ)).Nonsingular x 0 := by
    intro x hx hd
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; simp; linear_combination -hx, ?_⟩
    left; simp; intro h; apply hd; linear_combination -h
  have hO := hns 0 (by ring) (by simpa using hn2)
  have hP := hns n (by ring) (by intro h; apply hn2; linear_combination h / 2)
  have hM := hns (-n) (by ring) (by intro h; apply hn2; linear_combination h / 2)
  have two_tors : ∀ (x : ℚ) (h : (WeierstrassCurve.toAffine (⟨0, 0, 0, -(n ^ 2), 0⟩ : WeierstrassCurve ℚ)).Nonsingular x 0),
      (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x 0 h) = 0 := by
    intro x h
    rw [two_zsmul]
    have hneg : -(WeierstrassCurve.Affine.Point.some x 0 h) = WeierstrassCurve.Affine.Point.some x 0 h := by
      rw [WeierstrassCurve.Affine.Point.neg_some]; congr 1; simp [WeierstrassCurve.Affine.negY]
    nth_rewrite 2 [← hneg]
    exact add_neg_cancel _
  have hn' : n ≠ -n := by intro h; apply hn; linarith
  refine ⟨{0, .some 0 0 hO, .some n 0 hP, .some (-n) 0 hM}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; simp only [WeierstrassCurve.Affine.Point.some.injEq] at h; exact hn' h.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, WeierstrassCurve.Affine.Point.some.injEq, not_or]
      exact ⟨fun h => hn h.1.symm, fun h => hn (by linarith [h.1])⟩
    · simp
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact zsmul_zero 2
    · exact two_tors 0 hO
    · exact two_tors n hP
    · exact two_tors (-n) hM


section EnRSec
open WeierstrassCurve WeierstrassCurve.Affine

namespace EnR

abbrev Ecn (n : ℚ) : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -(n ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine

variable (n : ℚ)

theorem eqn {x y : ℚ} (h : (Ecn n).Nonsingular x y) : y ^ 2 = x ^ 3 - n ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp at he
  linear_combination he

theorem addX_E (x y : ℚ) (hny : y ≠ (Ecn n).negY x y) :
    (Ecn n).addX x x ((Ecn n).slope x x y y) = ((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x := by
  rw [Affine.addX, Affine.slope_of_Y_ne rfl hny]
  simp only [Affine.negY]
  have hy : y - (-y) ≠ 0 := by
    intro h0; apply hny; simp only [Affine.negY]; linarith
  field_simp
  ring

theorem dbl_step (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (x y : ℚ) (h : (Ecn n).Nonsingular x y)
    (hv : padicValRat 2 x < 0) :
    ∃ (x' y' : ℚ) (h' : (Ecn n).Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have he := eqn n h
  have hy : y ≠ 0 := by
    rintro rfl
    have h3 : padicValRat 2 (x ^ 3) = padicValRat 2 (n ^ 2 * x) := by
      have : x ^ 3 = n ^ 2 * x := by linear_combination -he
      rw [this]
    rw [padicValRat.pow, padicValRat.mul (pow_ne_zero 2 hn0) hx0, padicValRat.pow, hn] at h3
    push_cast at h3; linarith
  have hny : y ≠ (Ecn n).negY x y := by
    simp only [Affine.negY]; intro h'; apply hy; linarith
  have hd := Point.add_self_of_Y_ne (h₁ := h) hny
  refine ⟨_, _, _, hd, ?_⟩
  rw [addX_E n x y hny]
  exact dbl_v2' n x y hn0 hn hy he hv

theorem chain (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (x0 y0 : ℚ) (h0 : (Ecn n).Nonsingular x0 y0)
    (hv0 : padicValRat 2 x0 < 0) (k : ℕ) :
    ∃ (x y : ℚ) (h : (Ecn n).Nonsingular x y),
      (2 ^ k) • (Point.some x0 y0 h0) = Point.some x y h ∧ padicValRat 2 x = padicValRat 2 x0 - 2 * k := by
  induction k with
  | zero => exact ⟨x0, y0, h0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, y, h, hk, hv⟩ := ih
    obtain ⟨x', y', h', hd, hv'⟩ := dbl_step n hn0 hn x y h (by rw [hv]; push_cast; linarith)
    refine ⟨x', y', h', ?_, ?_⟩
    · rw [pow_succ, mul_nsmul, two_nsmul, hk, hd]
    · rw [hv', hv]; push_cast; ring

/-- **GENERAL: every point with negative 2-adic x-valuation on y² = x³ − n²x (n a 2-adic unit) has infinite
    order.** -/
theorem infinite_order (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (x0 y0 : ℚ) (h0 : (Ecn n).Nonsingular x0 y0)
    (hv0 : padicValRat 2 x0 < 0) : ∀ z : ℤ, z ≠ 0 → z • (Point.some x0 y0 h0 : (Ecn n).Point) ≠ 0 := by
  intro z hz hzP
  have hfin : IsOfFinAddOrder (Point.some x0 y0 h0 : (Ecn n).Point) :=
    (isOfFinAddOrder_iff_zsmul_eq_zero).2 ⟨z, hz, hzP⟩
  set P : (Ecn n).Point := Point.some x0 y0 h0
  set N := addOrderOf P
  have hN : 0 < N := hfin.addOrderOf_pos
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := Finset.range N) (f := fun k => 2 ^ k % N)
    (by simp) (fun k _ => by simp [Nat.mod_lt _ hN])
  have hpt : (2 ^ a) • P = (2 ^ b) • P := by
    rw [← mod_addOrderOf_nsmul, ← mod_addOrderOf_nsmul (n := 2 ^ b)]
    exact congrArg (· • P) heq
  obtain ⟨xa, ya, ha', hka, hva⟩ := chain n hn0 hn x0 y0 h0 hv0 a
  obtain ⟨xb, yb, hb', hkb, hvb⟩ := chain n hn0 hn x0 y0 h0 hv0 b
  rw [hka, hkb] at hpt
  simp only [Point.some.injEq] at hpt
  rw [hpt.1] at hva
  rw [hva] at hvb
  have : (a : ℤ) = b := by linarith
  exact hab (by exact_mod_cast this)

/-- the gap's point conjunct in the exact form of En_data_gap5, for every odd n with a point of negative
    2-adic x-valuation. -/
theorem En_point_conjunct (W : WeierstrassCurve ℚ) (m : ℚ) (hW : W = ⟨0, 0, 0, -(m ^ 2), 0⟩) (hn0 : m ≠ 0)
    (hn : padicValRat 2 m = 0) (x0 y0 : ℚ) (h0 : W.toAffine.Nonsingular x0 y0) (hv0 : padicValRat 2 x0 < 0) :
    ∃ Pt : W.toAffine.Point, ∀ z : ℤ, z ≠ 0 → z • Pt ≠ 0 := by
  subst hW
  exact ⟨_, infinite_order m hn0 hn x0 y0 h0 hv0⟩

/-! n = 13 (squarefree, 13 % 8 = 5): the point from 13's triangle. -/

theorem v2_13 : padicValRat 2 (13 : ℚ) = 0 := by
  rw [show (13 : ℚ) = ((13 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 13 by norm_num)]

theorem P13_ns : (Ecn 13).Nonsingular (11432100241 / 375584400) (1105240264347961 / 7278825672000) := by
  rw [Affine.nonsingular_iff]
  refine ⟨by rw [Affine.equation_iff]; norm_num, ?_⟩
  left; norm_num

theorem v2_P13 : padicValRat 2 (11432100241 / 375584400 : ℚ) = -4 := by
  have hA : padicValRat 2 (11432100241 : ℚ) = 0 := by
    rw [show (11432100241 : ℚ) = ((11432100241 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 11432100241 by norm_num)]
  have hB : padicValRat 2 (23474025 : ℚ) = 0 := by
    rw [show (23474025 : ℚ) = ((23474025 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 23474025 by norm_num)]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (375584400 : ℚ) = 2 ^ 4 * 23474025 by norm_num, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, hA, hB, h2]
  norm_num

/-- **E13 HAS A POINT OF INFINITE ORDER** (rank of y² = x³ − 169x is at least 1 once Mordell-Weil is in hand). -/
theorem E13_point_infinite_order :
    ∃ Pt : (Ecn 13).Point, ∀ z : ℤ, z ≠ 0 → z • Pt ≠ 0 :=
  ⟨_, infinite_order 13 (by norm_num) v2_13 _ _ P13_ns (by rw [v2_P13]; norm_num)⟩

end EnR



/-! Round 4: torsion of y² = x³ − n²x (n a 2-adic unit) is only the 2-torsion - every point with y ≠ 0 has
    infinite order (doubling lands at v₂(x) ≤ -2, then the 2-adic chain). -/
namespace EnR
open WeierstrassCurve WeierstrassCurve.Affine

theorem v2_double_neg (n x y : ℚ) (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (hv : 0 ≤ padicValRat 2 x) :
    padicValRat 2 (((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x) < 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy
    have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hid : ((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x = (x ^ 2 + n ^ 2) ^ 2 / (4 * y ^ 2) := by
    field_simp
    rw [h]; ring
  rw [hid]
  have hu0 : x ^ 2 + n ^ 2 ≠ 0 := by positivity
  have hw0 : x ^ 2 - n ^ 2 ≠ 0 := by
    intro hw; apply hy
    have : y ^ 2 = 0 := by rw [h]; linear_combination x * hw
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hA : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by rw [padicValRat.pow]; push_cast; rfl
  have hB : padicValRat 2 (n ^ 2) = 0 := by rw [padicValRat.pow, hn]; norm_num
  have hy2 : padicValRat 2 (y ^ 2) = padicValRat 2 x + padicValRat 2 (x ^ 2 - n ^ 2) := by
    rw [show y ^ 2 = x * (x ^ 2 - n ^ 2) by rw [h]; ring, padicValRat.mul hx0 hw0]
  have hyev : padicValRat 2 (y ^ 2) = 2 * padicValRat 2 y := by rw [padicValRat.pow]; push_cast; ring
  have hfinal : padicValRat 2 ((x ^ 2 + n ^ 2) ^ 2 / (4 * y ^ 2)) =
      2 * padicValRat 2 (x ^ 2 + n ^ 2) - 2 - padicValRat 2 (y ^ 2) := by
    rw [padicValRat.div (pow_ne_zero 2 hu0) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)),
      padicValRat.pow, padicValRat.mul (by norm_num) (pow_ne_zero 2 hy), v2_four']
    push_cast; ring
  rw [hfinal]
  rcases lt_or_eq_of_le hv with hpos | hzero
  · have ha : padicValRat 2 (x ^ 2 + n ^ 2) = 0 := by
      rw [add_comm]
      exact (padicValRat.add_eq_of_lt (by rw [add_comm]; exact hu0) (pow_ne_zero 2 hn0) (pow_ne_zero 2 hx0)
        (by rw [hA, hB]; linarith)).trans hB
    have hb : padicValRat 2 (x ^ 2 - n ^ 2) = 0 := by
      have hne : -(n ^ 2) + x ^ 2 ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact hw0
      have hB' : padicValRat 2 (-(n ^ 2)) = 0 := by rw [padicValRat.neg, hB]
      rw [sub_eq_add_neg, add_comm]
      exact (padicValRat.add_eq_of_lt hne (neg_ne_zero.mpr (pow_ne_zero 2 hn0)) (pow_ne_zero 2 hx0)
        (by rw [hA, hB']; linarith)).trans hB'
    rw [hy2, ha, hb]; linarith
  · have hvx : padicValRat 2 x = 0 := hzero.symm
    have hsum : (x ^ 2 + n ^ 2) + (x ^ 2 - n ^ 2) = 2 * x ^ 2 := by ring
    have hs0 : (x ^ 2 + n ^ 2) + (x ^ 2 - n ^ 2) ≠ 0 := by
      rw [hsum]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hx0)
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
    have hsv : padicValRat 2 ((x ^ 2 + n ^ 2) + (x ^ 2 - n ^ 2)) = 1 := by
      rw [hsum, padicValRat.mul (by norm_num) (pow_ne_zero 2 hx0), hA, hvx, h2]; norm_num
    have ha0 : 0 ≤ padicValRat 2 (x ^ 2 + n ^ 2) := by
      have := padicValRat.min_le_padicValRat_add (p := 2) hu0
      rw [hA, hB, hvx] at this; simpa using this
    obtain ⟨k, hk⟩ : ∃ k : ℤ, padicValRat 2 (x ^ 2 - n ^ 2) = 2 * k := ⟨padicValRat 2 y, by
      rw [← hyev, hy2, hvx, zero_add]⟩
    rw [hy2, hvx]
    by_cases hab : padicValRat 2 (x ^ 2 + n ^ 2) = padicValRat 2 (x ^ 2 - n ^ 2)
    · have hle := padicValRat.min_le_padicValRat_add (p := 2) hs0
      rw [hsv, hab, min_self] at hle
      omega
    · have heq := padicValRat.add_eq_min (p := 2) hs0 hu0 hw0 hab
      rw [hsv] at heq
      rcases le_total (padicValRat 2 (x ^ 2 + n ^ 2)) (padicValRat 2 (x ^ 2 - n ^ 2)) with hle | hle
      · rw [min_eq_left hle] at heq; omega
      · rw [min_eq_right hle] at heq; omega

/-- **GENERAL: on y² = x³ − n²x (n a nonzero 2-adic unit) EVERY rational point with y ≠ 0 has infinite order.** -/
theorem nontorsion_of_y_ne (n : ℚ) (hn0 : n ≠ 0) (hn : padicValRat 2 n = 0) (x y : ℚ)
    (h : (Ecn n).Nonsingular x y) (hy : y ≠ 0) :
    ∀ z : ℤ, z ≠ 0 → z • (Point.some x y h : (Ecn n).Point) ≠ 0 := by
  by_cases hv : padicValRat 2 x < 0
  · exact infinite_order n hn0 hn x y h hv
  push_neg at hv
  have he := eqn n h
  have hny : y ≠ (Ecn n).negY x y := by
    simp only [Affine.negY]; intro h'; apply hy; linarith
  obtain ⟨x', y', h', hd', hv'⟩ : ∃ (x' y' : ℚ) (h' : (Ecn n).Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ padicValRat 2 x' < 0 :=
    ⟨_, _, _, Point.add_self_of_Y_ne (h₁ := h) hny, by
      rw [addX_E n x y hny]; exact v2_double_neg n x y hn0 hn hy he hv⟩
  have hinf := infinite_order n hn0 hn x' y' h' hv'
  intro z hz hzP
  apply hinf z hz
  rw [← hd', zsmul_add, hzP, add_zero]

/-- the gap's point conjunct from ANY rational point with y ≠ 0. -/
theorem En_point_of_y_ne (W : WeierstrassCurve ℚ) (m : ℚ) (hW : W = ⟨0, 0, 0, -(m ^ 2), 0⟩) (hn0 : m ≠ 0)
    (hn : padicValRat 2 m = 0) (x0 y0 : ℚ) (h0 : W.toAffine.Nonsingular x0 y0) (hy : y0 ≠ 0) :
    ∃ Pt : W.toAffine.Point, ∀ z : ℤ, z ≠ 0 → z • Pt ≠ 0 := by
  subst hW
  exact ⟨_, nontorsion_of_y_ne m hn0 hn x0 y0 h0 hy⟩

end EnR


end EnRSec

namespace E13Desc

open WeierstrassCurve

namespace E13R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -169, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -169, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := by unfold E; infer_instance

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 13 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E] at he
  linear_combination he

end E13R

namespace E13R
open WeierstrassCurve WeierstrassCurve.Affine

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 13) (h3 : r3 ^ 2 = r1 ^ 2 + 13)
    (hns : E.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
  have h12 : r1 + r2 ≠ 0 := by
    intro h; have : r2 = -r1 := by linarith
    rw [this] at h2; nlinarith
  have h13 : r1 + r3 ≠ 0 := by
    intro h; have : r3 = -r1 := by linarith
    rw [this] at h3; nlinarith
  have h23 : r2 + r3 ≠ 0 := by
    intro h; have : r3 = -r2 := by linarith
    rw [this] at h3; nlinarith
  set xQ := r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3 with hxQ
  set yQ := (r1 + r2) * (r1 + r3) * (r2 + r3) with hyQdef
  have hyQ : yQ ≠ 0 := mul_ne_zero (mul_ne_zero h12 h13) h23
  -- Q on the curve: yQ² = xQ³ − 169 xQ
  have hcurve : yQ ^ 2 = xQ ^ 3 - 169 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 13)) * h2 + (xQ * (xQ - 13) + xQ * (r2 ^ 2 - (r1 ^ 2 - 13))) * h3
  have heq : E.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E]; linear_combination hcurve
  have hQ : E.Nonsingular xQ yQ := (E.equation_iff_nonsingular).1 heq
  -- the tangent slope at Q is r1 + r2 + r3
  have hslope : (3 * xQ ^ 2 - 169) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 13) * h2 + (-2 * xQ + 13 - (r2 ^ 2 - (r1 ^ 2 - 13))) * h3
  have hny : yQ ≠ E.negY xQ yQ := by
    simp only [E, Affine.negY]; intro h; apply hyQ; linarith
  refine ⟨Point.some xQ yQ hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hny]
  have hl : E.slope xQ xQ yQ yQ = r1 + r2 + r3 := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    rw [div_eq_iff (by intro h; apply hyQ; linarith)]
    linear_combination hslope
  congr 1
  · rw [Affine.addX, hl]; simp only [E, hxQ]
    first | linear_combination h2 + h3 | linear_combination -h2 - h3
  · rw [Affine.addY, Affine.negAddY, Affine.addX, hl]; simp only [E, Affine.negY, hxQ, hyQdef]
    first | linear_combination (-(r1 + r2 + r3)) * h2 + (-(r1 + r2 + r3)) * h3 | linear_combination (r1 + r2 + r3) * h2 + (r1 + r2 + r3) * h3

/-- B2 kernel direction: x, x−13, x+13 squares ⇒ P ∈ 2E. -/
theorem halve (x y : ℚ) (h : E.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 13) (hr3 : r3 ^ 2 = x + 13) :
    ∃ Q : E.Point, Q + Q = Point.some x y h := by
  have he := eqn h
  have hy2 : y ^ 2 = (r1 * r2 * r3) ^ 2 := by rw [he]; rw [mul_pow, mul_pow, hr1, hr2, hr3]; ring
  have hsq : y = r1 * r2 * r3 ∨ y = -(r1 * r2 * r3) := sq_eq_sq_iff_eq_or_eq_neg.1 hy2
  subst hr1
  rcases hsq with hy | hy
  · subst hy
    exact halve_core r1 r2 r3 (by rw [hr2]) (by rw [hr3]) h
  · have hy' : y = (-r1) * r2 * r3 := by rw [hy]; ring
    subst hy'
    have := halve_core (-r1) r2 r3 (by rw [hr2]; ring) (by rw [hr3]; ring) (by simpa using h)
    simpa using this

end E13R

theorem chord_vieta (n x1 y1 x2 y2 : ℚ) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2) :
    let l := (y1 - y2) / (x1 - x2)
    let ν := y1 - l * x1
    let x3 := l ^ 2 - x1 - x2
    x1 * x2 * x3 = ν ^ 2 ∧ (x1 - n) * (x2 - n) * (x3 - n) = (l * n + ν) ^ 2 := by
  intro l ν x3
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  -- key: y2 = l*x2 + ν as well
  have hy2 : y2 = l * x2 + ν := by simp only [ν, l]; field_simp; ring
  -- the cubic minus the line square has roots x1, x2, x3
  have key : ∀ t : ℚ, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 = (t - x1) * (t - x2) * (t - x3) := by
    intro t
    -- compare coefficients: degree-2 coefficient gives x3; the rest from h1, h2
    have e1 : x1 ^ 3 - n ^ 2 * x1 - (l * x1 + ν) ^ 2 = 0 := by
      have : l * x1 + ν = y1 := by simp only [ν]; ring
      rw [this, ← h1]; ring
    have e2 : x2 ^ 3 - n ^ 2 * x2 - (l * x2 + ν) ^ 2 = 0 := by rw [← hy2, ← h2]; ring
    -- the polynomial P(t) - (t-x1)(t-x2)(t-x3) is of degree ≤ 1 (cubic and quadratic terms cancel)
    -- and vanishes at x1, x2 with x1 ≠ x2, hence identically
    have lin : ∀ t, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 - (t - x1) * (t - x2) * (t - x3) =
        (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * t + (-(ν ^ 2) + x1 * x2 * x3) := by
      intro t; simp only [x3]; ring
    have hA := lin x1
    have hB := lin x2
    rw [e1] at hA; rw [e2] at hB
    simp only [sub_self, mul_zero, zero_mul, sub_zero] at hA hB
    have hc : -(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0 := by
      have := hA.symm.trans hB
      have h' : (-(n ^ 2) - 2 * l * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
        linear_combination this
      rcases mul_eq_zero.mp h' with h | h
      · exact h
      · exact absurd h hd
    have hc0 : -(ν ^ 2) + x1 * x2 * x3 = 0 := by rw [hc, zero_mul, zero_add] at hA; linarith
    have := lin t
    rw [hc, hc0, zero_mul, zero_add] at this
    linarith
  constructor
  · have := key 0; ring_nf at this ⊢; linarith
  · have := key n; ring_nf at this ⊢; linarith

theorem card_quot_two_le_of_descent {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (δ : G →+ H) (hker : δ.ker = (zsmulAddGroupHom (α := G) 2).range)
    (S : Finset H) (himg : ∀ g, δ g ∈ S) :
    Nat.card (G ⧸ (zsmulAddGroupHom (α := G) 2).range) ≤ S.card := by
  classical
  rw [← hker]
  -- G / ker δ ≃ range δ ⊆ S
  have e := QuotientAddGroup.quotientKerEquivRange δ
  rw [Nat.card_congr e.toEquiv]
  have hsub : (δ.range : Set H) ⊆ (S : Set H) := by
    rintro _ ⟨g, rfl⟩; exact himg g
  calc Nat.card δ.range = Nat.card (δ.range : Set H) := rfl
    _ ≤ Nat.card (S : Set H) := Nat.card_mono (S.finite_toSet) hsub
    _ = S.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

namespace E13R
open WeierstrassCurve WeierstrassCurve.Affine

theorem double_squares (x y : ℚ) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 169) / (2 * y)) ^ 2 ∧
      x3 - 13 = ((x ^ 2 - 26 * x - 169) / (2 * y)) ^ 2 ∧
      x3 + 13 = ((x ^ 2 + 26 * x - 169) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E.slope x x y y = (3 * x ^ 2 - 169) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    congr 1 <;> ring
  have hX : E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 169) / (2 * y)) ^ 2 - 2 * x := by
    rw [Affine.addX, hl]; simp [E]; ring
  rw [hX]
  have h2y : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  have gen : ∀ a b c : ℚ, a ^ 2 - 8 * x * y ^ 2 + 4 * c * y ^ 2 = b ^ 2 →
      (a / (2 * y)) ^ 2 - 2 * x + c = (b / (2 * y)) ^ 2 := by
    intro a b c hab
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 h2y)]
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    linear_combination hab
  refine ⟨?_, ?_, ?_⟩
  · have := gen (3 * x ^ 2 - 169) (x ^ 2 + 169) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 169) (x ^ 2 - 26 * x - 169) (-13)
      (by linear_combination (-(8 * x + 52)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 169) (x ^ 2 + 26 * x - 169) 13
      (by linear_combination (-(8 * x - 52)) * he)
    linear_combination this

end E13R

namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E13R.E.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-169) else sq x, if x = 13 then sq 338 else sq (x - 13))
end E13D

namespace E13D

theorem sq_mul (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq (a * b) = sq a + sq b := by
  unfold sq
  rw [dif_neg (mul_ne_zero ha hb), dif_neg ha, dif_neg hb, ← ofMul_mul, ← QuotientGroup.mk_mul]
  congr 2
  ext; simp

theorem sq_pow_two (s : ℚ) (hs : s ≠ 0) : sq (s ^ 2) = 0 := by
  unfold sq
  rw [dif_neg (pow_ne_zero 2 hs)]
  show Additive.ofMul _ = Additive.ofMul 1
  congr 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 s hs, by ext; simp⟩

theorem sq_self_add (a : ℚ) (ha : a ≠ 0) : sq a + sq a = 0 := by
  rw [← sq_mul a a ha ha, ← pow_two]; exact sq_pow_two a ha

/-- the generic chord step of δ in one coordinate: abc = s² ⇒ [c] = [a] + [b]. -/
theorem sq_chord (a b c s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a * b * c = s ^ 2) :
    sq c = sq a + sq b := by
  have hs : s ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
    rcases h with (h | h) | h <;> contradiction
  have h0 : sq a + sq b + sq c = 0 := by
    rw [← sq_mul a b ha hb, ← sq_mul (a * b) c (mul_ne_zero ha hb) hc, h]
    exact sq_pow_two s hs
  have hab := sq_self_add a ha
  have hbb := sq_self_add b hb
  have hsum : sq a + sq b + (sq a + sq b) = 0 := by
    calc sq a + sq b + (sq a + sq b) = (sq a + sq a) + (sq b + sq b) := by abel
      _ = 0 := by rw [hab, hbb, add_zero]
  calc sq c = -(sq a + sq b) := eq_neg_of_add_eq_zero_right h0
    _ = sq a + sq b := neg_eq_of_add_eq_zero_right hsum

end E13D

namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine

theorem five_not_square (r : ℚ) : r ^ 2 ≠ 13 := by
  intro h
  have : IsSquare (13 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  first
  | (rw [Rat.isSquare_iff]; decide)
  | (rw [Rat.isSquare_iff]; norm_num)
  | (intro hs
     have hirr := Nat.prime_thirteen.irrational_sqrt
     obtain ⟨q, hq⟩ := hs
     apply hirr
     refine ⟨|q|, ?_⟩
     rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
     congr 1
     have : ((13 : ℚ) : ℝ) = ((q * q : ℚ) : ℝ) := by rw [hq]
     push_cast at this ⊢; rw [this]; ring)


theorem δ_self (x y : ℚ) (h : E13R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx13 : x ≠ 13) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx13, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx13))

/-- doubling: δ(2P) = 0 = δP + δP (generic x). -/
theorem δ_double (x y : ℚ) (h : E13R.E.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx13 : x ≠ 13) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx13]
  obtain ⟨x3, y3, h3, hsum, e0, e13, -⟩ := E13R.double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n13 : x3 ≠ 13 := by
    intro h13; rw [e0] at h13; exact five_not_square _ h13
  have n13' : x3 - 13 ≠ 0 := sub_ne_zero.2 n13
  simp only [δfun, if_neg n0, if_neg n13]
  have z0 : (x ^ 2 + 169) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z13 : (x ^ 2 - 26 * x - 169) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e13; simp at e13; exact n13' e13
  rw [e13, e0, sq_pow_two _ z0, sq_pow_two _ z13]; rfl

/-- inverse pair: δ(P + (-P)) = δ 0 = 0 = δP + δ(-P) (generic x). -/
theorem δ_neg_pair (x y : ℚ) (h : E13R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx13 : x ≠ 13) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx13, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx13))).symm

end E13D

namespace E13D

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha13 : a ≠ 13) (hb13 : b ≠ 13)
    (hab : a * b = -169) (ht : (a - 13) * (b - 13) * (-13) = t ^ 2) :
    ((sq (-169), sq (-13)) : Q2 × Q2) = (sq a, sq (a - 13)) + (sq b, sq (b - 13)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-169) 169 ha hb (by norm_num) ?_) ?_
  · show a * b * (-169) = 169 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha13) (sub_ne_zero.2 hb13) (by norm_num) ht

end E13D



/- /solve#6 step 19 kbk r1: the (13,0) chord class identity (twin of δ_origin_classes):
(x1-13)(x2-13) = 338 (n_chord_vieta, n = 13) ⇒ δ(13,0) = (sq 13, sq 338) = δP1 + δP2. -/
namespace E13D

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha13 : a ≠ 13) (hb13 : b ≠ 13)
    (hab : (a - 13) * (b - 13) = 338) (hs : a * b * 13 = s ^ 2) :
    ((sq 13, sq 338) : Q2 × Q2) = (sq a, sq (a - 13)) + (sq b, sq (b - 13)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 13 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 338 338 (sub_ne_zero.2 ha13) (sub_ne_zero.2 hb13) (by norm_num)
    (by rw [hab]; norm_num)

end E13D

theorem origin_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * x2 = y2 * x1) : x1 * x2 = -n ^ 2 := by
  set l := y1 / x1 with hl
  have hy1 : y1 = l * x1 := by rw [hl]; field_simp
  have hy2 : y2 = l * x2 := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff hx1]; linear_combination -hcol
  have q1 : x1 ^ 2 - l ^ 2 * x1 - n ^ 2 = 0 := by
    have : x1 * (x1 ^ 2 - l ^ 2 * x1 - n ^ 2) = 0 := by rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx1
    · exact h
  have q2 : x2 ^ 2 - l ^ 2 * x2 - n ^ 2 = 0 := by
    have : x2 * (x2 ^ 2 - l ^ 2 * x2 - n ^ 2) = 0 := by rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx2
    · exact h
  have hsum : l ^ 2 = x1 + x2 := by
    have : (x1 - x2) * (x1 + x2 - l ^ 2) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination -h
  rw [hsum] at q1
  linear_combination -q1

/-! /solve#6 step 18 GENERAL shot at GAP B2.1a-torsion, the (n,0) twin: a line through (n,0) meets
y² = x³ − n²x again at x1, x2 with (x1 − n)(x2 − n) = 2n² (every congruent curve, every field). -/

theorem n_chord_vieta {F : Type*} [Field F] (n x1 y1 x2 y2 : F) (hx : x1 ≠ x2)
    (hx1 : x1 ≠ n) (hx2 : x2 ≠ n)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2)
    (hcol : y1 * (x2 - n) = y2 * (x1 - n)) : (x1 - n) * (x2 - n) = 2 * n ^ 2 := by
  have d1 : x1 - n ≠ 0 := sub_ne_zero.2 hx1
  have d2 : x2 - n ≠ 0 := sub_ne_zero.2 hx2
  set l := y1 / (x1 - n) with hl
  have hy1 : y1 = l * (x1 - n) := by rw [hl]; field_simp
  have hy2 : y2 = l * (x2 - n) := by
    rw [hl, div_mul_eq_mul_div, eq_div_iff d1]; linear_combination -hcol
  have q1 : (x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2 = 0 := by
    have : (x1 - n) * ((x1 - n) ^ 2 + (3 * n - l ^ 2) * (x1 - n) + 2 * n ^ 2) = 0 := by
      rw [hy1] at h1; linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d1
    · exact h
  have q2 : (x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2 = 0 := by
    have : (x2 - n) * ((x2 - n) ^ 2 + (3 * n - l ^ 2) * (x2 - n) + 2 * n ^ 2) = 0 := by
      rw [hy2] at h2; linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h d2
    · exact h
  have hsum : 3 * n - l ^ 2 = -((x1 - n) + (x2 - n)) := by
    have : (x1 - x2) * ((x1 - n) + (x2 - n) + (3 * n - l ^ 2)) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx
    · linear_combination h
  rw [hsum] at q1
  linear_combination -q1


namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δfun_some (x y : ℚ) (h : E13R.E.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-169) else sq x, if x = 13 then sq 338 else sq (x - 13)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E13R.E.Nonsingular x1 y1) (h2 : E13R.E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a13 : x1 ≠ 13) (b0 : x2 ≠ 0) (b13 : x2 ≠ 13) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E13R.E.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E13R.E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E13R.E.addX x1 x2 (E13R.E.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E13R.E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 13 x1 y1 x2 y2 hx (E13R.eqn h1) (E13R.eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a13, if_neg b0, if_neg b13, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c13 : x3 ≠ 13 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c13]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 13 x1 y1 x2 y2 hx a0 b0 (E13R.eqn h1) (E13R.eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 13 + (y1 - l * x1)) a0 b0 a13 b13 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c13 : x3 = 13
    · rw [if_neg c0, if_pos c13, c13]
      rw [c13] at A B
      have hν : l * 13 + (y1 - l * x1) = 0 := by
        have : (l * 13 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 13) = y2 * (x1 - 13) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 13 x1 y1 x2 y2 hx a13 b13 (E13R.eqn h1) (E13R.eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a13 b13 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c13]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a13) (sub_ne_zero.2 b13) (sub_ne_zero.2 c13) B)

end E13D



/- /solve#6 step 21 (/winner) push: δ_add with the 2-torsion point T0 = (0,0) as a summand
(P generic, y ≠ 0): P + T0 = (-169/x, ·) and δ(P + T0) = δP + δT0. -/
namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_origin (x y : ℚ) (h : E13R.E.Nonsingular x y) (h0 : E13R.E.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a13 : x ≠ 13) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := E13R.eqn h
  have am13 : x ≠ -13 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E13R.E.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E13R.E.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E13R.E.addX x 0 (E13R.E.slope x 0 y 0) = -169 / x := by
    rw [Affine.addX, hl]; simp [E13R.E]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-169 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c13 : (-169 / x : ℚ) ≠ 13 := by
    intro hc; apply am13; field_simp at hc; linarith
  have c13' : (-169 / x : ℚ) - 13 ≠ 0 := sub_ne_zero.2 c13
  rw [if_neg c0, if_neg c13, if_neg a0, if_neg a13, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 13),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-169) _ 169 a0 (by norm_num) c0 ?_) ?_
  · show x * (-169) * (-169 / x) = 169 ^ 2
    field_simp
  · show sq (-169 / x - 13) = sq (x - 13) + sq (0 - 13)
    rw [show (0 : ℚ) - 13 = -13 by norm_num]
    refine sq_chord (x - 13) (-13) _ (13 * y / x) (sub_ne_zero.2 a13) (by norm_num) c13' ?_
    field_simp
    linear_combination (-13) * he

end E13D

theorem den_is_square (m e n Y : ℤ) (he : 0 < e) (hco : IsCoprime e m)
    (h : Y ^ 2 = e * (m * (m - n * e) * (m + n * e))) : ∃ a : ℤ, e = a ^ 2 := by
  have c1 : IsCoprime e (m - n * e) := by
    rw [show m - n * e = m + e * (-n) by ring]; exact hco.add_mul_left_right (-n)
  have c2 : IsCoprime e (m + n * e) := by
    rw [show m + n * e = m + e * n by ring]; exact hco.add_mul_left_right n
  have hc : IsCoprime e (m * (m - n * e) * (m + n * e)) := (hco.mul_right c1).mul_right c2
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h.symm
  · exact ⟨a, ha⟩
  · exfalso
    have : -a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
    omega

/-! COWBOY R3 (GAP B2.3, δ_image second coordinate): the generic square-class engine, and its use for
x − n: if (m−ne)·(m(m+ne)) = W², m, e coprime, then m − ne = ± g·s² with g ∣ 2n². -/

theorem square_class_of_mul (u V W K : ℤ) (hu : u ≠ 0) (h : W ^ 2 = u * V)
    (hdiv : ∀ g : ℤ, g ∣ u → g ∣ V → g ∣ K) :
    ∃ g s : ℤ, g ∣ K ∧ (u = g * s ^ 2 ∨ u = -(g * s ^ 2)) := by
  have hpos : 0 < Int.gcd u V := Int.gcd_pos_of_ne_zero_left V hu
  obtain ⟨g, m1, R1, hg, hgcd, hm1, hR1⟩ := Int.exists_gcd_one' hpos
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hgu : (g : ℤ) ∣ u := ⟨m1, by rw [hm1]; ring⟩
  have hgV : (g : ℤ) ∣ V := ⟨R1, by rw [hR1]; ring⟩
  have hgK := hdiv g hgu hgV
  have hW : W ^ 2 = (g : ℤ) ^ 2 * (m1 * R1) := by rw [h, hm1, hR1]; ring
  have hgW : (g : ℤ) ∣ W := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨m1 * R1, hW⟩
  obtain ⟨w, hw⟩ := hgW
  have hmR : m1 * R1 = w ^ 2 := by
    have : (g : ℤ) ^ 2 * (m1 * R1) = (g : ℤ) ^ 2 * w ^ 2 := by rw [← hW, hw]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) this
  obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hgcd hmR
  · exact ⟨g, s, hgK, Or.inl (by rw [hm1, hs]; ring)⟩
  · exact ⟨g, s, hgK, Or.inr (by rw [hm1, hs]; ring)⟩

theorem second_class (m n e W : ℤ) (hu : m - n * e ≠ 0) (hco : IsCoprime m e)
    (h : W ^ 2 = (m - n * e) * (m * (m + n * e))) :
    ∃ g s : ℤ, g ∣ 2 * n ^ 2 ∧ (m - n * e = g * s ^ 2 ∨ m - n * e = -(g * s ^ 2)) := by
  refine square_class_of_mul _ _ W _ hu h ?_
  intro g h1 h2
  have hce : IsCoprime (m - n * e) e := by
    rw [show m - n * e = m + (-n) * e by ring]
    exact (IsCoprime.add_mul_right_left_iff).2 hco
  have hge : IsCoprime g e := by
    obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
  have hd : g ∣ 2 * n ^ 2 * e ^ 2 := by
    have : 2 * n ^ 2 * e ^ 2 = m * (m + n * e) - (m - n * e) * (m + 2 * n * e) := by ring
    rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
  exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right hd

/-! COWBOY R4 (GAP B2.3, the cut that makes |image| ≤ 15): the conic u² − 2v² = 13 has NO rational
point (13-adic descent: 2 is not a square mod 13). Kills the class (1, 2) of the 2-descent of E13. -/

theorem mod13_key : ∀ a b : ZMod 13, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem no_int_sol : ∀ (k : ℕ) (U V W : ℤ), W.natAbs = k → U ^ 2 - 2 * V ^ 2 = 13 * W ^ 2 → W = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W hk h
    by_contra hW
    have hz : ((U : ZMod 13)) ^ 2 = 2 * ((V : ZMod 13)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 13)) h
      push_cast at this
      have h13 : ((13 : ℤ) : ZMod 13) = 0 := by decide
      simp only [Int.cast_ofNat] at h13
      rw [show ((13 : ZMod 13)) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this
    obtain ⟨hU, hV⟩ := mod13_key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = 13 * (U1 ^ 2 - 2 * V1 ^ 2) := by
      have h' : (13 : ℤ) * W ^ 2 = 13 * (13 * (U1 ^ 2 - 2 * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have h13W : (13 : ℤ) ∣ W := by
      have : (13 : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := h13W
    have h3 : U1 ^ 2 - 2 * V1 ^ 2 = 13 * W1 ^ 2 := by
      have h' : (13 : ℤ) * (U1 ^ 2 - 2 * V1 ^ 2) = 13 * (13 * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    have hlt : W1.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have : W1.natAbs ≠ 0 := by
        intro h0; apply hW; rw [Int.natAbs_eq_zero.1 h0]; ring
      simp; omega
    have := ih _ hlt U1 V1 W1 rfl h3
    apply hW; rw [this]; ring

theorem no_rat_conic (u v : ℚ) : u ^ 2 - 2 * v ^ 2 ≠ 13 := by
  intro h
  set d : ℤ := (u.den : ℤ) * v.den with hd
  have hd0 : (d : ℚ) ≠ 0 := by rw [hd]; push_cast; exact mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)
  have hu : u * d = (u.num * v.den : ℤ) := by
    rw [hd]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hv : v * d = (v.num * u.den : ℤ) := by
    rw [hd]; push_cast; rw [mul_comm (u.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have key : ((u.num * v.den : ℤ) : ℚ) ^ 2 - 2 * ((v.num * u.den : ℤ) : ℚ) ^ 2 = 13 * (d : ℚ) ^ 2 := by
    rw [← hu, ← hv]; linear_combination (d : ℚ) ^ 2 * h
  have keyZ : (u.num * v.den) ^ 2 - 2 * (v.num * u.den) ^ 2 = 13 * d ^ 2 := by exact_mod_cast key
  have := no_int_sol _ _ _ d rfl keyZ
  exact hd0 (by rw [this]; simp)



/- COWBOY R13 (GAP B2.3 on E13 itself): every affine point with y ≠ 0 has x = g·r² with g ∣ 169 and
x − 13 = g'·r'² with g' ∣ 338 (num/den clearing + den_is_square + square_class_of_mul). -/
namespace E13Img

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 169 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 13 * x.den) * (x.num + 13 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 169 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 169 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 13 * x.den) * (x.num + 13 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 13 * x.den) * (x.num + 13 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem first_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 169 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 169 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 13 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - 13 * e) * (m + 13 * e))) Z 169 hm0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 13 * e) * (m + 13 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 169 * e ^ 2 := by
        have : 169 * e ^ 2 = m * m - (m - 13 * e) * (m + 13 * e) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 m) h3
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hm0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp

theorem second_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 169 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 338 ∧ ∃ r : ℚ, r ≠ 0 ∧ x - 13 = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 13 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  have hu0 : m - 13 * e ≠ 0 := by
    intro h0
    have hx13 : x = 13 := by
      rw [hxe]; have : (m : ℚ) = 13 * e := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    apply hy; have : y ^ 2 = 0 := by rw [h, hx13]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul (m - 13 * e) (e * (m * (m + 13 * e))) Z 338 hu0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 13 * e) e := by
        rw [show m - 13 * e = m + (-13) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 13 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 338 * e ^ 2 := by
        have : 338 * e ^ 2 = m * (m + 13 * e) - (m - 13 * e) * (m + 26 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hu0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hx13e : x - 13 = ((m - 13 * e : ℤ) : ℚ) / e := by
    rw [hxe]; push_cast; field_simp
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx13e, h', hea]; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx13e, h', hea]; push_cast; field_simp

end E13Img

namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

theorem sq169 : sq (169 : ℚ) = sq 1 := by
  rw [show (169 : ℚ) = 1 * 13 ^ 2 by norm_num, sq_scale 1 13 one_ne_zero (by norm_num)]
theorem sqm169 : sq (-169 : ℚ) = sq (-1) := by
  rw [show (-169 : ℚ) = -1 * 13 ^ 2 by norm_num, sq_scale (-1) 13 (by norm_num) (by norm_num)]
theorem sq338 : sq (338 : ℚ) = sq 2 := by
  rw [show (338 : ℚ) = 2 * 13 ^ 2 by norm_num, sq_scale 2 13 (by norm_num) (by norm_num)]
theorem sqm338 : sq (-338 : ℚ) = sq (-2) := by
  rw [show (-338 : ℚ) = -2 * 13 ^ 2 by norm_num, sq_scale (-2) 13 (by norm_num) (by norm_num)]

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 1, sq 13), (sq 1, sq 26), (sq 13, sq 1), (sq 13, sq 2), (sq 13, sq 13), (sq 13, sq 26),
   (sq (-1), sq (-1)), (sq (-1), sq (-2)), (sq (-1), sq (-13)), (sq (-1), sq (-26)),
   (sq (-13), sq (-1)), (sq (-13), sq (-2)), (sq (-13), sq (-13)), (sq (-13), sq (-26))].toFinset

theorem S_card : S.card ≤ 15 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

theorem div169 (g : ℤ) (hg : g ∣ 169) : g = 1 ∨ g = -1 ∨ g = 13 ∨ g = -13 ∨ g = 169 ∨ g = -169 := by
  have hb : g.natAbs ≤ 169 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -169 ≤ g := by omega
  have h2 : g ≤ 169 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

theorem div338 (g : ℤ) (hg : g ∣ 338) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 ∨ g = 13 ∨ g = -13 ∨ g = 26 ∨
    g = -26 ∨ g = 169 ∨ g = -169 ∨ g = 338 ∨ g = -338 := by
  have hb : g.natAbs ≤ 338 := Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.2 hg)
  have h1 : -338 ≤ g := by omega
  have h2 : g ≤ 338 := by omega
  interval_cases g <;> first | omega | (exfalso; revert hg; decide)

set_option maxHeartbeats 4000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 169 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 13)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx13 : x ≠ 13 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hprod : 0 ≤ x * (x - 13) * (x + 13) := by nlinarith [sq_nonneg y]
  have hA : 0 < x → 0 < x - 13 := by
    intro hx; by_contra hc; push_neg at hc
    have : x - 13 < 0 := lt_of_le_of_ne hc (sub_ne_zero.2 hx13)
    have h1 : x * (x - 13) < 0 := mul_neg_of_pos_of_neg hx this
    have h2 : x * (x - 13) * (x + 13) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  have hB : 0 < x - 13 → 0 < x := by intro h; linarith
  obtain ⟨g1, hg1, r1, hr1, hx1⟩ := E13Img.first_coord x y he hy
  obtain ⟨g2, hg2, r2, hr2, hx2⟩ := E13Img.second_coord x y he hy
  have p1 : 0 < r1 ^ 2 := by positivity
  have p2 : 0 < r2 ^ 2 := by positivity
  have g10 : (g1 : ℚ) ≠ 0 := by
    have : g1 ≠ 0 := by rintro rfl; norm_num at hg1
    exact_mod_cast this
  have g20 : (g2 : ℚ) ≠ 0 := by
    have : g2 ≠ 0 := by rintro rfl; norm_num at hg2
    exact_mod_cast this
  rw [hx2, hx1, sq_scale _ _ g10 hr1, sq_scale _ _ g20 hr2]
  rcases div169 g1 hg1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases div338 g2 hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  push_cast at hx1 hx2 ⊢ <;>
  first
  | (simp only [sq169, sqm169, sq338, sqm338, S]; simp; done)
  | (exfalso; have := hA (by rw [hx1]; linarith); rw [hx2] at this; linarith)
  | (exfalso; have := hB (by rw [hx2]; linarith); rw [hx1] at this; linarith)
  | (exfalso; exact no_rat_conic r1 r2 (by linarith))
  | (exfalso; exact no_rat_conic (13 * r1) r2 (by linarith))
  | (exfalso; exact no_rat_conic r1 (13 * r2) (by linarith))
  | (exfalso; exact no_rat_conic (13 * r1) (13 * r2) (by linarith))

end E13D



/- COWBOY R7: GAP B2 CLOSED - δ is a homomorphism on ALL of E13(ℚ), ker δ = 2E, image ⊆ S (15),
hence |E13/2E13| ≤ 15, rank ≤ 1, rank = 1. -/
namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem G_two (w : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) : w * w = 1 := by
  induction w using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, by simp [pow_two]⟩

theorem Q2_two (z : Q2) : z + z = 0 := G_two (Additive.toMul z)

theorem Q2P_two (z : Q2 × Q2) : z + z = 0 := Prod.ext (Q2_two _) (Q2_two _)

theorem sq_zero_imp (q : ℚ) (hq : q ≠ 0) (h : sq q = 0) : ∃ r : ℚ, r ≠ 0 ∧ q = r ^ 2 := by
  unfold sq at h
  rw [dif_neg hq] at h
  have h1 : (QuotientGroup.mk (Units.mk0 q hq) : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) = 1 := h
  rw [QuotientGroup.eq_one_iff] at h1
  obtain ⟨u, hu⟩ := h1
  refine ⟨(u : ℚ), u.ne_zero, ?_⟩
  have := congrArg Units.val hu
  simp at this
  rw [← this]

theorem sq_neg_ne (q : ℚ) (hq : q < 0) : sq q ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp q hq.ne h
  nlinarith [sq_nonneg r]

theorem sq_five_ne : sq (13 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 13 (by norm_num) h
  exact five_not_square r hr.symm

/-- the product rule on explicit nonzero numerals -/
theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E13R.E.negY x 0 = 0 := by simp [E13R.E, Affine.negY]

/-- addition of two points with y = 0 and different x: the third 2-torsion point (x3 = -x1-x2). -/
theorem add_tors (x1 x2 : ℚ) (h1 : E13R.E.Nonsingular x1 0) (h2 : E13R.E.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-169) else sq (-x1 - x2),
       if -x1 - x2 = 13 then sq 338 else sq (-x1 - x2 - 13)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E13R.E.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E13R.E.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E13R.E.addX x1 x2 (E13R.E.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E13R.E]
  rw [hX]

end E13D


/- COWBOY R8: δ is a homomorphism on all of E13(ℚ); ker = 2E; image ⊆ S; GAP B2 CLOSED. -/
namespace E13D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E13R.E.Nonsingular x 0) : x = 0 ∨ x = 13 ∨ x = -13 := by
  have he := E13R.eqn h
  have : x * (x - 13) * (x + 13) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x013 (x y : ℚ) (h : E13R.E.Nonsingular x y) (hx : x = 0 ∨ x = 13) : y = 0 := by
  have he := E13R.eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E13R.E.Nonsingular x1 y1) (h2 : E13R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a13 : x1 ≠ 13) (b0 : x2 ≠ 0) (b13 : x2 ≠ 13) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E13R.eqn h1
    have e2 := E13R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E13R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a13).symm
      · exact δ_double x1 y2 h1 hy0 a0 a13
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E13R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E13R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a13
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a13 b0 b13

theorem δ_add_P_T13 (x y : ℚ) (h : E13R.E.Nonsingular x y) (h13 : E13R.E.Nonsingular 13 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a13 : x ≠ 13) :
    δfun (.some x y h + .some 13 0 h13) = δfun (.some x y h) + δfun (.some 13 0 h13) := by
  have he := E13R.eqn h
  have am13 : x ≠ -13 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d13 : x - 13 ≠ 0 := sub_ne_zero.2 a13
  have p13 : x + 13 ≠ 0 := by intro h'; apply am13; linarith
  have hxy : ¬(x = 13 ∧ y = E13R.E.negY 13 0) := fun h' => a13 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E13R.E.slope x 13 y 0 = (y - 0) / (x - 13) := Affine.slope_of_X_ne a13
  have hX : E13R.E.addX x 13 (E13R.E.slope x 13 y 0) = 13 * (x + 13) / (x - 13) := by
    rw [Affine.addX, hl]; simp [E13R.E]
    rw [div_pow, eq_div_iff d13]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 13) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 13)) * he
  rw [hX]
  have c0 : 13 * (x + 13) / (x - 13) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p13) d13
  have c13' : 13 * (x + 13) / (x - 13) - 13 = 338 / (x - 13) := by field_simp; ring
  have c13 : 13 * (x + 13) / (x - 13) ≠ 13 := by
    intro hc; have : 338 / (x - 13) = 0 := by rw [← c13', hc]; ring
    exact (div_ne_zero (by norm_num) d13) this
  rw [if_neg c0, if_neg c13, if_neg a0, if_neg a13, if_neg (by norm_num : (13 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c13']
  refine Prod.ext (sq_chord x 13 _ (13 * y / (x - 13)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 13) 338 _ 338 d13 (by norm_num) (div_ne_zero (by norm_num) d13) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-169 * (x - 13)) * he
    | linear_combination (-169) * he
  · field_simp

theorem δ_add_T0 (P : E13R.E.Point) (h0 : E13R.E.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x013 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx13 : x = 13
  · subst hx13
    have := y_of_x013 13 y h (Or.inr rfl); subst this
    rw [add_tors 13 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-13) = sq 13 + sq (-169)
      rw [sqm 13 (-169) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-13) _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-26) = sq 338 + sq (-13)
      rw [sqm 338 (-13) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-26) _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -13 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    subst hm13
    rw [add_tors (-13) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq 13 = sq (-13) + sq (-169)
      rw [sqm (-13) (-169) (by norm_num) (by norm_num)]
      exact (sq_eq_of 13 _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 338 = sq (-26) + sq (-13)
      rw [sqm (-26) (-13) (by norm_num) (by norm_num)]
      exact (sq_eq_of 338 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx13

theorem δ_add_T13 (P : E13R.E.Point) (h13 : E13R.E.Nonsingular 13 0) :
    δfun (P + .some 13 0 h13) = δfun P + δfun (.some 13 0 h13) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x013 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 13 h h13 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-13) = sq (-169) + sq 13
      rw [sqm (-169) 13 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-13) _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-26) = sq (-13) + sq 338
      rw [sqm (-13) 338 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-26) _ 13 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx13 : x = 13
  · subst hx13
    have := y_of_x013 13 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 13).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -13 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    subst hm13
    rw [add_tors (-13) 13 h h13 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-169) = sq (-13) + sq 13
      rw [sqm (-13) 13 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-169) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-13) = sq (-26) + sq 338
      rw [sqm (-26) 338 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-13) _ 26 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T13 x y h h13 hy hx0 hx13

theorem δ_add_all (P Q : E13R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x013 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b13 : x2 = 13
  · subst b13; have := y_of_x013 13 y2 h2 (Or.inr rfl); subst this; exact δ_add_T13 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x013 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a13 : x1 = 13
  · subst a13; have := y_of_x013 13 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T13, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a13 b0 b13

noncomputable def δh : E13R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E13R.E.Point) 2).range := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hP
    change δfun P = 0 at hP
    rcases P with _ | @⟨x, y, h⟩
    · exact ⟨0, by rw [zsmulAddGroupHom_apply, zsmul_zero]; rfl⟩
    rw [δfun_some] at hP
    have h1 := congrArg Prod.fst hP
    have h2 := congrArg Prod.snd hP
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    by_cases hx0 : x = 0
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-169) (by norm_num))
    by_cases hx13 : x = 13
    · rw [if_neg hx0, hx13] at h1; exact absurd h1 sq_five_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx13] at h2
    by_cases hy : y = 0
    · subst hy
      have hm13 : x = -13 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
      rw [hm13] at h1; exact absurd h1 (sq_neg_ne (-13) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 13) (sub_ne_zero.2 hx13) h2
    have he := E13R.eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 13 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := E13R.halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E13R.E.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]; norm_num; rw [sqm169]; simp [S]
  by_cases hx13 : x = 13
  · rw [if_neg hx0, if_pos hx13, hx13, sq338]; simp [S]
  rw [if_neg hx0, if_neg hx13]
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -13 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    rw [hm13]; norm_num; simp [S]
  exact image_generic x y (by have := E13R.eqn h; linear_combination this) hy

end E13D

theorem E13_descent_bound15_E :
    Nat.card (E13R.E.Point ⧸ (zsmulAddGroupHom (α := E13R.E.Point) 2).range) ≤ 15 :=
  (card_quot_two_le_of_descent E13D.δh E13D.δh_ker E13D.S E13D.δh_img).trans E13D.S_card

/-- the goal, stated on the literal curve y^2 = x^3 - 169x. -/
theorem E13_descent_bound15 :
    Nat.card ((⟨0,0,0,-169,0⟩ : WeierstrassCurve ℚ).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (⟨0,0,0,-169,0⟩ : WeierstrassCurve ℚ).toAffine.Point) 2).range) ≤ 15 :=
  E13_descent_bound15_E


end E13Desc


/-! ===== E13 CLOSE: rank one (2-torsion + descent + infinite-order point) and analytic order one
    (E13_kernel_cert) assembled into WeakBSD for y² = x³ − 169x. ===== -/
section E13Close

theorem E13Q_eq_family : E13Q = ⟨0, 0, 0, -((13 : ℚ) ^ 2), 0⟩ := by
  unfold E13Q; norm_num

instance E13Q_isElliptic : E13Q.IsElliptic := by
  rw [show E13Q = (⟨0, 0, 0, -169, 0⟩ : WeierstrassCurve ℚ) from rfl]; infer_instance

theorem E13_point_ns : E13Q.toAffine.Nonsingular (-36 / 25) (1938 / 125) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; simp [E13Q]; norm_num, ?_⟩
  left; simp [E13Q]; norm_num

theorem E13_rank_one : Module.finrank ℤ E13Q.toAffine.Point = 1 := by
  haveI : Module.Finite ℤ E13Q.toAffine.Point := mordell_weil_Q E13Q.toAffine
  have hv13 : padicValRat 2 (13 : ℚ) = 0 := by
    rw [show (13 : ℚ) = ((13 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 13 by norm_num)]
  obtain ⟨Pt, hPt⟩ := EnR.En_point_of_y_ne E13Q 13 E13Q_eq_family (by norm_num) hv13 _ _ E13_point_ns
    (by norm_num)
  obtain ⟨T2, hc, ht⟩ := En_two_torsion E13Q 13 (by norm_num) E13Q_eq_family
  have hq : Nat.card (E13Q.toAffine.Point ⧸ (zsmulAddGroupHom (α := E13Q.toAffine.Point) 2).range) ≤ 15 :=
    E13Desc.E13_descent_bound15
  apply le_antisymm
  · have h1 := B1.two_pow_finrank_mul_card_le E13Q.toAffine.Point T2 ht
    rw [hc] at h1
    have h2 := h1.trans hq
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E13Q.toAffine.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  · by_contra h0
    push_neg at h0
    have h00 : Module.finrank ℤ E13Q.toAffine.Point = 0 := by omega
    rw [Module.finrank_eq_zero_iff] at h00
    obtain ⟨a, ha, haP⟩ := h00 Pt
    exact hPt a ha haP

/-- **WEAK BSD FOR y² = x³ − 169x (E13), unconditional.** -/
theorem E13_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E13Q.toAffine := by
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, hhead,
    htail, hlt⟩ := E13_kernel_cert E13Q rfl
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr M κ c hM hκ hc (fun k => ((E13Q.LFunction (k + 1) : ℤ) : ℝ)) E13Q.toAffine.LSeries Gr
      hcont hFE hd hdec hser hGr hGr1 hmatch
  have ha : ∀ k : ℕ, |((E13Q.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E13_abs_le_sq (k + 1)
    have h' : |((E13Q.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hord : meromorphicOrderAt P.Λ 1 = 1 :=
    rank_one_of_T_cert P hfg h0 hg hk he F hF hFEF hint (fun k => ((E13Q.LFunction (k + 1) : ℤ) : ℝ)) c hc ha hserF
      K lo T hhead htail hlt
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact weakBSD_of_order_one E13Q P.Λ G hΛ hG hm hord hG1 E13_rank_one

end E13Close

#print axioms E13_rank_one
#print axioms E13_weakBSD
