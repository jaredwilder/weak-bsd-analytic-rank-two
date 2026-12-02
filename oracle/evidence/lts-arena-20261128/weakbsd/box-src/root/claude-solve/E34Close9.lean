import Mathlib
import FormalConjectures.Millennium.BSD

/-!
# GAP-R2 volley 1 (/solve 2026-12-02, Claude Opus 5.5): E34 : y² = x³ − 1156x has rank ≥ 2.

E34 has analytic rank 2 (PARI ellanalyticrank, root number +1). Weak BSD for an analytic-rank-2
curve has never been kernel-checked. This volley: the two points (−16,120), (−2,48) are
Z-independent, by 2-descent written only with Mathlib's point arithmetic.

General lemma (every congruent curve y² = x³ − n²x): if P = 2Z then x, x − n, x + n are squares.
-/

namespace R2

open WeierstrassCurve WeierstrassCurve.Affine

abbrev Wn (n : ℚ) : WeierstrassCurve.Affine ℚ :=
  (⟨0, 0, 0, -n ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine

theorem eqn {n x y : ℚ} (h : (Wn n).Equation x y) : y ^ 2 = x ^ 3 - n ^ 2 * x := by
  rw [Affine.equation_iff] at h
  simp only [Wn, WeierstrassCurve.toAffine] at h
  linear_combination h

theorem negY_eq (n x y : ℚ) : (Wn n).negY x y = -y := by
  simp [Affine.negY, Wn]

/-- **2-descent criterion, every n.** -/
theorem sq_of_two_zsmul {n x y : ℚ} {h : (Wn n).Nonsingular x y} {Z : (Wn n).Point}
    (H : Point.some x y h = (2 : ℤ) • Z) :
    IsSquare x ∧ IsSquare (x - n) ∧ IsSquare (x + n) := by
  rw [two_zsmul] at H
  rcases Z with _ | ⟨ξ, η, hz⟩
  · change Point.some x y h = 0 + 0 at H; rw [add_zero] at H; cases H
  · have heq := eqn hz.1
    by_cases hy : η = (Wn n).negY ξ η
    · rw [Point.add_of_Y_eq rfl hy] at H; cases H
    · rw [Point.add_self_of_Y_ne hy] at H
      simp only [Point.some.injEq] at H
      obtain ⟨hx, -⟩ := H
      have hη : η ≠ 0 := by
        intro h0; apply hy; rw [negY_eq, h0, neg_zero]
      have h2η : (2 : ℚ) * η ≠ 0 := mul_ne_zero two_ne_zero hη
      have hlam : (Wn n).slope ξ ξ η η * (2 * η) = 3 * ξ ^ 2 - n ^ 2 := by
        rw [Affine.slope_of_Y_ne rfl hy, negY_eq]
        have hd : η - -η = 2 * η := by ring
        rw [hd, div_mul_cancel₀ _ h2η]
        simp only [Wn, WeierstrassCurve.toAffine]
        ring
      have hxlam : x = (Wn n).slope ξ ξ η η ^ 2 - 2 * ξ := by
        rw [hx]; simp only [Affine.addX, Wn, WeierstrassCurve.toAffine]; ring
      have key : x * (2 * η) ^ 2 = (ξ ^ 2 + n ^ 2) ^ 2 := by
        linear_combination (4 * η ^ 2) * hxlam +
          (2 * η * (Wn n).slope ξ ξ η η + 3 * ξ ^ 2 - n ^ 2) * hlam - 8 * ξ * heq
      refine ⟨⟨(ξ ^ 2 + n ^ 2) / (2 * η), ?_⟩, ⟨(ξ ^ 2 - 2 * n * ξ - n ^ 2) / (2 * η), ?_⟩,
        ⟨(ξ ^ 2 + 2 * n * ξ - n ^ 2) / (2 * η), ?_⟩⟩
      · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h2η h2η)]; linear_combination key
      · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h2η h2η)]
        linear_combination key - 4 * n * heq
      · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h2η h2η)]
        linear_combination key + 4 * n * heq

/-- translation by (0,0) -/
theorem add_T0 {n x y : ℚ} {h : (Wn n).Nonsingular x y} {h0 : (Wn n).Nonsingular 0 0}
    (hx : x ≠ 0) {Z : (Wn n).Point} (H : Point.some x y h + Point.some 0 0 h0 = (2 : ℤ) • Z) :
    IsSquare (-n ^ 2 / x) ∧ IsSquare (-n ^ 2 / x - n) ∧ IsSquare (-n ^ 2 / x + n) := by
  rw [Point.add_of_X_ne hx] at H
  have hs := sq_of_two_zsmul H
  have heq := eqn h.1
  have e : (Wn n).addX x 0 ((Wn n).slope x 0 y 0) = -n ^ 2 / x := by
    rw [Affine.slope_of_X_ne hx]
    simp only [Affine.addX, Wn, WeierstrassCurve.toAffine, sub_zero, zero_mul, add_zero]
    rw [div_pow, heq]
    field_simp
    ring
  rw [e] at hs; exact hs

/-- translation by (n,0) -/
theorem add_T1 {n x y : ℚ} {h : (Wn n).Nonsingular x y} {h1 : (Wn n).Nonsingular n 0}
    (hx : x ≠ n) {Z : (Wn n).Point} (H : Point.some x y h + Point.some n 0 h1 = (2 : ℤ) • Z) :
    IsSquare (n * (x + n) / (x - n)) ∧ IsSquare (n * (x + n) / (x - n) - n) ∧
      IsSquare (n * (x + n) / (x - n) + n) := by
  rw [Point.add_of_X_ne hx] at H
  have hs := sq_of_two_zsmul H
  have heq := eqn h.1
  have hxn : x - n ≠ 0 := sub_ne_zero.mpr hx
  have e : (Wn n).addX x n ((Wn n).slope x n y 0) = n * (x + n) / (x - n) := by
    rw [Affine.slope_of_X_ne hx]
    simp only [Affine.addX, Wn, WeierstrassCurve.toAffine, sub_zero, zero_mul, add_zero]
    rw [div_pow, heq]
    field_simp
    ring
  rw [e] at hs; exact hs

/-- translation by (-n,0) -/
theorem add_T2 {n x y : ℚ} {h : (Wn n).Nonsingular x y} {h2 : (Wn n).Nonsingular (-n) 0}
    (hx : x ≠ -n) {Z : (Wn n).Point} (H : Point.some x y h + Point.some (-n) 0 h2 = (2 : ℤ) • Z) :
    IsSquare (-n * (x - n) / (x + n)) ∧ IsSquare (-n * (x - n) / (x + n) - n) ∧
      IsSquare (-n * (x - n) / (x + n) + n) := by
  rw [Point.add_of_X_ne hx] at H
  have hs := sq_of_two_zsmul H
  have heq := eqn h.1
  have hxn : x + n ≠ 0 := by intro h'; apply hx; linear_combination h'
  have e : (Wn n).addX x (-n) ((Wn n).slope x (-n) y 0) = -n * (x - n) / (x + n) := by
    rw [Affine.slope_of_X_ne hx]
    simp only [Affine.addX, Wn, WeierstrassCurve.toAffine, sub_zero, zero_mul, add_zero]
    rw [div_pow, heq]
    field_simp
    ring
  rw [e] at hs; exact hs

/-- 2-torsion of y² = x³ − n²x. -/
theorem two_torsion {n : ℚ} (Z : (Wn n).Point) (hZ : (2 : ℤ) • Z = 0) :
    Z = 0 ∨ ∃ x h, Z = Point.some x 0 h ∧ (x = 0 ∨ x = n ∨ x = -n) := by
  rw [two_zsmul] at hZ
  rcases Z with _ | ⟨ξ, η, hz⟩
  · exact Or.inl rfl
  · right
    by_cases hy : η = (Wn n).negY ξ η
    · rw [negY_eq] at hy
      have hη : η = 0 := by linarith
      subst hη
      have heq := eqn hz.1
      refine ⟨ξ, hz, rfl, ?_⟩
      have : ξ * (ξ - n) * (ξ + n) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp this with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by linear_combination h))
      · exact Or.inr (Or.inr (by linear_combination h))
    · rw [Point.add_self_of_Y_ne hy] at hZ; cases hZ

theorem nsq_nat (m k : ℕ) (h1 : k * k < m) (h2 : m < (k + 1) * (k + 1)) : ¬ IsSquare m := by
  rintro ⟨r, hr⟩
  rcases lt_or_ge r (k + 1) with h | h
  · have : r * r ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (k + 1) * (k + 1) ≤ r * r := Nat.mul_le_mul h h
    omega

theorem nsq_rat (q : ℚ) (m : ℕ) (hm : q.num = m) (hns : ¬ IsSquare m) : ¬ IsSquare q := by
  rw [Rat.isSquare_iff, hm, Int.isSquare_natCast_iff]; exact fun h => hns h.1

theorem nsq_neg {q : ℚ} (hq : q < 0) : ¬ IsSquare q := fun h => absurd h.nonneg (not_le.mpr hq)

/-! ## E34 -/

abbrev E : WeierstrassCurve.Affine ℚ := Wn 34

instance : WeierstrassCurve.IsElliptic (Wn 34) :=
  ⟨by rw [isUnit_iff_ne_zero]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩

theorem ns {x y : ℚ} (e : y ^ 2 = x ^ 3 - 34 ^ 2 * x) : E.Nonsingular x y :=
  equation_iff_nonsingular.mp ((Affine.equation_iff _ _).mpr (by
    simp only [Wn, WeierstrassCurve.toAffine]; linear_combination e))

theorem hP : E.Nonsingular (-16) 120 := ns (by norm_num)
theorem hQ : E.Nonsingular (-2) 48 := ns (by norm_num)
theorem h0 : E.Nonsingular 0 0 := ns (by norm_num)
theorem h1 : E.Nonsingular 34 0 := ns (by norm_num)
theorem h2 : E.Nonsingular (-34) 0 := ns (by norm_num)

noncomputable def P : E.Point := Point.some (-16) 120 hP
noncomputable def Q : E.Point := Point.some (-2) 48 hQ

theorem some_x_congr {x x' y : ℚ} {h : E.Nonsingular x y} (e : x = x') :
    ∃ h' : E.Nonsingular x' y, Point.some x y h = Point.some x' y h' := by
  subst e; exact ⟨h, rfl⟩

theorem hS : ∃ y h, P + Q = Point.some (2178 / 49 : ℚ) y h := by
  unfold P Q
  rw [Point.add_of_X_ne (by norm_num : (-16 : ℚ) ≠ -2)]
  have e : E.addX (-16) (-2) (E.slope (-16) (-2) 120 48) = 2178 / 49 := by
    rw [Affine.slope_of_X_ne (by norm_num)]
    simp only [Affine.addX, Wn, WeierstrassCurve.toAffine]
    norm_num
  generalize_proofs hns
  revert hns
  rw [e]
  intro hns
  exact ⟨_, hns, rfl⟩

/-- the three 2-torsion points are not doubles -/
theorem T_not_double {x : ℚ} {h : E.Nonsingular x 0} (hx : x = 0 ∨ x = 34 ∨ x = -34)
    (Z : E.Point) : Point.some x 0 h ≠ (2 : ℤ) • Z := by
  intro H
  have hs := sq_of_two_zsmul H
  rcases hx with rfl | rfl | rfl
  · exact nsq_neg (by norm_num) hs.2.1
  · exact nsq_rat 34 34 (by norm_num) (nsq_nat 34 5 (by norm_num) (by norm_num)) hs.1
  · exact nsq_neg (by norm_num) hs.1

/-- core descent step: a point Pt with given x is not in (torsion) + 2E. -/
theorem not_double_tors {x y : ℚ} {h : E.Nonsingular x y} (hx0 : x ≠ 0) (hx1 : x ≠ 34)
    (hx2 : x ≠ -34)
    (c0 : ¬ (IsSquare x ∧ IsSquare (x - 34) ∧ IsSquare (x + 34)))
    (c1 : ¬ (IsSquare (-34 ^ 2 / x) ∧ IsSquare (-34 ^ 2 / x - 34) ∧ IsSquare (-34 ^ 2 / x + 34)))
    (c2 : ¬ (IsSquare (34 * (x + 34) / (x - 34)) ∧ IsSquare (34 * (x + 34) / (x - 34) - 34) ∧
      IsSquare (34 * (x + 34) / (x - 34) + 34)))
    (c3 : ¬ (IsSquare (-34 * (x - 34) / (x + 34)) ∧ IsSquare (-34 * (x - 34) / (x + 34) - 34) ∧
      IsSquare (-34 * (x - 34) / (x + 34) + 34)))
    (M : E.Point) (hM : (2 : ℤ) • M = 0) (Z : E.Point) :
    Point.some x y h + M ≠ (2 : ℤ) • Z := by
  intro H
  rcases two_torsion M hM with rfl | ⟨t, ht, rfl, htt⟩
  · rw [add_zero] at H; exact c0 (sq_of_two_zsmul H)
  · rcases htt with rfl | rfl | rfl
    · exact c1 (add_T0 hx0 H)
    · exact c2 (add_T1 hx1 H)
    · exact c3 (add_T2 hx2 H)

theorem P_nd (M : E.Point) (hM : (2 : ℤ) • M = 0) (Z : E.Point) : P + M ≠ (2 : ℤ) • Z := by
  unfold P
  refine not_double_tors (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ M hM Z
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (153 / 4) 153 (by norm_num) (nsq_nat 153 12 (by norm_num) (by norm_num))
    have e : (-34 ^ 2 / (-16 : ℚ) - 34) = 153 / 4 := by norm_num
    rw [← e]; exact hs.2.1
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (850 / 9) 850 (by norm_num) (nsq_nat 850 29 (by norm_num) (by norm_num))
    have e : (-34 * ((-16 : ℚ) - 34) / (-16 + 34)) = 850 / 9 := by norm_num
    rw [← e]; exact hs.1

theorem Q_nd (M : E.Point) (hM : (2 : ℤ) • M = 0) (Z : E.Point) : Q + M ≠ (2 : ℤ) • Z := by
  unfold Q
  refine not_double_tors (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ M hM Z
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat 578 578 (by norm_num) (nsq_nat 578 24 (by norm_num) (by norm_num))
    have e : (-34 ^ 2 / (-2 : ℚ)) = 578 := by norm_num
    rw [← e]; exact hs.1
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (153 / 4) 153 (by norm_num) (nsq_nat 153 12 (by norm_num) (by norm_num))
    have e : (-34 * ((-2 : ℚ) - 34) / (-2 + 34)) = 153 / 4 := by norm_num
    rw [← e]; exact hs.1

theorem S_nd (M : E.Point) (hM : (2 : ℤ) • M = 0) (Z : E.Point) : P + Q + M ≠ (2 : ℤ) • Z := by
  obtain ⟨yS, hS', e⟩ := hS
  rw [e]
  refine not_double_tors (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ M hM Z
  · intro hs; apply nsq_rat (2178 / 49) 2178 (by norm_num) (nsq_nat 2178 46 (by norm_num) (by norm_num))
    exact hs.1
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs
    apply nsq_rat (16337 / 64) 16337 (by norm_num) (nsq_nat 16337 127 (by norm_num) (by norm_num))
    have e : (34 * ((2178 / 49 : ℚ) + 34) / (2178 / 49 - 34)) = 16337 / 64 := by norm_num
    rw [← e]; exact hs.1
  · exact fun hs => nsq_neg (by norm_num) hs.1

/-- **E34: (−16,120) and (−2,48) are independent modulo 2-torsion.** -/
theorem indep_aux : ∀ k : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ k →
    (2 : ℤ) • (a • P + b • Q) = 0 → a = 0 ∧ b = 0 := by
  intro k
  induction k with
  | zero => intro a b hk _; omega
  | succ k ih =>
    intro a b hk H
    obtain ⟨a', ha | ha⟩ := Int.even_or_odd' a <;> obtain ⟨b', hb | hb⟩ := Int.even_or_odd' b
    · -- both even
      subst ha hb
      set X := a' • P + b' • Q with hX
      have hM : (2 : ℤ) • ((2 : ℤ) • X) = 0 := by
        rw [← H]; simp only [hX]; module
      rcases two_torsion _ hM with h0' | ⟨t, ht, ht', htt⟩
      · by_cases hab : a' = 0 ∧ b' = 0
        · omega
        · have := ih a' b' (by omega) h0'
          omega
      · exact absurd ht'.symm (T_not_double htt X)
    · -- a even, b odd
      subst ha hb
      set M := (2 * a') • P + (2 * b' + 1) • Q
      have hM : (2 : ℤ) • M = 0 := H
      apply absurd _ (Q_nd M hM (-(a' • P + b' • Q)))
      have : M = Q + (2 : ℤ) • (a' • P + b' • Q) := by simp only [M]; module
      calc Q + M = (2 : ℤ) • M - (2 : ℤ) • (a' • P + b' • Q) := by rw [this]; module
        _ = (2 : ℤ) • (-(a' • P + b' • Q)) := by rw [hM]; module
    · -- a odd, b even
      subst ha hb
      set M := (2 * a' + 1) • P + (2 * b') • Q
      have hM : (2 : ℤ) • M = 0 := H
      apply absurd _ (P_nd M hM (-(a' • P + b' • Q)))
      have : M = P + (2 : ℤ) • (a' • P + b' • Q) := by simp only [M]; module
      calc P + M = (2 : ℤ) • M - (2 : ℤ) • (a' • P + b' • Q) := by rw [this]; module
        _ = (2 : ℤ) • (-(a' • P + b' • Q)) := by rw [hM]; module
    · -- both odd
      subst ha hb
      set M := (2 * a' + 1) • P + (2 * b' + 1) • Q
      have hM : (2 : ℤ) • M = 0 := H
      apply absurd _ (S_nd M hM (-(a' • P + b' • Q)))
      have : M = P + Q + (2 : ℤ) • (a' • P + b' • Q) := by simp only [M]; module
      calc P + Q + M = (2 : ℤ) • M - (2 : ℤ) • (a' • P + b' • Q) := by rw [this]; module
        _ = (2 : ℤ) • (-(a' • P + b' • Q)) := by rw [hM]; module

theorem linIndep : LinearIndependent ℤ ![P, Q] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  exact indep_aux _ s t le_rfl (by rw [hst, smul_zero])

/-- **E34 has rank at least 2** (given Mordell–Weil finiteness; CLEAN in the estate as mordell_weil_Q). -/
theorem rank_ge_two [Module.Finite ℤ E.Point] : 2 ≤ Module.finrank ℤ E.Point := by
  simpa using linIndep.fintype_card_le_finrank

end R2

#print axioms R2.sq_of_two_zsmul
#print axioms R2.two_torsion
#print axioms R2.indep_aux
#print axioms R2.rank_ge_two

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

namespace R2
open WeierstrassCurve WeierstrassCurve.Affine

theorem two_tors_some {x : ℚ} (h : E.Nonsingular x 0) : (2 : ℤ) • (Point.some x 0 h : E.Point) = 0 := by
  rw [two_zsmul]
  exact Point.add_of_Y_eq rfl (by rw [negY_eq, neg_zero])

/-- E34 has full rational 2-torsion. -/
theorem two_torsion_card : ∃ T2 : Finset E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
  classical
  refine ⟨{0, Point.some 0 0 h0, Point.some 34 0 h1, Point.some (-34) 0 h2}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals (try simp [Point.some.injEq])
    all_goals (try norm_num)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact zsmul_zero 2
    · exact two_tors_some h0
    · exact two_tors_some h1
    · exact two_tors_some h2

/-- **rank(E34) = 2 from ONE descent count**: |E(Q)/2E(Q)| ≤ 16 (with rank ≥ 2 CLEAN above). -/
theorem rank_eq_two_of_descent [Module.Finite ℤ E.Point]
    (h16 : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 16) :
    Module.finrank ℤ E.Point = 2 := by
  obtain ⟨T2, hc, ht⟩ := two_torsion_card
  have h1 := B1.two_pow_finrank_mul_card_le E.Point T2 ht
  rw [hc] at h1
  have h2 := h1.trans h16
  have hge := rank_ge_two
  by_contra hr
  have h3 : 3 ≤ Module.finrank ℤ E.Point := by omega
  have : 2 ^ 3 ≤ 2 ^ Module.finrank ℤ E.Point := Nat.pow_le_pow_right (by norm_num) h3
  omega

/-- **GAP-R2 assembled**: weak BSD for E34 from (i) the descent count 16, (ii) an analytic continuation
with order exactly 2 at s = 1 (L(1) = 0 exact = the twisted level-32 modular-symbol identity, PARI 0). -/
theorem weakBSD_of_parts [Module.Finite ℤ E.Point]
    (h16 : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 16)
    (hL : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = (2 : ℕ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨L, hc, ha, ho⟩ := hL
  refine ⟨L, hc, ?_⟩
  rw [ha.meromorphicOrderAt_eq, ho, rank_eq_two_of_descent h16]
  simp

end R2

#print axioms R2.two_torsion_card
#print axioms R2.rank_eq_two_of_descent
#print axioms R2.weakBSD_of_parts

open Complex

namespace R2A

/-- An even function about 1 has zero derivative at 1. -/
theorem deriv_eq_zero_of_symm {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 1)
    (hsym : ∀ s, f (2 - s) = f s) : deriv f 1 = 0 := by
  have hcomp : HasDerivAt (fun s => f (2 - s)) (deriv f 1 * (-1)) 1 := by
    have h1 : HasDerivAt (fun s : ℂ => 2 - s) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_sub 2
    have h2 : HasDerivAt f (deriv f 1) ((fun s : ℂ => 2 - s) 1) := by
      have : (fun s : ℂ => 2 - s) 1 = 1 := by norm_num
      rw [this]; exact hf.hasDerivAt
    exact h2.comp 1 h1
  have hfun : (fun s => f (2 - s)) = f := funext hsym
  rw [hfun] at hcomp
  have := hcomp.unique hf.hasDerivAt
  linear_combination -this / 2

/-- Order exactly 2 at the centre for an even analytic function. -/
theorem order_two_of_symm {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (hsym : ∀ s, f (2 - s) = f s)
    (h0 : f 1 = 0) (h2 : iteratedDeriv 2 f 1 ≠ 0) : analyticOrderAt f 1 = (2 : ℕ) := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf]
  refine ⟨fun j hj => ?_, h2⟩
  interval_cases j
  · simpa using h0
  · rw [iteratedDeriv_one]; exact deriv_eq_zero_of_symm hf.differentiableAt hsym

/-- **Rank-2 weak BSD template, every curve over Q.** -/
theorem weakBSD_rank_two_template (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (hL1 : L 1 = 0)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) (hr : Module.finrank ℤ E.Point = 2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hΛ1 : Λ 1 = 0 := by rw [hΛ, hL1, mul_zero]
  have hoΛ := order_two_of_symm hΛa hsym hΛ1 h2
  have hfun : Λ = fun s => G s * L s := funext hΛ
  have hmul : analyticOrderAt Λ 1 = analyticOrderAt G 1 + analyticOrderAt L 1 := by
    rw [hfun]; exact analyticOrderAt_mul hGa hLa
  have hG0 : analyticOrderAt G 1 = 0 := hGa.analyticOrderAt_eq_zero.mpr hG1
  rw [hG0, zero_add, hoΛ] at hmul
  refine ⟨L, hc, ?_⟩
  rw [hLa.meromorphicOrderAt_eq, ← hmul, hr]
  rfl

end R2A

#print axioms R2A.deriv_eq_zero_of_symm
#print axioms R2A.order_two_of_symm
#print axioms R2A.weakBSD_rank_two_template

/-! ## KBK round 1: THE E34 CLOSE, assembled. GAP-R2 = the descent count + the analytic data. -/

/-- **Weak BSD for E34 (first analytic-rank-2 curve)** from exactly two inputs:
(D) |E34(Q)/2E34(Q)| ≤ 16 (2-Selmer = 16 exactly; port running), and
(A) a continuation L with Λ = G·L, G(1) ≠ 0, Λ(2 - s) = Λ(s), L(1) = 0 (the twisted level-32
modular-symbol identity), Λ''(1) ≠ 0 (PARI L''(1)/2 = 6.385). -/
theorem E34_weakBSD_of_D_A [Module.Finite ℤ R2.E.Point]
    (hD : Nat.card (R2.E.Point ⧸ (zsmulAddGroupHom (α := R2.E.Point) 2).range) ≤ 16)
    (L Λ G : ℂ → ℂ) (hc : HasseWeil.HasMeromorphicContinuation R2.E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (hL1 : L 1 = 0)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD R2.E :=
  R2A.weakBSD_rank_two_template R2.E L Λ G hc hLa hGa hG1 hΛ hΛa hsym hL1 h2
    (R2.rank_eq_two_of_descent hD)

#print axioms E34_weakBSD_of_D_A

/-! ## Symbol engine law 2: conjugation. Real coefficients => f(-conj z) = conj f(z), termwise
(so {-r, ∞} = conj {r, ∞}: the plus/minus split of every symbol). -/

namespace SymbolEngine2
open Complex

theorem term_conj (c : ℝ) (n : ℕ) (z : ℂ) :
    (c : ℂ) * Complex.exp (2 * Real.pi * I * n * (-(starRingEnd ℂ) z)) =
      (starRingEnd ℂ) ((c : ℂ) * Complex.exp (2 * Real.pi * I * n * z)) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  exact Or.inl (Or.inl (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]))

end SymbolEngine2

#print axioms SymbolEngine2.term_conj


/-!
# 2-descent bound for E34 : y² = x³ − 34²x :  |E(ℚ)/2E(ℚ)| ≤ 16.
Port of e13d.lean (y² = x³ − 13²x, bound 15) to n = 34 = 2·17. Mathlib only.
The image cut is 2-adic: the 16 excluded sign-compatible classes are killed mod 16.
-/

open WeierstrassCurve

namespace R2D
open WeierstrassCurve WeierstrassCurve.Affine

def E34 : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -(34 : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, -(34 : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E34.IsElliptic := by unfold E34; infer_instance

theorem E34_eq : E34 =(⟨0, 0, 0, -1156, 0⟩ : WeierstrassCurve ℚ).toAffine := by
  unfold E34; norm_num

theorem eqn {x y : ℚ} (h : E34.Nonsingular x y) : y ^ 2 = x ^ 3 - 34 ^ 2 * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp [E34] at he
  linear_combination he

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 34) (h3 : r3 ^ 2 = r1 ^ 2 + 34)
    (hns : E34.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E34.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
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
  have hcurve : yQ ^ 2 = xQ ^ 3 - 1156 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 34)) * h2 + (xQ * (xQ - 34) + xQ * (r2 ^ 2 - (r1 ^ 2 - 34))) * h3
  have heq : E34.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E34]; linear_combination hcurve
  have hQ : E34.Nonsingular xQ yQ := (E34.equation_iff_nonsingular).1 heq
  have hslope : (3 * xQ ^ 2 - 1156) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 34) * h2 + (-2 * xQ + 34 - (r2 ^ 2 - (r1 ^ 2 - 34))) * h3
  have hny : yQ ≠ E34.negY xQ yQ := by
    simp only [E34, Affine.negY]; intro h; apply hyQ; linarith
  refine ⟨Point.some xQ yQ hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hny]
  have hl : E34.slope xQ xQ yQ yQ = r1 + r2 + r3 := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E34, Affine.negY]
    rw [div_eq_iff (by intro h; apply hyQ; linarith)]
    linear_combination hslope
  congr 1
  · rw [Affine.addX, hl]; simp only [E34, hxQ]
    first | linear_combination h2 + h3 | linear_combination -h2 - h3
  · rw [Affine.addY, Affine.negAddY, Affine.addX, hl]; simp only [E34, Affine.negY, hxQ, hyQdef]
    first | linear_combination (-(r1 + r2 + r3)) * h2 + (-(r1 + r2 + r3)) * h3 | linear_combination (r1 + r2 + r3) * h2 + (r1 + r2 + r3) * h3

theorem halve (x y : ℚ) (h : E34.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 34) (hr3 : r3 ^ 2 = x + 34) :
    ∃ Q : E34.Point, Q + Q = Point.some x y h := by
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

theorem chord_vieta (n x1 y1 x2 y2 : ℚ) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 - n ^ 2 * x1) (h2 : y2 ^ 2 = x2 ^ 3 - n ^ 2 * x2) :
    let l := (y1 - y2) / (x1 - x2)
    let ν := y1 - l * x1
    let x3 := l ^ 2 - x1 - x2
    x1 * x2 * x3 = ν ^ 2 ∧ (x1 - n) * (x2 - n) * (x3 - n) = (l * n + ν) ^ 2 := by
  intro l ν x3
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hy2 : y2 = l * x2 + ν := by simp only [ν, l]; field_simp; ring
  have key : ∀ t : ℚ, t ^ 3 - n ^ 2 * t - (l * t + ν) ^ 2 = (t - x1) * (t - x2) * (t - x3) := by
    intro t
    have e1 : x1 ^ 3 - n ^ 2 * x1 - (l * x1 + ν) ^ 2 = 0 := by
      have : l * x1 + ν = y1 := by simp only [ν]; ring
      rw [this, ← h1]; ring
    have e2 : x2 ^ 3 - n ^ 2 * x2 - (l * x2 + ν) ^ 2 = 0 := by rw [← hy2, ← h2]; ring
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
  have e := QuotientAddGroup.quotientKerEquivRange δ
  rw [Nat.card_congr e.toEquiv]
  have hsub : (δ.range : Set H) ⊆ (S : Set H) := by
    rintro _ ⟨g, rfl⟩; exact himg g
  calc Nat.card δ.range = Nat.card (δ.range : Set H) := rfl
    _ ≤ Nat.card (S : Set H) := Nat.card_mono (S.finite_toSet) hsub
    _ = S.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

theorem double_squares (x y : ℚ) (h : E34.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E34.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 1156) / (2 * y)) ^ 2 ∧
      x3 - 34 = ((x ^ 2 - 68 * x - 1156) / (2 * y)) ^ 2 ∧
      x3 + 34 = ((x ^ 2 + 68 * x - 1156) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E34.negY x y := by
    simp only [E34, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E34.slope x x y y = (3 * x ^ 2 - 1156) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E34, Affine.negY]
    congr 1 <;> ring
  have hX : E34.addX x x (E34.slope x x y y) = ((3 * x ^ 2 - 1156) / (2 * y)) ^ 2 - 2 * x := by
    rw [Affine.addX, hl]; simp [E34]; ring
  rw [hX]
  have h2y : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  have gen : ∀ a b c : ℚ, a ^ 2 - 8 * x * y ^ 2 + 4 * c * y ^ 2 = b ^ 2 →
      (a / (2 * y)) ^ 2 - 2 * x + c = (b / (2 * y)) ^ 2 := by
    intro a b c hab
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 h2y)]
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    linear_combination hab
  refine ⟨?_, ?_, ?_⟩
  · have := gen (3 * x ^ 2 - 1156) (x ^ 2 + 1156) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 1156) (x ^ 2 - 68 * x - 1156) (-34)
      (by linear_combination (-(8 * x + 136)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 1156) (x ^ 2 + 68 * x - 1156) 34
      (by linear_combination (-(8 * x - 136)) * he)
    linear_combination this

abbrev Q2 := Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)

noncomputable def sq (q : ℚ) : Q2 :=
  if h : q = 0 then 0 else Additive.ofMul (QuotientGroup.mk (Units.mk0 q h))

noncomputable def δfun : E34.Point → Q2 × Q2
  | .zero => 0
  | .some x _ _ => (if x = 0 then sq (-1156) else sq x, if x = 34 then sq 2312 else sq (x - 34))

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

theorem not_sq34 (r : ℚ) : r ^ 2 ≠ 34 := by
  intro h
  have : IsSquare (34 : ℚ) := ⟨r, by rw [← h]; ring⟩
  rw [Rat.isSquare_iff] at this
  have h1 : (34 : ℚ).num = 34 := rfl
  rw [h1] at this
  obtain ⟨z, hz⟩ := this.1
  have b1 : z ≤ 6 := by nlinarith
  have b2 : -6 ≤ z := by nlinarith
  interval_cases z <;> omega

theorem δ_self (x y : ℚ) (h : E34.Nonsingular x y) (hx0 : x ≠ 0) (hx13 : x ≠ 34) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx13, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx13))

theorem δ_double (x y : ℚ) (h : E34.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx13 : x ≠ 34) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx13]
  obtain ⟨x3, y3, h3, hsum, e0, e13, -⟩ := double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n13 : x3 ≠ 34 := by
    intro h13; rw [e0] at h13; exact not_sq34 _ h13
  have n13' : x3 - 34 ≠ 0 := sub_ne_zero.2 n13
  simp only [δfun, if_neg n0, if_neg n13]
  have z0 : (x ^ 2 + 1156) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z13 : (x ^ 2 - 68 * x - 1156) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e13; simp at e13; exact n13' e13
  rw [e13, e0, sq_pow_two _ z0, sq_pow_two _ z13]; rfl

theorem δ_neg_pair (x y : ℚ) (h : E34.Nonsingular x y) (hx0 : x ≠ 0) (hx13 : x ≠ 34) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx13, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx13))).symm

theorem δ_origin_classes (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha13 : a ≠ 34) (hb13 : b ≠ 34)
    (hab : a * b = -1156) (ht : (a - 34) * (b - 34) * (-34) = t ^ 2) :
    ((sq (-1156), sq (-34)) : Q2 × Q2) = (sq a, sq (a - 34)) + (sq b, sq (b - 34)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b (-1156) 1156 ha hb (by norm_num) ?_) ?_
  · show a * b * (-1156) = 1156 ^ 2
    rw [hab]; norm_num
  · exact sq_chord _ _ _ t (sub_ne_zero.2 ha13) (sub_ne_zero.2 hb13) (by norm_num) ht

theorem δ_five_classes (a b s : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (ha13 : a ≠ 34) (hb13 : b ≠ 34)
    (hab : (a - 34) * (b - 34) = 2312) (hs : a * b * 34 = s ^ 2) :
    ((sq 34, sq 2312) : Q2 × Q2) = (sq a, sq (a - 34)) + (sq b, sq (b - 34)) := by
  rw [Prod.mk_add_mk]
  refine Prod.ext (sq_chord a b 34 s ha hb (by norm_num) hs) ?_
  exact sq_chord _ _ 2312 2312 (sub_ne_zero.2 ha13) (sub_ne_zero.2 hb13) (by norm_num)
    (by rw [hab]; norm_num)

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

theorem δfun_some (x y : ℚ) (h : E34.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-1156) else sq x, if x = 34 then sq 2312 else sq (x - 34)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E34.Nonsingular x1 y1) (h2 : E34.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a13 : x1 ≠ 34) (b0 : x2 ≠ 0) (b13 : x2 ≠ 34) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E34.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E34.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E34.addX x1 x2 (E34.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E34]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 34 x1 y1 x2 y2 hx (eqn h1) (eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a13, if_neg b0, if_neg b13, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c13 : x3 ≠ 34 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c13]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 34 x1 y1 x2 y2 hx a0 b0 (eqn h1) (eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 34 + (y1 - l * x1)) a0 b0 a13 b13 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c13 : x3 = 34
    · rw [if_neg c0, if_pos c13, c13]
      rw [c13] at A B
      have hν : l * 34 + (y1 - l * x1) = 0 := by
        have : (l * 34 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 34) = y2 * (x1 - 34) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 34 x1 y1 x2 y2 hx a13 b13 (eqn h1) (eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a13 b13 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c13]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a13) (sub_ne_zero.2 b13) (sub_ne_zero.2 c13) B)

theorem δ_add_origin (x y : ℚ) (h : E34.Nonsingular x y) (h0 : E34.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a13 : x ≠ 34) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := eqn h
  have am13 : x ≠ -34 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E34.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E34.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E34.addX x 0 (E34.slope x 0 y 0) = -1156 / x := by
    rw [Affine.addX, hl]; simp [E34]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-1156 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c13 : (-1156 / x : ℚ) ≠ 34 := by
    intro hc; apply am13; field_simp at hc; linarith
  have c13' : (-1156 / x : ℚ) - 34 ≠ 0 := sub_ne_zero.2 c13
  rw [if_neg c0, if_neg c13, if_neg a0, if_neg a13, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 34),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-1156) _ 1156 a0 (by norm_num) c0 ?_) ?_
  · show x * (-1156) * (-1156 / x) = 1156 ^ 2
    field_simp
  · show sq (-1156 / x - 34) = sq (x - 34) + sq (0 - 34)
    rw [show (0 : ℚ) - 34 = -34 by norm_num]
    refine sq_chord (x - 34) (-34) _ (34 * y / x) (sub_ne_zero.2 a13) (by norm_num) c13' ?_
    field_simp
    linear_combination (-34) * he

/-! ### integer model of x and the square classes -/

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

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 1156 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 34 * x.den) * (x.num + 34 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 1156 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 1156 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 34 * x.den) * (x.num + 34 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 34 * x.den) * (x.num + 34 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem int_model (x y : ℚ) (h : y ^ 2 = x ^ 3 - 1156 * x) (hy : y ≠ 0) :
    ∃ m a Z : ℤ, a ≠ 0 ∧ IsCoprime (a ^ 2) m ∧ x = (m : ℚ) / (a : ℚ) ^ 2 ∧
      Z ^ 2 = a ^ 2 * (m * ((m - 34 * a ^ 2) * (m + 34 * a ^ 2))) := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  obtain ⟨a, ha⟩ := den_is_square x.num (x.den : ℤ) 34 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  refine ⟨x.num, a, Z, ha0, by rw [← ha]; exact hco, ?_, by rw [← ha]; exact hZ⟩
  have hea : ((x.den : ℤ) : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  rw [← hea]; push_cast; exact (Rat.num_div_den x).symm

theorem first_int (m e Z : ℤ) (hm0 : m ≠ 0) (hco : IsCoprime e m)
    (hZ : Z ^ 2 = e * (m * ((m - 34 * e) * (m + 34 * e)))) :
    ∃ g s : ℤ, g ∣ 1156 ∧ (m = g * s ^ 2 ∨ m = -(g * s ^ 2)) :=
  square_class_of_mul m (e * ((m - 34 * e) * (m + 34 * e))) Z 1156 hm0 (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 34 * e) * (m + 34 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 1156 * e ^ 2 := by
        have : 1156 * e ^ 2 = m * m - (m - 34 * e) * (m + 34 * e) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 m) h3
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)

theorem second_int (m e Z : ℤ) (hu0 : m - 34 * e ≠ 0) (hco : IsCoprime e m)
    (hZ : Z ^ 2 = e * (m * ((m - 34 * e) * (m + 34 * e)))) :
    ∃ g s : ℤ, g ∣ 2312 ∧ (m - 34 * e = g * s ^ 2 ∨ m - 34 * e = -(g * s ^ 2)) :=
  square_class_of_mul (m - 34 * e) (e * (m * (m + 34 * e))) Z 2312 hu0 (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 34 * e) e := by
        rw [show m - 34 * e = m + (-34) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 34 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 2312 * e ^ 2 := by
        have : 2312 * e ^ 2 = m * (m + 34 * e) - (m - 34 * e) * (m + 68 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)

set_option maxRecDepth 100000 in
theorem divs2312 : Nat.divisors 2312 = {1, 2, 4, 8, 17, 34, 68, 136, 289, 578, 1156, 2312} := by
  decide

def D8 : List ℤ := [1, -1, 2, -2, 17, -17, 34, -34]

theorem D8_neg : ∀ d ∈ D8, -d ∈ D8 := by decide

theorem nat_red (n : ℕ) (hn : n ∣ 2312) : ∃ d t : ℤ, d ∈ D8 ∧ (n : ℤ) = d * t ^ 2 := by
  have h := Nat.mem_divisors.2 ⟨hn, by norm_num⟩
  rw [divs2312] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by simp [D8], by norm_num⟩
  · exact ⟨2, 1, by simp [D8], by norm_num⟩
  · exact ⟨1, 2, by simp [D8], by norm_num⟩
  · exact ⟨2, 2, by simp [D8], by norm_num⟩
  · exact ⟨17, 1, by simp [D8], by norm_num⟩
  · exact ⟨34, 1, by simp [D8], by norm_num⟩
  · exact ⟨17, 2, by simp [D8], by norm_num⟩
  · exact ⟨34, 2, by simp [D8], by norm_num⟩
  · exact ⟨1, 17, by simp [D8], by norm_num⟩
  · exact ⟨2, 17, by simp [D8], by norm_num⟩
  · exact ⟨1, 34, by simp [D8], by norm_num⟩
  · exact ⟨2, 34, by simp [D8], by norm_num⟩

theorem gred (g : ℤ) (hg : g ∣ 2312) : ∃ d t : ℤ, d ∈ D8 ∧ g = d * t ^ 2 := by
  have hn : g.natAbs ∣ 2312 := by
    have := Int.natAbs_dvd_natAbs.2 hg; simpa using this
  obtain ⟨d, t, hd, hdt⟩ := nat_red _ hn
  rcases Int.natAbs_eq g with h | h
  · exact ⟨d, t, hd, by rw [h, hdt]⟩
  · exact ⟨-d, t, D8_neg d hd, by rw [h, hdt]; ring⟩

theorem mred (u g s : ℤ) (hg : g ∣ 2312) (h : u = g * s ^ 2 ∨ u = -(g * s ^ 2)) :
    ∃ d A : ℤ, d ∈ D8 ∧ u = d * A ^ 2 := by
  obtain ⟨d, t, hd, rfl⟩ := gred g hg
  rcases h with h | h
  · exact ⟨d, t * s, hd, by rw [h]; ring⟩
  · exact ⟨-d, t * s, D8_neg d hd, by rw [h]; ring⟩

/-! ### the 2-adic cut (mod 16) -/

def key16 (d1 d2 : ZMod 16) : Prop :=
  ∀ a ∈ ([0, 1, 4, 9] : List (ZMod 16)), ∀ b ∈ ([0, 1, 4, 9] : List (ZMod 16)),
  ∀ c ∈ ([0, 1, 4, 9] : List (ZMod 16)), ∀ k ∈ ([0, 1, 4, 9] : List (ZMod 16)),
    (a ∈ ([1, 9] : List (ZMod 16)) ∨ c ∈ ([1, 9] : List (ZMod 16))) →
    d1 * a - d2 * b = 34 * c → d1 * d2 * (d1 * a + 34 * c) = k → False

instance (d1 d2 : ZMod 16) : Decidable (key16 d1 d2) := by unfold key16; infer_instance

theorem sq16 : ∀ x : ZMod 16, x ^ 2 ∈ ([0, 1, 4, 9] : List (ZMod 16)) := by decide
theorem odd16 : ∀ t : ZMod 16, (2 * t + 1) ^ 2 ∈ ([1, 9] : List (ZMod 16)) := by decide

theorem two_adic (d1 d2 : ℤ) (hk : key16 (d1 : ZMod 16) (d2 : ZMod 16)) (A B a K : ℤ)
    (hp : Odd a ∨ Odd A) (h2 : d1 * A ^ 2 - d2 * B ^ 2 = 34 * a ^ 2)
    (h3 : d1 * d2 * (d1 * A ^ 2 + 34 * a ^ 2) = K ^ 2) : False := by
  have c2 := congrArg (fun z : ℤ => (z : ZMod 16)) h2
  have c3 := congrArg (fun z : ℤ => (z : ZMod 16)) h3
  push_cast at c2 c3
  refine hk _ (sq16 _) _ (sq16 _) _ (sq16 _) _ (sq16 _) ?_ c2 c3
  rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · right; push_cast; exact odd16 _
  · left; push_cast; exact odd16 _

theorem sign1 (m a Z : ℤ) (ha : a ≠ 0) (hZ : Z ^ 2 = a ^ 2 * (m * ((m - 34 * a ^ 2) * (m + 34 * a ^ 2))))
    (h1 : 0 < m) (h2 : m - 34 * a ^ 2 < 0) : False := by
  have p : 0 < a ^ 2 := by positivity
  have h3 : 0 < m + 34 * a ^ 2 := by linarith
  have : m * ((m - 34 * a ^ 2) * (m + 34 * a ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg h1 (mul_neg_of_neg_of_pos h2 h3)
  have := mul_neg_of_pos_of_neg p this
  rw [← hZ] at this
  nlinarith [sq_nonneg Z]

theorem sign2 (m a : ℤ) (h1 : m < 0) (h2 : 0 < m - 34 * a ^ 2) : False := by
  nlinarith [sq_nonneg a]

/-! ### the image set -/

open Classical

theorem sq_one' : sq (1 : ℚ) = 0 := by simpa using sq_pow_two (1 : ℚ) one_ne_zero

theorem sq_scale (d r : ℚ) (hd : d ≠ 0) (hr : r ≠ 0) : sq (d * r ^ 2) = sq d := by
  rw [sq_mul d (r ^ 2) hd (pow_ne_zero 2 hr), sq_pow_two r hr]; simp

noncomputable def S : Finset (Q2 × Q2) :=
  [(sq 1, sq 1), (sq 1, sq 17), (sq 2, sq 2), (sq 2, sq 34), (sq 17, sq 1), (sq 17, sq 17),
   (sq 34, sq 2), (sq 34, sq 34), (sq (-1), sq (-2)), (sq (-1), sq (-34)), (sq (-2), sq (-1)),
   (sq (-2), sq (-17)), (sq (-17), sq (-2)), (sq (-17), sq (-34)), (sq (-34), sq (-1)),
   (sq (-34), sq (-17))].toFinset

theorem S_card : S.card ≤ 16 := by
  unfold S; exact (List.toFinset_card_le _).trans (by simp)

set_option maxHeartbeats 4000000 in
theorem image_generic (x y : ℚ) (he : y ^ 2 = x ^ 3 - 1156 * x) (hy : y ≠ 0) :
    (sq x, sq (x - 34)) ∈ S := by
  have hx0 : x ≠ 0 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  have hx34 : x ≠ 34 := by rintro rfl; apply hy; nlinarith [sq_nonneg y]
  obtain ⟨m, a, Z, ha, hco, hxm, hZ⟩ := int_model x y he hy
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hm0 : m ≠ 0 := by rintro rfl; apply hx0; rw [hxm]; simp
  have hm34 : m - 34 * a ^ 2 ≠ 0 := by
    intro h0; apply hx34; rw [hxm]
    have : (m : ℚ) = 34 * (a : ℚ) ^ 2 := by exact_mod_cast (sub_eq_zero.1 h0)
    rw [this]; field_simp
  obtain ⟨g1, s1, hg1, hs1⟩ := first_int m (a ^ 2) Z hm0 hco hZ
  obtain ⟨g2, s2, hg2, hs2⟩ := second_int m (a ^ 2) Z hm34 hco hZ
  obtain ⟨d1, A, hd1, hm⟩ := mred m g1 s1 (dvd_trans hg1 (by norm_num)) hs1
  obtain ⟨d2, B, hd2, hm2⟩ := mred (m - 34 * a ^ 2) g2 s2 hg2 hs2
  subst hm
  have hA : A ≠ 0 := by rintro rfl; apply hm0; ring
  have hB : B ≠ 0 := by rintro rfl; apply hm34; rw [hm2]; ring
  have hd1z : d1 ≠ 0 := by rintro rfl; apply hm0; ring
  have hd2z : d2 ≠ 0 := by rintro rfl; apply hm34; rw [hm2]; ring
  have pA : 0 < A ^ 2 := by positivity
  have pB : 0 < B ^ 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K ^ 2 = d1 * d2 * (d1 * A ^ 2 + 34 * a ^ 2) := by
    have hZ' : Z ^ 2 = (a * A * B) ^ 2 * (d1 * d2 * (d1 * A ^ 2 + 34 * a ^ 2)) := by
      rw [hZ, hm2]; ring
    have hne : a * A * B ≠ 0 := mul_ne_zero (mul_ne_zero ha hA) hB
    have hdvd : a * A * B ∣ Z := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hZ'⟩
    obtain ⟨K, hK⟩ := hdvd
    refine ⟨K, ?_⟩
    have : (a * A * B) ^ 2 * K ^ 2 = (a * A * B) ^ 2 * (d1 * d2 * (d1 * A ^ 2 + 34 * a ^ 2)) := by
      rw [← hZ', hK]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hne) this
  have hp : Odd a ∨ Odd A := by
    by_contra hc
    push_neg at hc
    rw [Int.not_odd_iff_even, Int.not_odd_iff_even] at hc
    obtain ⟨⟨r, hr⟩, ⟨t, ht⟩⟩ := hc
    have h2a : (2 : ℤ) ∣ a ^ 2 := ⟨2 * r ^ 2, by rw [hr]; ring⟩
    have h2m : (2 : ℤ) ∣ d1 * A ^ 2 := ⟨2 * d1 * t ^ 2, by rw [ht]; ring⟩
    have := hco.isUnit_of_dvd' h2a h2m
    rw [Int.isUnit_iff] at this; omega
  have h2 : d1 * A ^ 2 - d2 * B ^ 2 = 34 * a ^ 2 := by linear_combination hm2
  have h3 : d1 * d2 * (d1 * A ^ 2 + 34 * a ^ 2) = K ^ 2 := hK.symm
  have q2 : (d1 : ℚ) * (A : ℚ) ^ 2 - 34 * (a : ℚ) ^ 2 = (d2 : ℚ) * (B : ℚ) ^ 2 := by
    exact_mod_cast hm2
  have ex1 : x = (d1 : ℚ) * ((A : ℚ) / a) ^ 2 := by
    rw [hxm]; push_cast; field_simp
  have ex2 : x - 34 = (d2 : ℚ) * ((B : ℚ) / a) ^ 2 := by
    rw [hxm]; push_cast; field_simp
    first | linear_combination q2 | linear_combination -q2 | linear_combination (a : ℚ) ^ 2 * q2
  have hAa : (A : ℚ) / a ≠ 0 := div_ne_zero (by exact_mod_cast hA) haq
  have hBa : (B : ℚ) / a ≠ 0 := div_ne_zero (by exact_mod_cast hB) haq
  rw [ex2, ex1, sq_scale _ _ (by exact_mod_cast hd1z) hAa, sq_scale _ _ (by exact_mod_cast hd2z) hBa]
  simp only [D8, List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
  rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (simp [S]; done)
  | (exfalso; exact sign1 _ a Z ha hZ (by linarith) (by rw [hm2]; linarith))
  | (exfalso; exact sign2 _ a (by linarith) (by rw [hm2]; linarith))
  | (exfalso; exact two_adic _ _ (by decide) A B a K hp h2 h3)

/-! ### δ is a homomorphism; kernel; image -/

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

theorem sq_34_ne : sq (34 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 34 (by norm_num) h
  exact not_sq34 r hr.symm

theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E34.negY x 0 = 0 := by simp [E34, Affine.negY]

theorem add_tors (x1 x2 : ℚ) (h1 : E34.Nonsingular x1 0) (h2 : E34.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-1156) else sq (-x1 - x2),
       if -x1 - x2 = 34 then sq 2312 else sq (-x1 - x2 - 34)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E34.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E34.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E34.addX x1 x2 (E34.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E34]
  rw [hX]

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E34.Nonsingular x 0) : x = 0 ∨ x = 34 ∨ x = -34 := by
  have he := eqn h
  have : x * (x - 34) * (x + 34) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x013 (x y : ℚ) (h : E34.Nonsingular x y) (hx : x = 0 ∨ x = 34) : y = 0 := by
  have he := eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E34.Nonsingular x1 y1) (h2 : E34.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a13 : x1 ≠ 34) (b0 : x2 ≠ 0) (b13 : x2 ≠ 34) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := eqn h1
    have e2 := eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E34, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a13).symm
      · exact δ_double x1 y2 h1 hy0 a0 a13
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E34.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E34, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a13
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a13 b0 b13

theorem δ_add_P_T13 (x y : ℚ) (h : E34.Nonsingular x y) (h13 : E34.Nonsingular 34 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a13 : x ≠ 34) :
    δfun (.some x y h + .some 34 0 h13) = δfun (.some x y h) + δfun (.some 34 0 h13) := by
  have he := eqn h
  have am13 : x ≠ -34 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d13 : x - 34 ≠ 0 := sub_ne_zero.2 a13
  have p13 : x + 34 ≠ 0 := by intro h'; apply am13; linarith
  have hxy : ¬(x = 34 ∧ y = E34.negY 34 0) := fun h' => a13 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E34.slope x 34 y 0 = (y - 0) / (x - 34) := Affine.slope_of_X_ne a13
  have hX : E34.addX x 34 (E34.slope x 34 y 0) = 34 * (x + 34) / (x - 34) := by
    rw [Affine.addX, hl]; simp [E34]
    rw [div_pow, eq_div_iff d13]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 34) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 34)) * he
  rw [hX]
  have c0 : 34 * (x + 34) / (x - 34) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p13) d13
  have c13' : 34 * (x + 34) / (x - 34) - 34 = 2312 / (x - 34) := by field_simp; ring
  have c13 : 34 * (x + 34) / (x - 34) ≠ 34 := by
    intro hc; have : 2312 / (x - 34) = 0 := by rw [← c13', hc]; ring
    exact (div_ne_zero (by norm_num) d13) this
  rw [if_neg c0, if_neg c13, if_neg a0, if_neg a13, if_neg (by norm_num : (34 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c13']
  refine Prod.ext (sq_chord x 34 _ (34 * y / (x - 34)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 34) 2312 _ 2312 d13 (by norm_num) (div_ne_zero (by norm_num) d13) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-1156 * (x - 34)) * he
    | linear_combination (-1156) * he
  · field_simp

theorem δ_add_T0 (P : E34.Point) (h0 : E34.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x013 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx13 : x = 34
  · subst hx13
    have := y_of_x013 34 y h (Or.inr rfl); subst this
    rw [add_tors 34 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    refine ⟨?_, ?_⟩
    · show sq (-34) = sq 34 + sq (-1156)
      rw [sqm 34 (-1156) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-34) _ 34 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-68) = sq 2312 + sq (-34)
      rw [sqm 2312 (-34) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-68) _ 34 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -34 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    subst hm13
    rw [add_tors (-34) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    refine ⟨?_, ?_⟩
    · show sq 34 = sq (-34) + sq (-1156)
      rw [sqm (-34) (-1156) (by norm_num) (by norm_num)]
      exact (sq_eq_of 34 _ 34 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 2312 = sq (-68) + sq (-34)
      rw [sqm (-68) (-34) (by norm_num) (by norm_num)]
      exact (sq_eq_of 2312 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx13

theorem δ_add_T13 (P : E34.Point) (h13 : E34.Nonsingular 34 0) :
    δfun (P + .some 34 0 h13) = δfun P + δfun (.some 34 0 h13) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x013 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 34 h h13 (by norm_num), δfun_some, δfun_some]
    norm_num
    refine ⟨?_, ?_⟩
    · show sq (-34) = sq (-1156) + sq 34
      rw [sqm (-1156) 34 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-34) _ 34 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-68) = sq (-34) + sq 2312
      rw [sqm (-34) 2312 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-68) _ 34 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx13 : x = 34
  · subst hx13
    have := y_of_x013 34 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 34).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -34 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    subst hm13
    rw [add_tors (-34) 34 h h13 (by norm_num), δfun_some, δfun_some]
    norm_num
    refine ⟨?_, ?_⟩
    · show sq (-1156) = sq (-34) + sq 34
      rw [sqm (-34) 34 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-1156) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-34) = sq (-68) + sq 2312
      rw [sqm (-68) 2312 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-34) _ 68 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T13 x y h h13 hy hx0 hx13

theorem δ_add_all (P Q : E34.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x013 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b13 : x2 = 34
  · subst b13; have := y_of_x013 34 y2 h2 (Or.inr rfl); subst this; exact δ_add_T13 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x013 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a13 : x1 = 34
  · subst a13; have := y_of_x013 34 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T13, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a13 b0 b13

noncomputable def δh : E34.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E34.Point) 2).range := by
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
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-1156) (by norm_num))
    by_cases hx13 : x = 34
    · rw [if_neg hx0, hx13] at h1; exact absurd h1 sq_34_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx13] at h2
    by_cases hy : y = 0
    · subst hy
      have hm13 : x = -34 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
      rw [hm13] at h1; exact absurd h1 (sq_neg_ne (-34) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 34) (sub_ne_zero.2 hx13) h2
    have he := eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 34 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E34.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]
    rw [show (-1156 : ℚ) = -1 * 34 ^ 2 by norm_num, sq_scale (-1) 34 (by norm_num) (by norm_num)]
    norm_num; simp [S]
  by_cases hx13 : x = 34
  · rw [if_neg hx0, if_pos hx13, hx13]
    rw [show (2312 : ℚ) = 2 * 34 ^ 2 by norm_num, sq_scale 2 34 (by norm_num) (by norm_num)]
    simp [S]
  rw [if_neg hx0, if_neg hx13]
  by_cases hy : y = 0
  · subst hy
    have hm13 : x = -34 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx13 | exact h'
    rw [hm13, show (-34 : ℚ) - 34 = -17 * 2 ^ 2 by norm_num, sq_scale (-17) 2 (by norm_num) (by norm_num)]
    simp [S]
  exact image_generic x y (by have := eqn h; linear_combination this) hy

theorem descent_bound :
    Nat.card (E34.Point ⧸ (zsmulAddGroupHom (α := E34.Point) 2).range) ≤ 16 :=
  (card_quot_two_le_of_descent δh δh_ker S δh_img).trans S_card

end R2D

#print axioms R2D.descent_bound


/-! ## E34 rank EXACTLY 2: lower bound (R2.rank_ge_two) + 2-descent (R2D.descent_bound). -/

theorem E34_same_curve : R2D.E34 = R2.E := rfl

theorem E34_rank_eq_two [Module.Finite ℤ R2.E.Point] : Module.finrank ℤ R2.E.Point = 2 :=
  R2.rank_eq_two_of_descent (by convert R2D.descent_bound <;> exact E34_same_curve.symm)

#print axioms E34_rank_eq_two

/-- The close, refired: only the analytic data (A) remains (rank side now fully CLEAN). -/
theorem E34_weakBSD_of_A [Module.Finite ℤ R2.E.Point]
    (L Λ G : ℂ → ℂ) (hc : HasseWeil.HasMeromorphicContinuation R2.E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (hL1 : L 1 = 0)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD R2.E :=
  R2A.weakBSD_rank_two_template R2.E L Λ G hc hLa hGa hG1 hΛ hΛa hsym hL1 h2 E34_rank_eq_two

#print axioms E34_weakBSD_of_A

/-! ## /solve step 9 (/jspace): EXACT ZERO BY INTEGRALITY - the Manin-Drinfeld move, general.
PARI receipt (gapiso/integral.gp): over 97 squarefree n <= 160 the twisted level-32 symbol sum S(n) is an
INTEGER every time, and S(n) = 0 <=> analytic rank >= 1 in 97/97. So L(1) = c * S with S in Z, and the
exact zero needs only |L(1)| < |c|: an interval certificate (the estate's head/tail machinery), not 16
exact symbol values. -/

namespace ExactZero
open Complex

/-- An integer multiple of c that is smaller than |c| vanishes. -/
theorem zero_of_int_mul_small {c v : ℂ} {S : ℤ} (hc : c ≠ 0) (hv : v = c * S) (hsmall : ‖v‖ < ‖c‖) :
    v = 0 := by
  have hS : S = 0 := by
    by_contra hS
    have h1 : (1 : ℝ) ≤ ‖(S : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hS
    have : ‖c‖ ≤ ‖v‖ := by
      rw [hv, norm_mul]
      calc ‖c‖ = ‖c‖ * 1 := (mul_one _).symm
        _ ≤ ‖c‖ * ‖(S : ℂ)‖ := by gcongr
    linarith
  rw [hv, hS]; simp

/-- **General rank-2 criterion with the exact zero replaced by INTEGRALITY + SMALLNESS** (any E/Q). -/
theorem weakBSD_rank_two_of_integrality (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s)
    (c : ℂ) (S : ℤ) (hc0 : c ≠ 0) (hint : L 1 = c * S) (hsmall : ‖L 1‖ < ‖c‖)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) (hr : Module.finrank ℤ E.Point = 2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  R2A.weakBSD_rank_two_template E L Λ G hc hLa hGa hG1 hΛ hΛa hsym
    (zero_of_int_mul_small hc0 hint hsmall) h2 hr

end ExactZero

#print axioms ExactZero.zero_of_int_mul_small
#print axioms ExactZero.weakBSD_rank_two_of_integrality

/-- **THE E34 CLOSE, refired at its four exact gaps** (rank side fully CLEAN: E34_rank_eq_two). -/
theorem E34_weakBSD_close [Module.Finite ℤ R2.E.Point] :
    WeierstrassCurve.Affine.NumberField.WeakBSD R2.E := by
  -- (A1) continuation with the sign +1 functional equation (theta twist of E32 by chi_136)
  have A1 : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation R2.E L ∧ AnalyticAt ℂ L 1 ∧
      AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
      (∀ s, Λ (2 - s) = Λ s) ∧
      -- (A2) Birch twist + symbol integrality: L(1) = c * S(34), S(34) in Z  (PARI: S(34) = 0)
      (∃ c : ℂ, c ≠ 0 ∧ ∃ S : ℤ, L 1 = c * S ∧
      -- (A3) the interval bound |L(1)| < |c|  (PARI: L(1) ~ 2e-42)
        ‖L 1‖ < ‖c‖) ∧
      -- (A4) the leading term  (PARI: L''(1)/2 = 6.385)
      iteratedDeriv 2 Λ 1 ≠ 0 := by
    sorry
  obtain ⟨L, Λ, G, hc, hLa, hGa, hG1, hΛ, hΛa, hsym, ⟨c, hc0, S, hint, hsmall⟩, h2⟩ := A1
  exact ExactZero.weakBSD_rank_two_of_integrality R2.E L Λ G hc hLa hGa hG1 hΛ hΛa hsym c S hc0
    hint hsmall h2 E34_rank_eq_two

#print axioms E34_weakBSD_close
