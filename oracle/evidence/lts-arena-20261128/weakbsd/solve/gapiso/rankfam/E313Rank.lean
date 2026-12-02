import Mathlib
import FormalConjectures.Millennium.BSD

/-!
# GAP-R2 volley 1 (/solve 2026-12-02, Claude Opus 5.5): E34 : y² = x³ − 1156x has rank ≥ 2.

E34 has analytic rank 2 (PARI ellanalyticrank, root number +1). Weak BSD for an analytic-rank-2
curve has never been kernel-checked. This volley: the two points (−16,120), (−2,48) are
Z-independent, by 2-descent written only with Mathlib's point arithmetic.

General lemma (every congruent curve y² = x³ − n²x): if P = 2Z then x, x − n, x + n are squares.
-/

namespace R2n313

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

/-! ## E313 (generated by gen_rank2.py) -/


abbrev E : WeierstrassCurve.Affine ℚ := Wn 313

instance : WeierstrassCurve.IsElliptic (Wn 313) :=
  ⟨by rw [isUnit_iff_ne_zero]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩

theorem ns {x y : ℚ} (e : y ^ 2 = x ^ 3 - 313 ^ 2 * x) : E.Nonsingular x y :=
  equation_iff_nonsingular.mp ((Affine.equation_iff _ _).mpr (by
    simp only [Wn, WeierstrassCurve.toAffine]; linear_combination e))

theorem hP : E.Nonsingular (97969 / 25 : ℚ) (30566328 / 125 : ℚ) := ns (by norm_num)
theorem hQ : E.Nonsingular (822354586936159225 / 2379003746601024 : ℚ) (316479792490654564069539085 / 116035983868584836832768 : ℚ) := ns (by norm_num)
theorem h0 : E.Nonsingular 0 0 := ns (by norm_num)
theorem h1 : E.Nonsingular 313 0 := ns (by norm_num)
theorem h2 : E.Nonsingular (-313) 0 := ns (by norm_num)

noncomputable def P : E.Point := Point.some (97969 / 25 : ℚ) (30566328 / 125 : ℚ) hP
noncomputable def Q : E.Point := Point.some (822354586936159225 / 2379003746601024 : ℚ) (316479792490654564069539085 / 116035983868584836832768 : ℚ) hQ

theorem some_x_congr {x x' y : ℚ} {h : E.Nonsingular x y} (e : x = x') :
    ∃ h' : E.Nonsingular x' y, Point.some x y h = Point.some x' y h' := by
  subst e; exact ⟨h, rfl⟩

theorem hS : ∃ y h, P + Q = Point.some (142165198074480025 / 450940556800321 : ℚ) y h := by
  unfold P Q
  rw [Point.add_of_X_ne (by norm_num : (97969 / 25 : ℚ) ≠ (822354586936159225 / 2379003746601024 : ℚ))]
  have e : E.addX (97969 / 25 : ℚ) (822354586936159225 / 2379003746601024 : ℚ) (E.slope (97969 / 25 : ℚ) (822354586936159225 / 2379003746601024 : ℚ) (30566328 / 125 : ℚ) (316479792490654564069539085 / 116035983868584836832768 : ℚ)) = (142165198074480025 / 450940556800321 : ℚ) := by
    rw [Affine.slope_of_X_ne (by norm_num)]
    simp only [Affine.addX, Wn, WeierstrassCurve.toAffine]
    norm_num
  generalize_proofs hns
  revert hns
  rw [e]
  intro hns
  exact ⟨_, hns, rfl⟩

/-- the three 2-torsion points are not doubles -/
theorem T_not_double {x : ℚ} {h : E.Nonsingular x 0} (hx : x = 0 ∨ x = 313 ∨ x = -313)
    (Z : E.Point) : Point.some x 0 h ≠ (2 : ℤ) • Z := by
  intro H
  have hs := sq_of_two_zsmul H
  rcases hx with rfl | rfl | rfl
  · exact nsq_neg (by norm_num) hs.2.1
  · exact nsq_rat 313 313 (by norm_num) (nsq_nat 313 17 (by norm_num) (by norm_num)) hs.1
  · exact nsq_neg (by norm_num) hs.1

/-- core descent step: a point Pt with given x is not in (torsion) + 2E. -/
theorem not_double_tors {x y : ℚ} {h : E.Nonsingular x y} (hx0 : x ≠ 0) (hx1 : x ≠ 313)
    (hx2 : x ≠ -313)
    (c0 : ¬ (IsSquare x ∧ IsSquare (x - 313) ∧ IsSquare (x + 313)))
    (c1 : ¬ (IsSquare (-313 ^ 2 / x) ∧ IsSquare (-313 ^ 2 / x - 313) ∧ IsSquare (-313 ^ 2 / x + 313)))
    (c2 : ¬ (IsSquare (313 * (x + 313) / (x - 313)) ∧ IsSquare (313 * (x + 313) / (x - 313) - 313) ∧
      IsSquare (313 * (x + 313) / (x - 313) + 313)))
    (c3 : ¬ (IsSquare (-313 * (x - 313) / (x + 313)) ∧ IsSquare (-313 * (x - 313) / (x + 313) - 313) ∧
      IsSquare (-313 * (x - 313) / (x + 313) + 313)))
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
  · intro hs; apply nsq_rat (90144 / 25 : ℚ) 90144 (by norm_num) (nsq_nat 90144 300 (by norm_num) (by norm_num))
    have e : ((97969 / 25 : ℚ) - 313) = (90144 / 25 : ℚ) := by norm_num
    rw [← e]; exact hs.2.1
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (52897 / 144 : ℚ) 52897 (by norm_num) (nsq_nat 52897 229 (by norm_num) (by norm_num))
    have e : (313 * ((97969 / 25 : ℚ) + 313) / ((97969 / 25 : ℚ) - 313)) = (52897 / 144 : ℚ) := by norm_num
    rw [← e]; exact hs.1
  · exact fun hs => nsq_neg (by norm_num) hs.1

theorem Q_nd (M : E.Point) (hM : (2 : ℤ) • M = 0) (Z : E.Point) : Q + M ≠ (2 : ℤ) • Z := by
  unfold Q
  refine not_double_tors (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ M hM Z
  · intro hs; apply nsq_rat (77726414250038713 / 2379003746601024 : ℚ) 77726414250038713 (by norm_num) (nsq_nat 77726414250038713 278794573 (by norm_num) (by norm_num))
    have e : ((822354586936159225 / 2379003746601024 : ℚ) - 313) = (77726414250038713 / 2379003746601024 : ℚ) := by norm_num
    rw [← e]; exact hs.2.1
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (1566982759622279737 / 248327202076801 : ℚ) 1566982759622279737 (by norm_num) (nsq_nat 1566982759622279737 1251791819 (by norm_num) (by norm_num))
    have e : (313 * ((822354586936159225 / 2379003746601024 : ℚ) + 313) / ((822354586936159225 / 2379003746601024 : ℚ) - 313)) = (1566982759622279737 / 248327202076801 : ℚ) := by norm_num
    rw [← e]; exact hs.1
  · exact fun hs => nsq_neg (by norm_num) hs.1

theorem S_nd (M : E.Point) (hM : (2 : ℤ) • M = 0) (Z : E.Point) : P + Q + M ≠ (2 : ℤ) • Z := by
  obtain ⟨yS, hS', e⟩ := hS
  rw [e]
  refine not_double_tors (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ M hM Z
  · intro hs; apply nsq_rat (1020803795979552 / 450940556800321 : ℚ) 1020803795979552 (by norm_num) (nsq_nat 1020803795979552 31950020 (by norm_num) (by norm_num))
    have e : ((142165198074480025 / 450940556800321 : ℚ) - 313) = (1020803795979552 / 450940556800321 : ℚ) := by norm_num
    rw [← e]; exact hs.2.1
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (44337951203241447937 / 510401897989776 : ℚ) 44337951203241447937 (by norm_num) (nsq_nat 44337951203241447937 6658674883 (by norm_num) (by norm_num))
    have e : (313 * ((142165198074480025 / 450940556800321 : ℚ) + 313) / ((142165198074480025 / 450940556800321 : ℚ) - 313)) = (44337951203241447937 / 510401897989776 : ℚ) := by norm_num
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

end R2n313

#print axioms R2n313.indep_aux
#print axioms R2n313.rank_ge_two
