import E41Bridge
import E41MW
import FormalConjectures.Millennium.BSD

open Complex

namespace R2n41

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

/-! ## E41 (generated by gen_rank2.py) -/


abbrev E : WeierstrassCurve.Affine ℚ := Wn 41

instance : WeierstrassCurve.IsElliptic (Wn 41) :=
  ⟨by rw [isUnit_iff_ne_zero]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩

theorem ns {x y : ℚ} (e : y ^ 2 = x ^ 3 - 41 ^ 2 * x) : E.Nonsingular x y :=
  equation_iff_nonsingular.mp ((Affine.equation_iff _ _).mpr (by
    simp only [Wn, WeierstrassCurve.toAffine]; linear_combination e))

theorem hP : E.Nonsingular (-9 : ℚ) (120 : ℚ) := ns (by norm_num)
theorem hQ : E.Nonsingular (841 : ℚ) (24360 : ℚ) := ns (by norm_num)
theorem h0 : E.Nonsingular 0 0 := ns (by norm_num)
theorem h1 : E.Nonsingular 41 0 := ns (by norm_num)
theorem h2 : E.Nonsingular (-41) 0 := ns (by norm_num)

noncomputable def P : E.Point := Point.some (-9 : ℚ) (120 : ℚ) hP
noncomputable def Q : E.Point := Point.some (841 : ℚ) (24360 : ℚ) hQ

theorem some_x_congr {x x' y : ℚ} {h : E.Nonsingular x y} (e : x = x') :
    ∃ h' : E.Nonsingular x' y, Point.some x y h = Point.some x' y h' := by
  subst e; exact ⟨h, rfl⟩

theorem hS : ∃ y h, P + Q = Point.some (-135424 / 7225 : ℚ) y h := by
  unfold P Q
  rw [Point.add_of_X_ne (by norm_num : (-9 : ℚ) ≠ (841 : ℚ))]
  have e : E.addX (-9 : ℚ) (841 : ℚ) (E.slope (-9 : ℚ) (841 : ℚ) (120 : ℚ) (24360 : ℚ)) = (-135424 / 7225 : ℚ) := by
    rw [Affine.slope_of_X_ne (by norm_num)]
    simp only [Affine.addX, Wn, WeierstrassCurve.toAffine]
    norm_num
  generalize_proofs hns
  revert hns
  rw [e]
  intro hns
  exact ⟨_, hns, rfl⟩

/-- the three 2-torsion points are not doubles -/
theorem T_not_double {x : ℚ} {h : E.Nonsingular x 0} (hx : x = 0 ∨ x = 41 ∨ x = -41)
    (Z : E.Point) : Point.some x 0 h ≠ (2 : ℤ) • Z := by
  intro H
  have hs := sq_of_two_zsmul H
  rcases hx with rfl | rfl | rfl
  · exact nsq_neg (by norm_num) hs.2.1
  · exact nsq_rat 41 41 (by norm_num) (nsq_nat 41 6 (by norm_num) (by norm_num)) hs.1
  · exact nsq_neg (by norm_num) hs.1

/-- core descent step: a point Pt with given x is not in (torsion) + 2E. -/
theorem not_double_tors {x y : ℚ} {h : E.Nonsingular x y} (hx0 : x ≠ 0) (hx1 : x ≠ 41)
    (hx2 : x ≠ -41)
    (c0 : ¬ (IsSquare x ∧ IsSquare (x - 41) ∧ IsSquare (x + 41)))
    (c1 : ¬ (IsSquare (-41 ^ 2 / x) ∧ IsSquare (-41 ^ 2 / x - 41) ∧ IsSquare (-41 ^ 2 / x + 41)))
    (c2 : ¬ (IsSquare (41 * (x + 41) / (x - 41)) ∧ IsSquare (41 * (x + 41) / (x - 41) - 41) ∧
      IsSquare (41 * (x + 41) / (x - 41) + 41)))
    (c3 : ¬ (IsSquare (-41 * (x - 41) / (x + 41)) ∧ IsSquare (-41 * (x - 41) / (x + 41) - 41) ∧
      IsSquare (-41 * (x - 41) / (x + 41) + 41)))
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
  · intro hs; apply nsq_rat (1312 / 9 : ℚ) 1312 (by norm_num) (nsq_nat 1312 36 (by norm_num) (by norm_num))
    have e : (-41 ^ 2 / (-9 : ℚ) - 41) = (1312 / 9 : ℚ) := by norm_num
    rw [← e]; exact hs.2.1
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (1025 / 16 : ℚ) 1025 (by norm_num) (nsq_nat 1025 32 (by norm_num) (by norm_num))
    have e : (-41 * ((-9 : ℚ) - 41) / ((-9 : ℚ) + 41)) = (1025 / 16 : ℚ) := by norm_num
    rw [← e]; exact hs.1

theorem Q_nd (M : E.Point) (hM : (2 : ℤ) • M = 0) (Z : E.Point) : Q + M ≠ (2 : ℤ) • Z := by
  unfold Q
  refine not_double_tors (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ M hM Z
  · intro hs; apply nsq_rat (800 : ℚ) 800 (by norm_num) (nsq_nat 800 28 (by norm_num) (by norm_num))
    have e : ((841 : ℚ) - 41) = (800 : ℚ) := by norm_num
    rw [← e]; exact hs.2.1
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (18081 / 400 : ℚ) 18081 (by norm_num) (nsq_nat 18081 134 (by norm_num) (by norm_num))
    have e : (41 * ((841 : ℚ) + 41) / ((841 : ℚ) - 41)) = (18081 / 400 : ℚ) := by norm_num
    rw [← e]; exact hs.1
  · exact fun hs => nsq_neg (by norm_num) hs.1

theorem S_nd (M : E.Point) (hM : (2 : ℤ) • M = 0) (Z : E.Point) : P + Q + M ≠ (2 : ℤ) • Z := by
  obtain ⟨yS, hS', e⟩ := hS
  rw [e]
  refine not_double_tors (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ M hM Z
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (6592841 / 135424 : ℚ) 6592841 (by norm_num) (nsq_nat 6592841 2567 (by norm_num) (by norm_num))
    have e : (-41 ^ 2 / (-135424 / 7225 : ℚ) - 41) = (6592841 / 135424 : ℚ) := by norm_num
    rw [← e]; exact hs.2.1
  · exact fun hs => nsq_neg (by norm_num) hs.1
  · intro hs; apply nsq_rat (17697609 / 160801 : ℚ) 17697609 (by norm_num) (nsq_nat 17697609 4206 (by norm_num) (by norm_num))
    have e : (-41 * ((-135424 / 7225 : ℚ) - 41) / ((-135424 / 7225 : ℚ) + 41)) = (17697609 / 160801 : ℚ) := by norm_num
    rw [← e]; exact hs.1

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

end R2n41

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

namespace R2n41
open WeierstrassCurve WeierstrassCurve.Affine

theorem two_tors_some {x : ℚ} (h : E.Nonsingular x 0) : (2 : ℤ) • (Point.some x 0 h : E.Point) = 0 := by
  rw [two_zsmul]
  exact Point.add_of_Y_eq rfl (by rw [negY_eq, neg_zero])

theorem two_torsion_card : ∃ T2 : Finset E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
  classical
  refine ⟨{0, Point.some 0 0 h0, Point.some 41 0 h1, Point.some (-41) 0 h2}, ?_, ?_⟩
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

/-- rank(E41) = 2 from the descent count 16 (lower bound CLEAN: rank_ge_two). -/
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

end R2n41

theorem E41_same_curve : (EnT41.EnQ 41).toAffine = R2n41.E := by
  simp [R2n41.Wn, EnT41.EnQ]


/-! ## /solve#2 step 1: THE FROZEN TARGET at E41, now with NO instance hypothesis (Mordell-Weil CLEAN). -/

theorem weakBSD_of_bridge_data (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (h2 : iteratedDeriv 2 Λ 1 ≠ 0)
    (hΛ1 : Λ 1 = 0) (hr : Module.finrank ℤ E.Point = 2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hL1 : L 1 = 0 := by
    rw [hΛ] at hΛ1
    exact (mul_eq_zero.mp hΛ1).resolve_left hG1
  exact R2A.weakBSD_rank_two_template E L Λ G hc hLa hGa hG1 hΛ hΛa hsym hL1 h2 hr

/-- **`WeakBSD` for E41: y² = x³ − 1681x (analytic rank 2)** - no instance argument. Every input CLEAN
(descent, Mordell-Weil without the sorried library instance, rank = 2, sign +1 package, bridge with
Λ''(1) ≥ 200) except THE GAP: Λ(1) = 0 for the bridge's completed L-function. -/
theorem E41_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD R2n41.E := by
  haveI : Module.Finite ℤ R2n41.E.Point := R2D41.E41_MordellWeil
  have hD : Nat.card (R2n41.E.Point ⧸ (zsmulAddGroupHom (α := R2n41.E.Point) 2).range) ≤ 16 := by
    have hsame : R2D41.E41 = R2n41.E := rfl
    convert R2D41.descent_bound <;> exact hsame.symm
  obtain ⟨L, Λ, G, hcL, hLa, hGa, hG1, hΛ, hΛa, hsym, h2⟩ := B41.E41_bridge
  rw [E41_same_curve] at hcL
  -- THE GAP: Λ(1) = 0 (f32 now CLEAN-modular on Γ0(32); remaining = period map + twisted Farey identity)
  have hΛ1 : Λ 1 = 0 := by
    sorry
  exact weakBSD_of_bridge_data R2n41.E L Λ G hcL hLa hGa hG1 hΛ hΛa hsym h2 hΛ1
    (R2n41.rank_eq_two_of_descent hD)

#print axioms E41_weakBSD
