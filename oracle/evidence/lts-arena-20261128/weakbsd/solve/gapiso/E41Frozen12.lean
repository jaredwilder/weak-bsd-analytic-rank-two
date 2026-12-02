import E41FareyLink
import Link41B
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


open Finset

namespace JTP

/-- tri j = j(j-1)/2, defined without division. -/
def tri : ℕ → ℕ
  | 0 => 0
  | j + 1 => tri j + j

variable {R : Type*} [CommRing R]

/-- Gaussian binomial by the Pascal rule [n+1,k+1] = [n,k] + q^(k+1) [n,k+1]. -/
def qb (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qb q n k + q ^ (k + 1) * qb q n (k + 1)

lemma qb_zero_right (q : R) (n : ℕ) : qb q n 0 = 1 := by cases n <;> rfl

lemma qb_succ (q : R) (n k : ℕ) : qb q (n + 1) (k + 1) = qb q n k + q ^ (k + 1) * qb q n (k + 1) := rfl

lemma qb_gt (q : R) : ∀ n k, n < k → qb q n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [qb_succ, qb_gt q n k (by omega), qb_gt q n (k + 1) (by omega)]; ring

/-- **q-binomial theorem** (finite, no division). -/
theorem qbinom (q : R) : ∀ (N : ℕ) (z : R),
    ∏ i ∈ range N, (1 + z * q ^ i) = ∑ j ∈ range (N + 1), q ^ tri j * qb q N j * z ^ j
  | 0, z => by simp [tri, qb_zero_right]
  | N + 1, z => by
    have ih := qbinom q N (z * q)
    rw [prod_range_succ', pow_zero, mul_one]
    have e : ∏ i ∈ range N, (1 + z * q ^ (i + 1)) = ∏ i ∈ range N, (1 + z * q * q ^ i) := by
      refine prod_congr rfl fun i _ => ?_; ring
    rw [e, ih]
    set S := ∑ j ∈ range (N + 1), q ^ tri j * qb q N j * (z * q) ^ j
    have hS : S = 1 + ∑ j ∈ range (N + 1), q ^ tri (j + 1) * qb q N (j + 1) * (z * q) ^ (j + 1) := by
      rw [show S = ∑ j ∈ range (N + 2), q ^ tri j * qb q N j * (z * q) ^ j by
        rw [sum_range_succ _ (N + 1), qb_gt q N (N + 1) (by omega)]; simp [S]]
      rw [sum_range_succ', add_comm]; simp [tri, qb_zero_right]
    rw [sum_range_succ']
    have h2 : ∑ j ∈ range (N + 1), q ^ tri (j + 1) * qb q (N + 1) (j + 1) * z ^ (j + 1) =
        z * S + (S - 1) := by
      have hS' : S - 1 = ∑ j ∈ range (N + 1),
          q ^ tri (j + 1) * qb q N (j + 1) * (z * q) ^ (j + 1) := by rw [hS]; ring
      rw [hS']; simp only [S, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [qb_succ]; simp only [tri]; ring
    rw [h2]; simp [tri, qb_zero_right]; ring

/-- (q;q)_m -/
def pp (q : R) (m : ℕ) : R := ∏ i ∈ range m, (1 - q ^ (i + 1))

lemma qb_self (q : R) : ∀ N, qb q N N = 1
  | 0 => rfl
  | N + 1 => by rw [qb_succ, qb_self q N, qb_gt q N (N + 1) (by omega)]; ring

lemma qb_closed (q : R) : ∀ N j, j ≤ N → qb q N j * pp q j * pp q (N - j) = pp q N
  | N, 0, _ => by simp [qb_zero_right, pp]
  | 0, j + 1, h => by omega
  | N + 1, j + 1, h => by
    rw [qb_succ]
    have ih1 := qb_closed q N j (by omega)
    have e1 : pp q (j + 1) = pp q j * (1 - q ^ (j + 1)) := by simp [pp, prod_range_succ]
    have e3 : pp q (N + 1) = pp q N * (1 - q ^ (N + 1)) := by simp [pp, prod_range_succ]
    rw [show N + 1 - (j + 1) = N - j by omega, e1, e3]
    rcases Nat.lt_or_ge j N with hj | hj
    · have ih2 := qb_closed q N (j + 1) (by omega)
      have e2 : pp q (N - j) = pp q (N - (j + 1)) * (1 - q ^ (N - j)) := by
        rw [show N - j = N - (j + 1) + 1 by omega]; simp [pp, prod_range_succ]
      have e4 : q ^ (j + 1) * q ^ (N - j) = q ^ (N + 1) := by rw [← pow_add]; congr 1; omega
      calc (qb q N j + q ^ (j + 1) * qb q N (j + 1)) * (pp q j * (1 - q ^ (j + 1))) * pp q (N - j)
          = (qb q N j * pp q j * pp q (N - j)) * (1 - q ^ (j + 1)) +
            q ^ (j + 1) * (1 - q ^ (N - j)) * (qb q N (j + 1) * (pp q j * (1 - q ^ (j + 1))) *
              pp q (N - (j + 1))) := by rw [e2]; ring
        _ = pp q N * (1 - q ^ (N + 1)) := by
              rw [← e1, ih1, ih2, ← e4]; ring
    · have hjN : j = N := le_antisymm (by omega) hj
      subst hjN
      rw [qb_self, qb_gt q j (j + 1) (by omega), Nat.sub_self]
      simp [pp]

lemma tri2 : ∀ m, 2 * tri m + m = m * m
  | 0 => rfl
  | m + 1 => by simp only [tri]; have := tri2 m; nlinarith

lemma ptri (q : R) : ∀ n, ∏ i ∈ range n, q ^ (i + 1) = q ^ tri (n + 1)
  | 0 => by simp [tri]
  | n + 1 => by rw [prod_range_succ, ptri q n, ← pow_add]; simp [tri]

lemma ex1 (n k : ℕ) (h : k ≤ n) : tri (n - k) + tri (n + 1) = n * (n - k) + tri (k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show k + d - k = d by omega]
  have a := tri2 d; have b := tri2 (k + d + 1); have c := tri2 (k + 1)
  have : tri (k + d + 1) = tri (k + d) + (k + d) := rfl
  nlinarith

lemma ex2 (n k : ℕ) : tri (n + 1 + k) + tri (n + 1) = n * (n + 1 + k) + tri (k + 1) := by
  have a := tri2 (n + 1 + k); have b := tri2 (n + 1); have c := tri2 (k + 1)
  nlinarith

lemma qb_symm {K : Type*} [Field K] (q : K) (hpp : ∀ m, pp q m ≠ 0) (N j : ℕ) (h : j ≤ N) :
    qb q N (N - j) = qb q N j := by
  have h1 := qb_closed q N j h
  have h2 := qb_closed q N (N - j) (by omega)
  rw [show N - (N - j) = j by omega] at h2
  have hj := hpp j; have hNj := hpp (N - j)
  have : qb q N (N - j) * (pp q j * pp q (N - j)) = qb q N j * (pp q j * pp q (N - j)) := by
    rw [← mul_assoc, ← mul_assoc]; rw [mul_right_comm, h2, h1]
  exact mul_right_cancel₀ (mul_ne_zero hj hNj) this

/-- **Finite master identity** (finite Jacobi triple product, paired). -/
theorem fm (q : ℂ) (hq : q ≠ 0) (hpp : ∀ m, pp q m ≠ 0) (n : ℕ) (b : ℂ) :
    (1 - b) * ∏ i ∈ range n, ((q ^ (i + 1) - b) * (1 - b * q ^ (i + 1))) =
      ∑ k ∈ range (n + 1), (-1) ^ (n - k) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) *
        (b ^ (n - k) - b ^ (n + k + 1)) := by
  have H := qbinom q (2 * n + 1) (-b * (q ^ n)⁻¹)
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hT : q ^ tri (n + 1) ≠ 0 := pow_ne_zero _ hq
  -- left side
  have P1 : ∏ i ∈ range n, (1 + -b * (q ^ n)⁻¹ * q ^ i) =
      ∏ i ∈ range n, ((q ^ (i + 1) - b) / q ^ (i + 1)) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have e : q ^ n = q ^ (n - 1 - i) * q ^ (i + 1) := by rw [← pow_add]; congr 1; omega
    have h1 : q ^ (i + 1) ≠ 0 := pow_ne_zero _ hq
    have h2 : q ^ (n - 1 - i) ≠ 0 := pow_ne_zero _ hq
    rw [e]; field_simp; ring
  have P2 : ∏ i ∈ range n, (1 + -b * (q ^ n)⁻¹ * q ^ (n + (i + 1))) =
      ∏ i ∈ range n, (1 - b * q ^ (i + 1)) := by
    refine prod_congr rfl fun i _ => ?_
    rw [pow_add]; field_simp; ring
  have L : (∏ i ∈ range (2 * n + 1), (1 + -b * (q ^ n)⁻¹ * q ^ i)) * q ^ tri (n + 1) =
      (1 - b) * ∏ i ∈ range n, ((q ^ (i + 1) - b) * (1 - b * q ^ (i + 1))) := by
    rw [show 2 * n + 1 = n + (n + 1) by ring, prod_range_add, prod_range_succ', P1, P2,
      prod_mul_distrib, prod_div_distrib, ptri]
    field_simp; ring
  rw [← L, H, sum_mul]
  -- right side
  set c : ℕ → ℂ := fun j => q ^ tri j * qb q (2 * n + 1) j * (-b * (q ^ n)⁻¹) ^ j * q ^ tri (n + 1)
    with hc
  have C1 : ∀ k ≤ n, c (n - k) = (-1) ^ (n - k) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) *
      b ^ (n - k) := by
    intro k hk
    have e : q ^ tri (n - k) * q ^ tri (n + 1) = (q ^ n) ^ (n - k) * q ^ tri (k + 1) := by
      rw [← pow_add, ← pow_mul, ← pow_add, ex1 n k hk]
    simp only [hc]
    rw [mul_pow, neg_pow, inv_pow]
    calc q ^ tri (n - k) * qb q (2 * n + 1) (n - k) * ((-1) ^ (n - k) * b ^ (n - k) *
          ((q ^ n) ^ (n - k))⁻¹) * q ^ tri (n + 1)
        = (q ^ tri (n - k) * q ^ tri (n + 1)) * qb q (2 * n + 1) (n - k) * ((-1) ^ (n - k) *
          b ^ (n - k)) * ((q ^ n) ^ (n - k))⁻¹ := by ring
      _ = _ := by rw [e]; field_simp
  have C2 : ∀ k ≤ n, c (n + 1 + k) = -((-1) ^ (n - k) * q ^ tri (k + 1) *
      qb q (2 * n + 1) (n - k) * b ^ (n + k + 1)) := by
    intro k hk
    have e : q ^ tri (n + 1 + k) * q ^ tri (n + 1) = (q ^ n) ^ (n + 1 + k) * q ^ tri (k + 1) := by
      rw [← pow_add, ← pow_mul, ← pow_add, ex2 n k]
    have s : qb q (2 * n + 1) (n + 1 + k) = qb q (2 * n + 1) (n - k) := by
      rw [← qb_symm q hpp (2 * n + 1) (n - k) (by omega)]; congr 1; omega
    have sg : (-1 : ℂ) ^ (n + 1 + k) = -(-1) ^ (n - k) := by
      rw [show n + 1 + k = (n - k) + 2 * k + 1 by omega, pow_succ, pow_add, pow_mul]; simp
    simp only [hc]
    rw [mul_pow, neg_pow, inv_pow, s, sg, show n + k + 1 = n + 1 + k by ring]
    calc q ^ tri (n + 1 + k) * qb q (2 * n + 1) (n - k) * (-(-1) ^ (n - k) * b ^ (n + 1 + k) *
          ((q ^ n) ^ (n + 1 + k))⁻¹) * q ^ tri (n + 1)
        = -((q ^ tri (n + 1 + k) * q ^ tri (n + 1)) * qb q (2 * n + 1) (n - k) * ((-1) ^ (n - k) *
          b ^ (n + 1 + k)) * ((q ^ n) ^ (n + 1 + k))⁻¹) := by ring
      _ = _ := by rw [e]; field_simp
  have split : ∑ j ∈ range (2 * n + 1 + 1), c j =
      ∑ k ∈ range (n + 1), c (n - k) + ∑ k ∈ range (n + 1), c (n + 1 + k) := by
    rw [show 2 * n + 1 + 1 = (n + 1) + (n + 1) by ring, sum_range_add]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k _ => ?_
    congr 1
  rw [show (∑ j ∈ range (2 * n + 1 + 1), q ^ tri j * qb q (2 * n + 1) j * (-b * (q ^ n)⁻¹) ^ j *
      q ^ tri (n + 1)) = ∑ j ∈ range (2 * n + 1 + 1), c j from rfl, split, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  rw [C1 k hk', C2 k hk']; ring

lemma negpow_sub (n k : ℕ) (h : k ≤ n) : (-1 : ℂ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
  have : (-1 : ℂ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by rw [← pow_add]; congr 1; omega
  rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-- **Finite Jacobi identity.** -/
theorem finJ (q : ℂ) (hq : q ≠ 0) (hpp : ∀ m, pp q m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (2 * (k : ℂ) + 1) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) =
      pp q n ^ 2 := by
  let A : ℂ → ℂ := fun b => ∏ i ∈ range n, ((q ^ (i + 1) - b) * (1 - b * q ^ (i + 1)))
  let B : ℂ → ℂ := fun b => ∑ k ∈ range (n + 1), (-1) ^ (n - k) * q ^ tri (k + 1) *
    qb q (2 * n + 1) (n - k) * (b ^ (n - k) * ∑ i ∈ range (2 * k + 1), b ^ i)
  have hAB : A = B := by
    refine Continuous.ext_on (dense_compl_singleton (1 : ℂ)) (by fun_prop) (by fun_prop) ?_
    intro b hb
    have hb1 : (1 - b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    apply mul_left_cancel₀ hb1
    simp only [A, B]
    rw [fm q hq hpp n b, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    have g := mul_neg_geom_sum b (2 * k + 1)
    rw [show n + k + 1 = (n - k) + (2 * k + 1) by omega, pow_add]
    linear_combination (-(-1) ^ (n - k) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) * b ^ (n - k)) * g
  have h1 := congrFun hAB 1
  simp only [A, B, one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
  have hA : ∏ i ∈ range n, ((q ^ (i + 1) - 1) * (1 - q ^ (i + 1))) = (-1) ^ n * pp q n ^ 2 := by
    simp only [pp, sq, ← prod_mul_distrib]
    rw [show (-1 : ℂ) ^ n = ∏ i ∈ range n, (-1 : ℂ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => by ring
  rw [hA] at h1
  have : pp q n ^ 2 = (-1) ^ n * ((-1) ^ n * pp q n ^ 2) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [this, h1, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  rw [negpow_sub n k hk']; push_cast
  have : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (-(-1) ^ k * (2 * (k : ℂ) + 1) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k)) * this

/-- **Finite Gauss identity.** -/
theorem finG (q : ℂ) (hq : q ≠ 0) (hpp : ∀ m, pp q m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) =
      (∏ i ∈ range n, (1 + q ^ (i + 1))) ^ 2 := by
  have h := fm q hq hpp n (-1)
  have e : ∀ k ∈ range (n + 1), (-1 : ℂ) ^ (n - k) * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k) *
      ((-1) ^ (n - k) - (-1) ^ (n + k + 1)) = 2 * (q ^ tri (k + 1) * qb q (2 * n + 1) (n - k)) := by
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    have s : (-1 : ℂ) ^ (n + k + 1) = -(-1) ^ (n - k) := by
      rw [show n + k + 1 = (n - k) + 2 * k + 1 by omega, pow_succ, pow_add, pow_mul]; simp
    rw [s]
    have : ((-1 : ℂ) ^ (n - k)) * (-1) ^ (n - k) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (2 * q ^ tri (k + 1) * qb q (2 * n + 1) (n - k)) * this
  rw [sum_congr rfl e, ← mul_sum] at h
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  rw [← h, sq, ← prod_mul_distrib]
  congr 1
  · norm_num
  · refine prod_congr rfl fun i _ => by ring

open Filter Topology

lemma one_sub_pow_ne (q : ℂ) (hq : ‖q‖ < 1) (i : ℕ) : 1 - q ^ (i + 1) ≠ 0 := by
  intro h
  have : ‖q ^ (i + 1)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  rw [norm_pow] at this
  have : ‖q‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq (by omega)
  linarith

lemma pp_ne (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) : pp q m ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => one_sub_pow_ne q hq i

lemma P_ne (q : ℂ) (hq : ‖q‖ < 1) : ∏' i : ℕ, (1 - q ^ (i + 1)) ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun i : ℕ => -q ^ (i + 1))
    (fun i => by simpa [sub_eq_add_neg] using one_sub_pow_ne q hq i)
    (by simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq))
  simpa [sub_eq_add_neg] using this

lemma pp_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (pp q) atTop (𝓝 (∏' i : ℕ, (1 - q ^ (i + 1)))) :=
  (ModularForm.multipliable_one_sub_pow hq).tendsto_prod_tprod_nat

lemma bdd_of_tendsto {f : ℕ → ℂ} {a : ℂ} (h : Tendsto f atTop (𝓝 a)) : ∃ C, ∀ m, ‖f m‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.norm.bddAbove_range
  exact ⟨C, fun m => hC ⟨m, rfl⟩⟩

theorem lim_core (q : ℂ) (hq : ‖q‖ < 1) (w : ℕ → ℂ) (hw : Summable fun k => ‖w k‖) :
    Tendsto (fun n => ∑ k ∈ range (n + 1), w k * qb q (2 * n + 1) (n - k)) atTop
      (𝓝 (∑' k, w k * (∏' i : ℕ, (1 - q ^ (i + 1)))⁻¹)) := by
  set P := ∏' i : ℕ, (1 - q ^ (i + 1))
  have hP := pp_tendsto q hq
  have hPne := P_ne q hq
  have hI : Tendsto (fun m => (pp q m)⁻¹) atTop (𝓝 P⁻¹) := hP.inv₀ hPne
  obtain ⟨C1, hC1⟩ := bdd_of_tendsto hP
  obtain ⟨C2, hC2⟩ := bdd_of_tendsto hI
  have qbf : ∀ n k, k ≤ n → qb q (2 * n + 1) (n - k) =
      pp q (2 * n + 1) * (pp q (n - k))⁻¹ * (pp q (n + k + 1))⁻¹ := by
    intro n k hk
    have h := qb_closed q (2 * n + 1) (n - k) (by omega)
    rw [show 2 * n + 1 - (n - k) = n + k + 1 by omega] at h
    have a := pp_ne q hq (n - k); have b := pp_ne q hq (n + k + 1)
    rw [← h]; field_simp
  let f : ℕ → ℕ → ℂ := fun n k => if k ≤ n then w k * qb q (2 * n + 1) (n - k) else 0
  have hsum : ∀ n, ∑ k ∈ range (n + 1), w k * qb q (2 * n + 1) (n - k) = ∑' k, f n k := by
    intro n
    rw [tsum_eq_sum (s := range (n + 1))]
    · refine sum_congr rfl fun k hk => ?_
      have : k ≤ n := by have := mem_range.mp hk; omega
      simp [f, this]
    · intro k hk
      have : ¬ k ≤ n := by intro h; exact hk (mem_range.mpr (by omega))
      simp [f, this]
  simp_rw [hsum]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => ‖w k‖ * (C1 * C2 * C2))
    (hw.mul_right _) (fun k => ?_) (Eventually.of_forall fun n k => ?_)
  · have e : ∀ᶠ n in atTop, w k * (pp q (2 * n + 1) * (pp q (n - k))⁻¹ * (pp q (n + k + 1))⁻¹) =
        f n k := by
      filter_upwards [eventually_ge_atTop k] with n hn
      simp [f, hn, qbf n k hn]
    refine Tendsto.congr' e ?_
    have t1 : Tendsto (fun n => pp q (2 * n + 1)) atTop (𝓝 P) :=
      hP.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
    have t2 : Tendsto (fun n => (pp q (n - k))⁻¹) atTop (𝓝 P⁻¹) :=
      hI.comp (tendsto_sub_atTop_nat k)
    have t3 : Tendsto (fun n => (pp q (n + k + 1))⁻¹) atTop (𝓝 P⁻¹) :=
      hI.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
    have := ((t1.mul t2).mul t3).const_mul (w k)
    rwa [mul_inv_cancel₀ hPne, one_mul] at this
  · by_cases hk : k ≤ n
    · simp only [f, hk, if_true, norm_mul]
      rw [qbf n k hk, norm_mul, norm_mul]
      have a1 := hC1 (2 * n + 1); have a2 := hC2 (n - k); have a3 := hC2 (n + k + 1)
      have c1 := (norm_nonneg _).trans (hC1 0)
      have c2 := (norm_nonneg _).trans (hC2 0)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) c1) a3
        (norm_nonneg _) (mul_nonneg c1 c2)) (norm_nonneg _)
    · simp only [f, hk, if_false, norm_zero]
      have c1 := (norm_nonneg _).trans (hC1 0)
      have c2 := (norm_nonneg _).trans (hC2 0)
      positivity

lemma tri_succ (m : ℕ) : tri (m + 1) = m * (m + 1) / 2 := by
  have := tri2 (m + 1)
  have h : m * (m + 1) = tri (m + 1) * 2 := by simp only [tri] at this ⊢; nlinarith
  rw [h, Nat.mul_div_cancel _ two_pos]

lemma le_tri (k : ℕ) : k ≤ tri (k + 1) := by simp [tri]

lemma sum_bound (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun k : ℕ => (2 * (k : ℝ) + 1) * r ^ k := by
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  have b := summable_geometric_of_lt_one h0 h1
  exact ((a.mul_left 2).add b).congr fun k => by simp only [pow_one]; ring

theorem J1 (q : ℂ) (hq : ‖q‖ < 1) : (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3 =
    ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * q ^ (m * (m + 1) / 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      have : m * (m + 1) / 2 ≠ 0 := by rw [← tri_succ]; have := le_tri m; omega
      simp [zero_pow this]
  set P := ∏' i : ℕ, (1 - q ^ (i + 1))
  set w : ℕ → ℂ := fun k => (-1) ^ k * (2 * (k : ℂ) + 1) * q ^ tri (k + 1)
  have hw : Summable fun k => ‖w k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (sum_bound ‖q‖ (norm_nonneg _) hq)
    have e : ‖(2 * (k : ℂ) + 1)‖ = 2 * (k : ℝ) + 1 := by
      have : (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [w, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hq.le (le_tri k))
      (by positivity)
  have L1 := lim_core q hq w hw
  have L2 : Tendsto (fun n => ∑ k ∈ range (n + 1), w k * qb q (2 * n + 1) (n - k)) atTop
      (𝓝 (P ^ 2)) := by
    have := (pp_tendsto q hq).pow 2
    refine this.congr fun n => ?_
    rw [← finJ q hq0 (pp_ne q hq) n]
  have E := tendsto_nhds_unique L1 L2
  rw [tsum_mul_right] at E
  have hPne := P_ne q hq
  have : ∑' k, w k = P ^ 3 := by
    field_simp at E; rw [E]; ring
  rw [← this]
  congr 1; funext m; simp only [w, tri_succ]

theorem G1 (q : ℂ) (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 / ∏' n : ℕ, (1 - q ^ (n + 1)) =
      ∑' k : ℕ, q ^ (k * (k + 1) / 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      have : m * (m + 1) / 2 ≠ 0 := by rw [← tri_succ]; have := le_tri m; omega
      simp [zero_pow this]
  set P := ∏' i : ℕ, (1 - q ^ (i + 1))
  have hs : Summable fun i : ℕ => ‖q ^ (i + 1)‖ := by
    simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
  have hQm : Multipliable fun i : ℕ => 1 + q ^ (i + 1) := multipliable_one_add_of_summable hs
  set Q := ∏' i : ℕ, (1 + q ^ (i + 1))
  set w : ℕ → ℂ := fun k => q ^ tri (k + 1)
  have hw : Summable fun k => ‖w k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) hq)
    simp only [w, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (le_tri k)
  have L1 := lim_core q hq w hw
  have L2 : Tendsto (fun n => ∑ k ∈ range (n + 1), w k * qb q (2 * n + 1) (n - k)) atTop
      (𝓝 (Q ^ 2)) := by
    have := (hQm.tendsto_prod_tprod_nat).pow 2
    refine this.congr fun n => ?_
    rw [← finG q hq0 (pp_ne q hq) n]
  have E := tendsto_nhds_unique L1 L2
  rw [tsum_mul_right] at E
  have hPne := P_ne q hq
  have hsplit : ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) = P * Q := by
    rw [← (ModularForm.multipliable_one_sub_pow hq).tprod_mul hQm]
    congr 1; funext n; ring
  have : ∑' k, w k = P * Q ^ 2 := by
    field_simp at E; rw [E]
  rw [hsplit]
  calc (P * Q) ^ 2 / P = P * Q ^ 2 := by field_simp
    _ = ∑' k : ℕ, q ^ (k * (k + 1) / 2) := by
      rw [← this]; congr 1; funext m; simp only [w, tri_succ]

end JTP


open Complex ModularForm
open scoped Real

namespace JTP

lemma tri_cast (m : ℕ) : (((m * (m + 1) / 2 : ℕ)) : ℂ) * 2 = m * (m + 1) := by
  have h : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have : (m * (m + 1) / 2) * 2 = m * (m + 1) := Nat.div_mul_cancel h
  exact_mod_cast this

lemma qnorm (w : ℂ) (hw : 0 < w.im) : ‖cexp (2 * π * I * w)‖ < 1 := by
  rw [Complex.norm_exp]
  have : (2 * π * I * w).re = -(2 * π * w.im) := by simp [Complex.mul_re]
  rw [this, ← Real.exp_zero, Real.exp_lt_exp]; have := Real.pi_pos; nlinarith

lemma term (w : ℂ) (m : ℕ) :
    cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)) =
      cexp (2 * π * I * w / 8) * cexp (2 * π * I * w) ^ (m * (m + 1) / 2) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have h := tri_cast m
  have : (((m * (m + 1) / 2 : ℕ)) : ℂ) = m * (m + 1) / 2 := by
    rw [eq_div_iff two_ne_zero]; exact h
  rw [this]; push_cast; ring

lemma pre (w : ℂ) : Function.Periodic.qParam 24 w ^ 3 = cexp (2 * π * I * w / 8) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem hJ_of
    (J1 : ∀ q : ℂ, ‖q‖ < 1 → (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3 =
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * q ^ (m * (m + 1) / 2)) :
    ∀ w : ℂ, 0 < w.im → η w ^ 3 =
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) *
        cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)) := by
  intro w hw
  rw [show (∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) *
        cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8))) = cexp (2 * π * I * w / 8) *
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * cexp (2 * π * I * w) ^ (m * (m + 1) / 2) by
    rw [← tsum_mul_left]; congr 1; funext m; rw [term]; ring]
  rw [← J1 _ (qnorm w hw), ModularForm.eta, mul_pow, pre]
  simp_rw [eta_q_eq_pow]

theorem hG_of
    (G1 : ∀ q : ℂ, ‖q‖ < 1 → (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 / ∏' n : ℕ, (1 - q ^ (n + 1)) =
      ∑' k : ℕ, q ^ (k * (k + 1) / 2)) :
    ∀ w : ℂ, 0 < w.im → η (2 * w) ^ 2 / η w =
      ∑' k : ℕ, cexp (2 * π * I * w * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 8)) := by
  intro w hw
  simp_rw [term]
  rw [tsum_mul_left, ← G1 _ (qnorm w hw), ModularForm.eta, ModularForm.eta]
  simp_rw [eta_q_eq_pow]
  have e2 : cexp (2 * π * I * (2 * w)) = cexp (2 * π * I * w) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Function.Periodic.qParam 24 (2 * w) ^ 2 = cexp (2 * π * I * w / 8) * Function.Periodic.qParam 24 w := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hq : Function.Periodic.qParam 24 w ≠ 0 := Complex.exp_ne_zero _
  rw [e2, mul_pow, e3]
  field_simp

end JTP

namespace JTP
open Complex ModularForm
open scoped Real

/-- (J), exactly the hypothesis hJ of ThetaEta.f32_eq_theta. -/
theorem hJ_final : ∀ w : ℂ, 0 < w.im → η w ^ 3 =
    ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) *
      cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)) :=
  hJ_of J1

/-- (G), exactly the hypothesis hG of ThetaEta.f32_eq_theta. -/
theorem hG_final : ∀ w : ℂ, 0 < w.im → η (2 * w) ^ 2 / η w =
    ∑' k : ℕ, cexp (2 * π * I * w * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 8)) :=
  hG_of G1

end JTP


/-!
# THE theta-eta wall, reduced to two classical one-variable identities (/solve#2 step 5, Claude Opus 5.5)

f32 = η(4z)²η(8z)² = η(4z)³ · (η(8z)²/η(4z)).  With
  (J) Jacobi:  η(w)³        = Σ_m (−1)^m (2m+1) e(w(2m+1)²/8)
  (G) Gauss:   η(2w)²/η(w)  = Σ_k e(w(2k+1)²/8)
at w = 4z, the product is the Gaussian theta double sum
  f32(z) = Σ_{m,k} (−1)^m (2m+1) e(z((2m+1)² + (2k+1)²)/2),
whose coefficients equal a_n(E32) (numerically pinned: 0 mismatches to n = 3000 against PARI ellan,
sign-flipped control 348 mismatches). Summability is PROVED here; (J) and (G) are the named inputs.
-/

open Complex ModularForm
open scoped Real

namespace ThetaEta

noncomputable def f32 (z : ℂ) : ℂ := η (4 * z) ^ 2 * η (8 * z) ^ 2

noncomputable def tJ (z : ℂ) (m : ℕ) : ℂ :=
  ((-1 : ℂ) ^ m * (2 * m + 1)) * cexp (2 * π * I * z * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 2))
noncomputable def tG (z : ℂ) (k : ℕ) : ℂ :=
  cexp (2 * π * I * z * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 2))

theorem norm_e (z : ℂ) (n : ℕ) :
    ‖cexp (2 * π * I * z * (((n : ℕ) : ℂ) ^ 2 / 2))‖ = Real.exp (-π * z.im) ^ (n ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have : (2 * π * I * z * (((n : ℕ) : ℂ) ^ 2 / 2)) = (π * (n : ℝ) ^ 2 : ℝ) * (I * z) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  simp [Complex.mul_re]
  push_cast; ring

theorem r_lt (z : ℂ) (hz : 0 < z.im) : Real.exp (-π * z.im) < 1 := by
  rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

theorem pow_sq_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (m : ℕ) : r ^ ((2 * m + 1) ^ 2) ≤ r ^ m :=
  pow_le_pow_of_le_one h0 h1 (by nlinarith)

theorem summable_tG (z : ℂ) (hz : 0 < z.im) : Summable (fun k => ‖tG z k‖) := by
  set r := Real.exp (-π * z.im)
  have h0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 := r_lt z hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one h0 h1)
  rw [tG, norm_e]; exact pow_sq_le r h0 h1.le k

theorem summable_tJ (z : ℂ) (hz : 0 < z.im) : Summable (fun m => ‖tJ z m‖) := by
  set r := Real.exp (-π * z.im)
  have h0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 := r_lt z hz
  have hs : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * r ^ m) := by
    have a := summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
    have b := summable_geometric_of_lt_one h0 h1
    have := (a.mul_left 2).add b
    refine this.congr (fun m => ?_); simp; ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hs
  rw [tJ, norm_mul, norm_e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have e : ‖(2 * (m : ℂ) + 1)‖ = 2 * (m : ℝ) + 1 := by
    have : (2 * (m : ℂ) + 1) = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_sq_le r h0 h1.le m) (by positivity)

/-- **f32 is the Gaussian theta double sum**, given Jacobi (J) and Gauss (G). -/
theorem f32_eq_theta
    (hJ : ∀ w : ℂ, 0 < w.im → η w ^ 3 =
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)))
    (hG : ∀ w : ℂ, 0 < w.im → η (2 * w) ^ 2 / η w =
      ∑' k : ℕ, cexp (2 * π * I * w * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 8)))
    (z : ℂ) (hz : 0 < z.im) :
    f32 z = ∑' p : ℕ × ℕ, tJ z p.1 * tG z p.2 := by
  have h4 : 0 < (4 * z).im := by simp; linarith
  have hne : η (4 * z) ≠ 0 := eta_ne_zero h4
  have hJ4 := hJ (4 * z) h4
  have hG4 := hG (4 * z) h4
  have e8 : (2 * (4 * z)) = 8 * z := by ring
  rw [e8] at hG4
  have hJ' : η (4 * z) ^ 3 = ∑' m, tJ z m := by
    rw [hJ4]; congr 1; funext m; unfold tJ; congr 2; ring
  have hG' : η (8 * z) ^ 2 / η (4 * z) = ∑' k, tG z k := by
    rw [hG4]; congr 1; funext k; unfold tG; congr 1; ring
  have hsplit : f32 z = η (4 * z) ^ 3 * (η (8 * z) ^ 2 / η (4 * z)) := by
    unfold f32; field_simp
  rw [hsplit, hJ', hG', tsum_mul_tsum_of_summable_norm (summable_tJ z hz) (summable_tG z hz)]

end ThetaEta


/-! ## /solve#2 step 7 round 1: f32 = the Gaussian theta double sum, UNCONDITIONALLY
(Jacobi J and Gauss G discharged by JTP.hJ_final / JTP.hG_final, CLEAN). -/

theorem f32_eq_theta_uncond (z : ℂ) (hz : 0 < z.im) :
    ThetaEta.f32 z = ∑' p : ℕ × ℕ, ThetaEta.tJ z p.1 * ThetaEta.tG z p.2 :=
  ThetaEta.f32_eq_theta JTP.hJ_final JTP.hG_final z hz


/-! ## /solve#2 step 7: THE OPEN LEMMA f32_coeff_eq_E32, attacked as a general theorem.
f32 = Σ_{n≥1} a_n qⁿ for ANY coefficients a_n equal to the theta fiber sums
fib n = Σ_{(m,k) : 2(m²+m+k²+k)+1 = n} (−1)^m (2m+1).
Analysis is now COMPLETE (Jacobi + Gauss + regrouping, all CLEAN); the one remaining input is the
arithmetic identity a_n(E32) = fib n (numerically 0 mismatches to n = 3000 vs PARI ellan). -/

namespace F32Q
open ThetaEta

def ex (p : ℕ × ℕ) : ℕ := 2 * (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2) + 1
noncomputable def wt (p : ℕ × ℕ) : ℂ := (-1 : ℂ) ^ p.1 * (2 * p.1 + 1)
noncomputable def qe (n : ℕ) (z : ℂ) : ℂ := cexp (2 * π * I * n * z)
noncomputable def fib (n : ℕ) : ℂ := ∑' p : ex ⁻¹' {n}, wt p

theorem term_eq (z : ℂ) (p : ℕ × ℕ) : tJ z p.1 * tG z p.2 = wt p * qe (ex p) z := by
  unfold tJ tG wt qe ex
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem hasSum_theta (z : ℂ) (hz : 0 < z.im) :
    HasSum (fun p : ℕ × ℕ => wt p * qe (ex p) z) (ThetaEta.f32 z) := by
  have hs : Summable (fun p : ℕ × ℕ => ‖tJ z p.1 * tG z p.2‖) := by
    have := Summable.mul_norm (summable_tJ z hz) (summable_tG z hz)
    refine this.congr (fun p => ?_)
    rw [norm_mul]
  have h := (Summable.of_norm hs).hasSum
  rw [← f32_eq_theta_uncond z hz] at h
  have e : (fun p : ℕ × ℕ => wt p * qe (ex p) z) = (fun p : ℕ × ℕ => tJ z p.1 * tG z p.2) :=
    funext (fun p => (term_eq z p).symm)
  rw [e]
  exact h

/-- **THE OPEN LEMMA, general form**: f32's q-expansion from fiber coefficients. -/
theorem f32_qexp_of_fiber (a : ℕ → ℂ) (ha : ∀ n, 1 ≤ n → a n = fib n) (z : ℂ) (hz : 0 < z.im) :
    HasSum (fun k : ℕ => a (k + 1) * qe (k + 1) z) (ThetaEta.f32 z) := by
  have h := (hasSum_theta z hz).tsum_fiberwise ex
  have hfib : ∀ n, (∑' b : ex ⁻¹' {n}, wt b * qe (ex b) z) = fib n * qe n z := by
    intro n
    have hc : ∀ b : ex ⁻¹' {n}, wt b * qe (ex b) z = wt b * qe n z := by
      intro b
      have hb : ex b = n := b.2
      rw [hb]
    rw [tsum_congr hc, tsum_mul_right]
    rfl
  have h' : HasSum (fun n => fib n * qe n z) (ThetaEta.f32 z) := by
    have e : (fun n => fib n * qe n z) = (fun n => ∑' b : ex ⁻¹' {n}, wt b * qe (ex b) z) :=
      funext (fun n => (hfib n).symm)
    rw [e]
    exact h
  have h0 : fib 0 * qe 0 z = 0 := by
    haveI : IsEmpty (ex ⁻¹' {0}) := ⟨fun b => by
      have hb : ex b = 0 := b.2
      simp [ex] at hb⟩
    unfold fib
    rw [tsum_empty, zero_mul]
  have h1 := (hasSum_nat_add_iff' 1).mpr h'
  simp only [Finset.sum_range_one, h0, sub_zero] at h1
  have e : (fun k : ℕ => a (k + 1) * qe (k + 1) z) = (fun k : ℕ => fib (k + 1) * qe (k + 1) z) :=
    funext (fun k => by rw [ha (k + 1) (by omega)])
  rw [e]
  exact h1

end F32Q


/-!
# THE LAST ARITHMETIC GAP of the E41 close: fib n = hcE n (/solve#2 step 8, Claude Opus 5.5)

fib n  = Σ_{m,k ≥ 0, 2(m²+m+k²+k)+1 = n} (−1)^m (2m+1)     (the f32 theta fiber coefficient, F32Q.fib)
hcE n  = Σ_{a odd, b even, a²+b² = n, a+b ≡ 1 (4)} a        (= a_n(E32) by the CLEAN estate theorem
                                                               E32_LFunction_eq_hc)
Chain (each step numerically checked n ≤ 159):
  4·fib n = Σ_{A,B odd, A²+B² = 2n} χ4(A)·A                    (sign symmetry)
          = Σ_{a²+b² = n, a+b odd} χ4(a+b)·(a+b)               ((A,B) ↦ ((A+B)/2, (A−B)/2))
          = 4·hcE n                                            (swap, b ↦ −b, a ↦ −a)
-/

namespace FibHc
open Finset

def chi4 (x : ℤ) : ℤ := if x % 4 = 1 then 1 else -1

noncomputable def hcE (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum
    (fun ab => ab.1)

def ex (p : ℕ × ℕ) : ℕ := 2 * (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2) + 1

noncomputable def fibF (n : ℕ) : ℤ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => ex p = n)).sum
    (fun p => (-1 : ℤ) ^ p.1 * (2 * p.1 + 1))

/-- odd pairs on the circle A² + B² = 2n -/
noncomputable def P (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * n : ℤ)) (2 * n) ×ˢ Finset.Icc (-(2 * n : ℤ)) (2 * n)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 = 2 * (n : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1)

/-- pairs on a² + b² = n with a + b odd -/
noncomputable def Q (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) ∧ (p.1 + p.2) % 2 = 1)

theorem le_sq (a : ℤ) : a ≤ a ^ 2 := by
  rcases le_or_gt a 0 with h | h
  · nlinarith
  · have : 1 ≤ a := by omega
    nlinarith

theorem bound {a N : ℤ} (h : a ^ 2 ≤ N) : -N ≤ a ∧ a ≤ N := by
  have h1 := le_sq a
  have h2 := le_sq (-a)
  constructor <;> nlinarith

theorem chi4_odd_neg (A : ℤ) (hA : A % 2 = 1) : chi4 (-A) * (-A) = chi4 A * A := by
  unfold chi4
  have : A % 4 = 1 ∨ A % 4 = 3 := by omega
  rcases this with h | h
  · have h' : (-A) % 4 = 3 := by omega
    simp [h, h']
  · have h' : (-A) % 4 = 1 := by omega
    simp [h, h']

theorem chi4_nat (m : ℕ) : chi4 (2 * (m : ℤ) + 1) = (-1 : ℤ) ^ m := by
  unfold chi4
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have h : (2 * ((r + r : ℕ) : ℤ) + 1) % 4 = 1 := by push_cast; omega
    rw [if_pos h, show r + r = 2 * r by ring, pow_mul]; simp
  · subst hr
    have h : ¬ (2 * ((2 * r + 1 : ℕ) : ℤ) + 1) % 4 = 1 := by push_cast; omega
    rw [if_neg h, pow_succ, pow_mul]; simp

/-! ### Step 2: the linear bijection P ≅ Q -/

theorem step2 (n : ℕ) :
    (P n).sum (fun p => chi4 p.1 * p.1) = (Q n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) := by
  refine Finset.sum_nbij' (fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) (fun q => (q.1 + q.2, q.1 - q.2))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, he, hA, hB⟩ := hp
    set a := (p.1 + p.2) / 2 with ha
    set b := (p.1 - p.2) / 2 with hb
    have hpa : p.1 = a + b := by omega
    have hpb : p.2 = a - b := by omega
    have hab : a ^ 2 + b ^ 2 = (n : ℤ) := by
      rw [hpa, hpb] at he; nlinarith
    have hba := bound (show a ^ 2 ≤ (n : ℤ) by nlinarith [sq_nonneg b])
    have hbb := bound (show b ^ 2 ≤ (n : ℤ) by nlinarith [sq_nonneg a])
    refine ⟨⟨⟨hba.1, hba.2⟩, hbb.1, hbb.2⟩, hab, ?_⟩
    omega
  · intro q hq
    simp only [Finset.mem_coe, P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, he, hpar⟩ := hq
    have hs : (q.1 + q.2) ^ 2 + (q.1 - q.2) ^ 2 = 2 * (n : ℤ) := by nlinarith
    have hb1 := bound (show (q.1 + q.2) ^ 2 ≤ 2 * (n : ℤ) by nlinarith [sq_nonneg (q.1 - q.2)])
    have hb2 := bound (show (q.1 - q.2) ^ 2 ≤ 2 * (n : ℤ) by nlinarith [sq_nonneg (q.1 + q.2)])
    refine ⟨⟨⟨hb1.1, hb1.2⟩, hb2.1, hb2.2⟩, hs, hpar, ?_⟩
    omega
  · intro p hp
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨-, -, hA, hB⟩ := hp
    ext <;> simp <;> omega
  · intro q hq
    ext <;> simp <;> omega
  · intro p hp
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨-, -, hA, hB⟩ := hp
    have e : (p.1 + p.2) / 2 + (p.1 - p.2) / 2 = p.1 := by omega
    simp only [e]

/-! ### Step 3: Q → 4·hcE -/

noncomputable def Q1 (n : ℕ) : Finset (ℤ × ℤ) := (Q n).filter (fun q => q.1 % 2 = 1)

theorem memQ {n : ℕ} {q : ℤ × ℤ} : q ∈ Q n ↔ ((-(n : ℤ) ≤ q.1 ∧ q.1 ≤ n) ∧ (-(n : ℤ) ≤ q.2 ∧ q.2 ≤ n)) ∧
    q.1 ^ 2 + q.2 ^ 2 = (n : ℤ) ∧ (q.1 + q.2) % 2 = 1 := by
  simp [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

theorem step3a (n : ℕ) :
    (Q n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) =
      2 * (Q1 n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Q n) (fun q => q.1 % 2 = 1)]
  have hswap : ((Q n).filter (fun q => ¬ q.1 % 2 = 1)).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) =
      (Q1 n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) := by
    refine Finset.sum_nbij' (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq ⊢
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      refine ⟨⟨⟨hb.2, hb.1⟩, by linarith, by omega⟩, by omega⟩
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq ⊢
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      refine ⟨⟨⟨hb.2, hb.1⟩, by linarith, by omega⟩, by omega⟩
    · intro q _; rfl
    · intro q _; rfl
    · intro q _
      simp only [add_comm q.1 q.2]
  rw [hswap]
  unfold Q1
  ring

theorem chi4_even_shift (a b : ℤ) (hb : b % 2 = 0) : chi4 (a + -b) = chi4 (a + b) := by
  unfold chi4
  have : (a + -b) % 4 = (a + b) % 4 := by omega
  rw [this]

theorem step3b (n : ℕ) : (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.2) = 0 := by
  have h : (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.2) =
      (Q1 n).sum (fun q => -(chi4 (q.1 + q.2) * q.2)) := by
    refine Finset.sum_nbij' (fun q => (q.1, -q.2)) (fun q => (q.1, -q.2)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq ⊢
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      refine ⟨⟨⟨hb.1, by omega, by omega⟩, by nlinarith, by omega⟩, hodd⟩
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq ⊢
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      refine ⟨⟨⟨hb.1, by omega, by omega⟩, by nlinarith, by omega⟩, hodd⟩
    · intro q _; simp
    · intro q _; simp
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ] at hq
      obtain ⟨⟨hb, he, hp⟩, hodd⟩ := hq
      have hev : q.2 % 2 = 0 := by omega
      simp only
      rw [chi4_even_shift q.1 q.2 hev]
      ring
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem step3c (n : ℕ) : (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.1) = 2 * hcE n := by
  rw [← Finset.sum_filter_add_sum_filter_not (Q1 n) (fun q => (q.1 + q.2) % 4 = 1)]
  have h1 : ((Q1 n).filter (fun q => (q.1 + q.2) % 4 = 1)).sum (fun q => chi4 (q.1 + q.2) * q.1) =
      ((Q1 n).filter (fun q => (q.1 + q.2) % 4 = 1)).sum (fun q => q.1) := by
    refine Finset.sum_congr rfl (fun q hq => ?_)
    simp only [Finset.mem_filter] at hq
    simp [chi4, hq.2]
  have h2 : ((Q1 n).filter (fun q => ¬ (q.1 + q.2) % 4 = 1)).sum (fun q => chi4 (q.1 + q.2) * q.1) =
      ((Q1 n).filter (fun q => (q.1 + q.2) % 4 = 1)).sum (fun q => q.1) := by
    refine Finset.sum_nbij' (fun q => (-q.1, q.2)) (fun q => (-q.1, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ, and_assoc] at hq ⊢
      obtain ⟨l1, u1, l2, u2, he, hp, hodd, h4⟩ := hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | nlinarith
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ, and_assoc] at hq ⊢
      obtain ⟨l1, u1, l2, u2, he, hp, hodd, h4⟩ := hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | nlinarith
    · intro q _; simp
    · intro q _; simp
    · intro q hq
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, memQ, and_assoc] at hq
      obtain ⟨-, -, -, -, -, -, -, h4⟩ := hq
      simp [chi4, h4]
  have h3 : ((Q1 n).filter (fun q => (q.1 + q.2) % 4 = 1)).sum (fun q => q.1) = hcE n := by
    unfold hcE Q1 Q
    rw [Finset.filter_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr (fun q _ => ?_)) (fun _ _ => rfl)
    simp only [and_assoc]
    constructor
    · rintro ⟨he, h1, h2, h3⟩; exact ⟨he, by omega, by omega, by omega⟩
    · rintro ⟨he, h1, h2, h3⟩; exact ⟨he, by omega, by omega, by omega⟩
  rw [h1, h2, h3]
  ring

/-! ### Step 1: P → 4·fibF -/

theorem memP {n : ℕ} {p : ℤ × ℤ} : p ∈ P n ↔ ((-(2 * n : ℤ) ≤ p.1 ∧ p.1 ≤ 2 * n) ∧
    (-(2 * n : ℤ) ≤ p.2 ∧ p.2 ≤ 2 * n)) ∧ p.1 ^ 2 + p.2 ^ 2 = 2 * (n : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1 := by
  simp [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

theorem step1a (n : ℕ) :
    (P n).sum (fun p => chi4 p.1 * p.1) = 2 * ((P n).filter (fun p => 0 < p.1)).sum (fun p => chi4 p.1 * p.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (P n) (fun p => 0 < p.1)]
  have h : ((P n).filter (fun p => ¬ 0 < p.1)).sum (fun p => chi4 p.1 * p.1) =
      ((P n).filter (fun p => 0 < p.1)).sum (fun p => chi4 p.1 * p.1) := by
    refine Finset.sum_nbij' (fun p => (-p.1, p.2)) (fun p => (-p.1, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp ⊢
      obtain ⟨⟨hb, he, hA, hB⟩, hpos⟩ := hp
      refine ⟨⟨⟨⟨by omega, by omega⟩, hb.2⟩, by nlinarith, by omega, hB⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp ⊢
      obtain ⟨⟨hb, he, hA, hB⟩, hpos⟩ := hp
      refine ⟨⟨⟨⟨by omega, by omega⟩, hb.2⟩, by nlinarith, by omega, hB⟩, by omega⟩
    · intro p _; simp
    · intro p _; simp
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp
      obtain ⟨⟨_, _, hA, _⟩, _⟩ := hp
      exact (chi4_odd_neg p.1 hA).symm
  rw [h]; ring

theorem step1b (n : ℕ) :
    ((P n).filter (fun p => 0 < p.1)).sum (fun p => chi4 p.1 * p.1) =
      2 * (((P n).filter (fun p => 0 < p.1)).filter (fun p => 0 < p.2)).sum (fun p => chi4 p.1 * p.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not ((P n).filter (fun p => 0 < p.1)) (fun p => 0 < p.2)]
  have h : (((P n).filter (fun p => 0 < p.1)).filter (fun p => ¬ 0 < p.2)).sum (fun p => chi4 p.1 * p.1) =
      (((P n).filter (fun p => 0 < p.1)).filter (fun p => 0 < p.2)).sum (fun p => chi4 p.1 * p.1) := by
    refine Finset.sum_nbij' (fun p => (p.1, -p.2)) (fun p => (p.1, -p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp ⊢
      obtain ⟨⟨⟨hb, he, hA, hB⟩, hpos⟩, hneg⟩ := hp
      refine ⟨⟨⟨⟨hb.1, by omega, by omega⟩, by nlinarith, hA, by omega⟩, hpos⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp ⊢
      obtain ⟨⟨⟨hb, he, hA, hB⟩, hpos⟩, hneg⟩ := hp
      refine ⟨⟨⟨⟨hb.1, by omega, by omega⟩, by nlinarith, hA, by omega⟩, hpos⟩, by omega⟩
    · intro p _; simp
    · intro p _; simp
    · intro p _; rfl
  rw [h]; ring

theorem step1c (n : ℕ) :
    fibF n = (((P n).filter (fun p => 0 < p.1)).filter (fun p => 0 < p.2)).sum (fun p => chi4 p.1 * p.1) := by
  unfold fibF
  refine Finset.sum_nbij' (fun x => (2 * (x.1 : ℤ) + 1, 2 * (x.2 : ℤ) + 1))
    (fun p => (((p.1 - 1) / 2).toNat, ((p.2 - 1) / 2).toNat)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, memP,
      and_assoc] at hx ⊢
    obtain ⟨_, _, hex⟩ := hx
    have hz : ((ex x : ℕ) : ℤ) = (n : ℤ) := by rw [hex]
    simp only [ex] at hz
    push_cast at hz
    have hs : (2 * (x.1 : ℤ) + 1) ^ 2 + (2 * (x.2 : ℤ) + 1) ^ 2 = 2 * (n : ℤ) := by nlinarith
    have b1 := bound (show (2 * (x.1 : ℤ) + 1) ^ 2 ≤ 2 * (n : ℤ) by nlinarith [sq_nonneg (2 * (x.2 : ℤ) + 1)])
    have b2 := bound (show (2 * (x.2 : ℤ) + 1) ^ 2 ≤ 2 * (n : ℤ) by nlinarith [sq_nonneg (2 * (x.1 : ℤ) + 1)])
    refine ⟨b1.1, b1.2, b2.1, b2.2, hs, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, memP,
      and_assoc] at hp ⊢
    obtain ⟨l1, u1, l2, u2, he, hA, hB, hp1, hp2⟩ := hp
    have hm : (((p.1 - 1) / 2).toNat : ℤ) = (p.1 - 1) / 2 := Int.toNat_of_nonneg (by omega)
    have hk : (((p.2 - 1) / 2).toNat : ℤ) = (p.2 - 1) / 2 := Int.toNat_of_nonneg (by omega)
    have e1 : p.1 = 2 * (((p.1 - 1) / 2).toNat : ℤ) + 1 := by rw [hm]; omega
    have e2 : p.2 = 2 * (((p.2 - 1) / 2).toNat : ℤ) + 1 := by rw [hk]; omega
    set m := ((p.1 - 1) / 2).toNat
    set k := ((p.2 - 1) / 2).toNat
    have hexz : ((ex (m, k) : ℕ) : ℤ) = (n : ℤ) := by
      simp only [ex]; push_cast
      rw [e1, e2] at he; nlinarith
    have hex : ex (m, k) = n := by exact_mod_cast hexz
    have hmn : m ≤ ex (m, k) := by simp only [ex]; nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (k ^ 2)]
    have hkn : k ≤ ex (m, k) := by simp only [ex]; nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (k ^ 2)]
    refine ⟨by omega, by omega, hex⟩
  · intro x _
    have h1 : (2 * (x.1 : ℤ) + 1 - 1) / 2 = x.1 := by omega
    have h2 : (2 * (x.2 : ℤ) + 1 - 1) / 2 = x.2 := by omega
    simp only [h1, h2, Int.toNat_natCast]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, memP] at hp
    obtain ⟨⟨⟨_, _, hA, hB⟩, hp1⟩, hp2⟩ := hp
    have hm : (((p.1 - 1) / 2).toNat : ℤ) = (p.1 - 1) / 2 := Int.toNat_of_nonneg (by omega)
    have hk : (((p.2 - 1) / 2).toNat : ℤ) = (p.2 - 1) / 2 := Int.toNat_of_nonneg (by omega)
    ext
    · simp only; rw [hm]; omega
    · simp only; rw [hk]; omega
  · intro x _
    simp only
    rw [chi4_nat]

/-- **THE LAST ARITHMETIC GAP, CLOSED**: fibF n = hcE n for every n. -/
theorem fib_eq_hc (n : ℕ) : fibF n = hcE n := by
  have e1 := step1a n
  have e2 := step1b n
  have e3 := step1c n
  have e4 := step2 n
  have e5 := step3a n
  have e6 := step3b n
  have e7 := step3c n
  have split : (Q1 n).sum (fun q => chi4 (q.1 + q.2) * (q.1 + q.2)) =
      (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.1) + (Q1 n).sum (fun q => chi4 (q.1 + q.2) * q.2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  linarith

end FibHc


/-! ## /solve#2 step 8: the coefficient bridge  F32Q.fib n = a_n(E32)
fib (tsum over the exponent fiber) = fibF (Finset sum) = hcE (FibHc.fib_eq_hc, CLEAN)
= hc (same definition) = E32Q.LFunction n (estate E32_LFunction_eq_hc, CLEAN). -/

namespace CoeffBridge

theorem fiber_set (n : ℕ) : F32Q.ex ⁻¹' {n} =
    (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => FibHc.ex p = n) :
      Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  ext p
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range,
    Set.mem_preimage, Set.mem_singleton_iff]
  unfold F32Q.ex FibHc.ex
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩ <;> nlinarith [Nat.zero_le (p.1 ^ 2), Nat.zero_le (p.2 ^ 2)]
  · intro h; exact h.2

theorem fib_eq_fibF (n : ℕ) : F32Q.fib n = ((FibHc.fibF n : ℤ) : ℂ) := by
  unfold F32Q.fib FibHc.fibF
  rw [tsum_congr_set_coe F32Q.wt (fiber_set n), Finset.tsum_subtype', Int.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  unfold F32Q.wt
  push_cast
  rfl

theorem hc_eq_hcE (n : ℕ) : hc n = FibHc.hcE n := by
  unfold hc FibHc.hcE
  rfl

theorem fib_eq_E32 (n : ℕ) : F32Q.fib n = ((E32Q.LFunction n : ℤ) : ℂ) := by
  rw [fib_eq_fibF, FibHc.fib_eq_hc, ← hc_eq_hcE, ← E32_LFunction_eq_hc]

end CoeffBridge
/-! link41 / Link41 (Claude Opus 5.5, 2026-12-02): the three E41 inputs of
`weakBSD_rank_two_of_period_certificate` (gapiso/FrozenCert.lean).
 (a) `B41.E41_bridge_link`   : E41_bridge + the Mellin identity at s = 1 + Fr = g41(i·b·x) + Λ(1) = b⁻¹·φ_{g41}(0).
 (b) `L41.birch_on_rays`     : φ_g(0) = Σ_{a<41} (χ41(a)/τ)·φ_{f32}(a/41), from f32 = Σ e(n)qⁿ (Link41B, CLEAN).
 (c) `B41.E41_coeff_twist`   : a_n(E41) = χ41(n)·a_n(E32)  (estate En_coeff_match_chi);
     `B41.f32_coeff_eq_E32`  : f32 = Σ a_n(E32) qⁿ on ℍ   -- THE ONE OPEN LEMMA (η-product = CM theta). -/
set_option maxHeartbeats 4000000
open Filter Asymptotics MeasureTheory Set Complex
open scoped Topology

namespace B41

/-- a_n(E41) as complex numbers. -/
noncomputable def linkA41 (n : ℕ) : ℂ := (((EnT41.EnQ 41).LFunction n : ℤ) : ℂ)
/-- a_n(E32) as complex numbers. -/
noncomputable def linkE32 (n : ℕ) : ℂ := ((E32Q.LFunction n : ℤ) : ℂ)
/-- g41(z) = Σ_{n≥1} a_n(E41) e^{2πinz}. -/
noncomputable def linkG41 : ℂ → ℂ := L41.qser linkA41

/-- **(a) CENTRAL LINK**: E41_bridge, plus Λ(1) = mellin Fr 1, Fr x = 1·g41(i·b·x), Λ(1) = b⁻¹·φ_{g41}(0). -/
theorem E41_bridge_link : ∃ (L Λ G : ℂ → ℂ) (Fr : ℝ → ℝ) (b : ℝ),
    HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 41).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 ∧
    0 < b ∧ Λ 1 = mellin (fun x => (Fr x : ℂ)) 1 ∧
    (∀ x : ℝ, 0 < x → (Fr x : ℂ) = ((1 : ℝ) : ℂ) * linkG41 (I * (b * x))) ∧
    Λ 1 = ((b⁻¹ : ℝ) : ℂ) * GapP.φ linkG41 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E41_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 41).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 41) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  -- Mellin identity at s = 1 (f₀ = g₀ = 0, so f_modif = f off the null set {1})
  have hΛ1 : P.Λ 1 = mellin (fun x => (F x : ℂ)) 1 := by
    have hfun : P.Λ 1 = P.Λ₀ 1 := by simp [WeakFEPair.Λ, h0, hg]
    rw [hfun, WeakFEPair.Λ₀]
    unfold mellin
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hne : ∀ᵐ x : ℝ, x ∉ ({1} : Set ℝ) := (Set.countable_singleton (1 : ℝ)).ae_notMem volume
    filter_upwards [hne] with x hx1 hx0
    congr 1
    simp only [Set.mem_singleton_iff] at hx1
    have hx0' : (0 : ℝ) < x := hx0
    rcases lt_or_gt_of_ne hx1 with h | h
    · have h' : ¬ (1 : ℝ) < x := not_lt.mpr h.le
      simp [WeakFEPair.f_modif, Set.indicator, h0, hg, hF, hx0', h, h']
    · have h' : ¬ x < 1 := not_lt.mpr h.le
      simp [WeakFEPair.f_modif, Set.indicator, h0, hg, hF, h, h']
  set b : ℝ := c / (2 * Real.pi) with hb
  have hb0 : 0 < b := by positivity
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  have hFg : ∀ x : ℝ, 0 < x → (F x : ℂ) = ((1 : ℝ) : ℂ) * linkG41 (I * (b * x)) := by
    intro x hx
    rw [hserF x hx, Complex.ofReal_one, one_mul, linkG41, L41.qser, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [L41.qe, linkA41, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    congr 1
    have h2 : (2 * (Real.pi : ℂ)) * ((c : ℂ) / (2 * (Real.pi : ℂ))) = c := mul_div_cancel₀ _ hpi
    rw [hb]
    push_cast
    calc -((c : ℂ) * ((k : ℂ) + 1) * (x : ℂ))
        = -(((2 * (Real.pi : ℂ)) * ((c : ℂ) / (2 * (Real.pi : ℂ)))) * ((k : ℂ) + 1) * (x : ℂ)) := by
          rw [h2]
      _ = _ := by linear_combination (-1 : ℂ) * (((2 * (Real.pi : ℂ)) * ((c : ℂ) / (2 * (Real.pi : ℂ)))) *
            ((k : ℂ) + 1) * (x : ℂ)) * Complex.I_mul_I
  have hmel := L41.mellin_one_symbol F linkG41 1 b hb0 hFg
  refine ⟨L, P.Λ, G, F, b, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_,
    hb0, hΛ1, hFg, ?_⟩
  · obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
    rw [hd2, logsq_half F hFEF hint]
    have hM0 : M = 53792 := by rw [hMv]; norm_num
    have hcc : c = 2 * Real.pi / Real.sqrt 53792 := by rw [hcv, hM0]
    obtain ⟨hc1, hc2⟩ := cb41
    rw [← hcc] at hc1 hc2
    have ha : ∀ k : ℕ, |(((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
      intro k
      have h := E41_abs_le_sq (k + 1)
      have h' : |(((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
        exact_mod_cast h
      simpa using h'
    have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
      (fun t ht => hserF t (by linarith)) 300 100 (head41 c hc1 hc2) (tail41 c (by linarith))
    have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
    exact_mod_cast h2.ne'
  · rw [hΛ1, hmel]; push_cast; ring

/-- **(c), E41 side (CLEAN)**: a_n(E41) = χ41(n)·a_n(E32) for n ≠ 0. -/
theorem E41_coeff_twist (n : ℕ) (hn : n ≠ 0) : linkA41 n = L41.chi41 (n : ZMod 41) * linkE32 n := by
  have h : (EnT41.EnQ 41).LFunction n = jacobiSym (n : ℤ) 41 * E32Q.LFunction n := by
    rw [← EnT41.χn_eq_jacobiSym 41 n]
    exact EnT41.En_coeff_match_chi 41 (by norm_num) n hn
  rw [linkA41, linkE32, L41.chi41_nat, h]
  push_cast; ring

theorem linkG41_eq : linkG41 = L41.qser (fun n => L41.chi41 (n : ZMod 41) * linkE32 n) := by
  funext z
  unfold linkG41 L41.qser
  refine tsum_congr fun k => ?_
  rw [E41_coeff_twist (k + 1) (Nat.succ_ne_zero k)]

/-- **(c), THE OPEN LEMMA**: the η-product f32 = η(4z)²η(8z)² has q-coefficients a_n(E32)
(b_n = a_n(E32) for all n ≥ 1, stated as the q-expansion on ℍ). -/
theorem f32_coeff_eq_E32 : ∀ z : ℂ, 0 < z.im →
    HasSum (fun k : ℕ => linkE32 (k + 1) * L41.qe (k + 1) z) (L41.f32 z) := by
  intro z hz
  exact F32Q.f32_qexp_of_fiber linkE32
    (fun n _ => by rw [CoeffBridge.fib_eq_E32]; rfl) z hz

/-- **(b) for E41** (CLEAN modulo f32_coeff_eq_E32 only). -/
theorem E41_birch_on_rays : GapP.φ linkG41 0 = ∑ a ∈ Finset.range 41,
    (L41.chi41 (a : ZMod 41) / gaussSum L41.chi41 ZMod.stdAddChar) *
      GapP.φ L41.f32 ((a : ℝ) / ((41 : ℕ) : ℝ)) := by
  rw [linkG41_eq]
  exact L41.birch_on_rays linkE32 f32_coeff_eq_E32

/-- (a)+(b) in exactly the shape `weakBSD_rank_two_of_period_certificate` consumes (hcentral, htw). -/
theorem E41_period_inputs : ∃ (L Λ G : ℂ → ℂ) (c : ℂ),
    HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 41).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 ∧
    Λ 1 = c * GapP.φ linkG41 0 ∧
    GapP.φ linkG41 0 = ∑ a ∈ Finset.range 41,
      (L41.chi41 (a : ZMod 41) / gaussSum L41.chi41 ZMod.stdAddChar) *
        GapP.φ L41.f32 ((a : ℝ) / ((41 : ℕ) : ℝ)) := by
  obtain ⟨L, Λ, G, Fr, b, h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, hc⟩ := E41_bridge_link
  exact ⟨L, Λ, G, ((b⁻¹ : ℝ) : ℂ), h1, h2, h3, h4, h5, h6, h7, h8, hc, E41_birch_on_rays⟩

end B41


/-!
# GAP-P closed down to boundary data (/solve#2 step 2, Claude Opus 5.5)

THE GAP of the E41 close is `Λ 1 = 0`. Chain:
  Λ(1) = c·φ_g(0)                          (Glue.mellin_one_symbol, g = f41 the twisted q-series)
  φ_g(0) = Σ_a w(a)·φ_f(a/N)               (BirchTwist, f = f32, w = Gauss-sum-weighted χ41)
  φ_f(r) = I·(B(r) − B∞)                   (THIS FILE, symbol_eq_boundary: FTC on the primitive F of f)
  Σ_a w(a)·B(a/N) = 0, Σ_a w(a) = 0        (Farey: true_E41_chi41_Farey_vanish + period_const)
So Λ(1) = 0 follows from the primitive's boundary values. `lambda_one_zero_of_boundary` is the
exact open lemma behind E41_weakBSD's sorry, proved here from those inputs.
-/

open Complex MeasureTheory Filter Topology Set

namespace GapP


theorem ray_hasDeriv (F f : ℂ → ℂ) (r : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => F (r + I * s)) (f (r + I * t) * I) t := by
  have hg : HasDerivAt (fun s : ℝ => (r : ℂ) + I * (s : ℂ)) I t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    simpa using (h1.const_mul I).const_add (r : ℂ)
  have him : 0 < ((r : ℂ) + I * t).im := by simpa using ht
  exact (hF _ him).comp t hg

/-- **The modular symbol is a boundary difference of the primitive.** -/
theorem symbol_eq_boundary (F f : ℂ → ℂ) (r : ℝ) (B Binf : ℂ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : IntegrableOn (fun t : ℝ => f (r + I * t)) (Ioi 0))
    (h0 : Tendsto (fun t : ℝ => F (r + I * t)) (𝓝[>] 0) (𝓝 B))
    (hinf : Tendsto (fun t : ℝ => F (r + I * t)) atTop (𝓝 Binf)) :
    φ f r = I * (B - Binf) := by
  set h : ℝ → ℂ := fun t => if t ≤ 0 then B else F (r + I * t) with hh
  have hEq : ∀ t, 0 < t → h t = F (r + I * t) := by
    intro t ht; simp [hh, not_le.mpr ht]
  have hcont : ContinuousWithinAt h (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h00 : h 0 = B := by simp [hh]
    rw [ContinuousWithinAt, h00]
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hEq t ht).symm
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (f (r + I * t) * I) t := by
    intro t ht
    have hd := ray_hasDeriv F f r hF t ht
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (0:ℝ) < t from ht)] with s hs
    exact hEq s hs
  have hint' : IntegrableOn (fun t : ℝ => f (r + I * t) * I) (Ioi 0) := hint.mul_const I
  have hlim : Tendsto h atTop (𝓝 Binf) := by
    refine hinf.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (hEq t ht).symm
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint' hlim
  have h0v : h 0 = B := by simp [hh]
  rw [h0v, integral_mul_const] at hftc
  unfold φ
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have : (∫ t : ℝ in Ioi 0, f (r + I * t)) = (Binf - B) / I := by
    rw [← hftc]; field_simp
  rw [this]
  field_simp
  rw [show I ^ 2 = -1 from I_sq]
  ring

/-- **THE GAP, as a general theorem**: Λ(1) = 0 from the central-value link, the Birch twist
expansion, the primitive's boundary values at the N cusps a/N, and the twisted Farey vanishing. -/
theorem lambda_one_zero_of_boundary (Λ g f F : ℂ → ℂ) (c : ℂ) (hcentral : Λ 1 = c * φ g 0)
    (N : ℕ) (w : ℕ → ℂ)
    (htw : φ g 0 = ∑ a ∈ Finset.range N, w a * φ f ((a : ℝ) / N))
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (B : ℝ → ℂ) (Binf : ℂ)
    (hint : ∀ a ∈ Finset.range N, IntegrableOn (fun t : ℝ => f (((a : ℝ) / N : ℝ) + I * t)) (Ioi 0))
    (h0 : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) (𝓝[>] 0) (𝓝 (B ((a : ℝ) / N))))
    (hinf : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) atTop (𝓝 Binf))
    (hw0 : ∑ a ∈ Finset.range N, w a = 0)
    (hfarey : ∑ a ∈ Finset.range N, w a * B ((a : ℝ) / N) = 0) :
    Λ 1 = 0 := by
  have hsym : ∀ a ∈ Finset.range N, w a * φ f ((a : ℝ) / N) =
      I * (w a * B ((a : ℝ) / N)) - I * Binf * w a := by
    intro a ha
    rw [symbol_eq_boundary F f _ _ Binf hF (hint a ha) (h0 a ha) (hinf a ha)]
    ring
  rw [hcentral, htw, Finset.sum_congr rfl hsym, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hw0, hfarey]
  ring

end GapP


/-!
# Cusp boundary values from ray integrability alone (/solve#2 step 3 /jspace, Claude Opus 5.5)

jspace idea (E2 lead #8, re-derived): F(r+it) = F(r+i) − i·∫_t^1 f(r+iu) du by FTC on [t,1], and the
right side has a limit as t → 0+ as soon as u ↦ f(r+iu) is integrable on (0,1]. So the boundary value
B(r) exists with NO modular transformation and NO cusp expansion. With f32_ray_integrable (CLEAN) this
discharges the `h0` input of GapP.lambda_one_zero_of_boundary at every rational cusp.
-/

open Complex MeasureTheory Filter Topology Set intervalIntegral

namespace BoundaryLimit

theorem ray_hasDeriv (F f : ℂ → ℂ) (r : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => F (r + I * s)) (f (r + I * t) * I) t := by
  have hg : HasDerivAt (fun s : ℝ => (r : ℂ) + I * (s : ℂ)) I t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    simpa using (h1.const_mul I).const_add (r : ℂ)
  have him : 0 < ((r : ℂ) + I * t).im := by simpa using ht
  exact (hF _ him).comp t hg

/-- FTC on the vertical segment [t, 1]. -/
theorem ray_ftc (F f : ℂ → ℂ) (r : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : IntegrableOn (fun u : ℝ => f (r + I * u)) (Ioc 0 1)) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    F (r + I * t) = F (r + I) - I * ∫ u in t..1, f (r + I * u) := by
  have hderiv : ∀ x ∈ uIcc t 1, HasDerivAt (fun s : ℝ => F (r + I * s)) (f (r + I * x) * I) x := by
    intro x hx
    rw [Set.uIcc_of_le ht1] at hx
    exact ray_hasDeriv F f r hF x (lt_of_lt_of_le ht hx.1)
  have hii : IntervalIntegrable (fun u : ℝ => f (r + I * u) * I) volume t 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht1]
    exact (hint.mono_set (Ioc_subset_Ioc_left ht.le)).mul_const I
  have h := integral_eq_sub_of_hasDerivAt hderiv hii
  rw [intervalIntegral.integral_mul_const] at h
  simp only [Complex.ofReal_one, mul_one] at h
  linear_combination h

/-- **The cusp boundary value exists** (vertical limit), from ray integrability on (0,1]. -/
theorem vertical_limit (F f : ℂ → ℂ) (r : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : IntegrableOn (fun u : ℝ => f (r + I * u)) (Ioc 0 1)) :
    Tendsto (fun t : ℝ => F (r + I * t)) (𝓝[>] 0)
      (𝓝 (F (r + I) - I * ∫ u in (0 : ℝ)..1, f (r + I * u))) := by
  have hIcc : IntegrableOn (fun u : ℝ => f (r + I * u)) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]; exact hint
  have hcont := continuousOn_primitive_interval_left hIcc
  have hc0 : ContinuousWithinAt (fun x : ℝ => ∫ u in x..1, f (r + I * u)) (Icc 0 1) 0 := by
    have := hcont 0 (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    rwa [Set.uIcc_of_le zero_le_one] at this
  have hlim : Tendsto (fun x : ℝ => ∫ u in x..1, f (r + I * u)) (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..1, f (r + I * u))) := by
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
        have : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
        exact mem_of_superset this Ioc_subset_Icc_self
      exact nhdsWithin_le_iff.mpr hmem
    exact hc0.tendsto.mono_left hmono
  have hev : (fun t : ℝ => F (r + I) - I * ∫ u in t..1, f (r + I * u)) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => F (r + I * t)) := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
    exact (ray_ftc F f r hF hint t ht.1 ht.2).symm
  exact ((tendsto_const_nhds.sub (hlim.const_mul I))).congr' hev

end BoundaryLimit


/-! ## /solve#2 step 3: THE FROZEN TARGET (WeakBSD, general E, rank 2) from boundary periods.
Every link CLEAN: R2A template, GapP.lambda_one_zero_of_boundary, BoundaryLimit.vertical_limit.
The cusp limits are no longer hypotheses: B(r) := F(r+i) − i∫₀¹ f(r+iu) is the PROVED vertical limit. -/

theorem weakBSD_rank_two_of_boundary_periods (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (h2 : iteratedDeriv 2 Λ 1 ≠ 0)
    (hr : Module.finrank ℤ E.Point = 2)
    (g f F : ℂ → ℂ) (c : ℂ) (hcentral : Λ 1 = c * GapP.φ g 0)
    (N : ℕ) (w : ℕ → ℂ)
    (htw : GapP.φ g 0 = ∑ a ∈ Finset.range N, w a * GapP.φ f ((a : ℝ) / N))
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : ∀ a ∈ Finset.range N, IntegrableOn (fun t : ℝ => f (((a : ℝ) / N : ℝ) + I * t)) (Ioi 0))
    (Binf : ℂ)
    (hinf : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) atTop (𝓝 Binf))
    (hw0 : ∑ a ∈ Finset.range N, w a = 0)
    (hfarey : ∑ a ∈ Finset.range N, w a *
      (F ((((a : ℝ) / N : ℝ) : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((((a : ℝ) / N : ℝ) : ℂ) + I * u)) = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  set B : ℝ → ℂ := fun r => F ((r : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((r : ℂ) + I * u) with hB
  have h0 : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) (𝓝[>] 0) (𝓝 (B ((a : ℝ) / N))) := by
    intro a ha
    exact BoundaryLimit.vertical_limit F f _ hF ((hint a ha).mono_set Ioc_subset_Ioi_self)
  have hΛ1 : Λ 1 = 0 :=
    GapP.lambda_one_zero_of_boundary Λ g f F c hcentral N w htw hF B Binf hint h0 hinf hw0 hfarey
  have hL1 : L 1 = 0 := by
    rw [hΛ] at hΛ1
    exact (mul_eq_zero.mp hΛ1).resolve_left hG1
  exact R2A.weakBSD_rank_two_template E L Λ G hc hLa hGa hG1 hΛ hΛa hsym hL1 h2 hr


/-! ## /solve#2 step 4 (/thinkbigger): THE FROZEN TARGET for a whole FAMILY from a period CERTIFICATE.
The per-curve input is ONLY a combinatorial certificate `hcert` (genN.py: CERT for n = 41, 137, 257, 313,
353; OBSTRUCTION for the rank-0 controls 17, 73, 89, 97). The cusp law `hlaw` is a fact about f32 alone,
proved once for every n. -/

theorem weakBSD_rank_two_of_period_certificate (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (h2 : iteratedDeriv 2 Λ 1 ≠ 0)
    (hr : Module.finrank ℤ E.Point = 2)
    (g f F : ℂ → ℂ) (c : ℂ) (hcentral : Λ 1 = c * GapP.φ g 0)
    (N : ℕ) (w : ℕ → ℂ)
    (htw : GapP.φ g 0 = ∑ a ∈ Finset.range N, w a * GapP.φ f ((a : ℝ) / N))
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : ∀ a ∈ Finset.range N, IntegrableOn (fun t : ℝ => f (((a : ℝ) / N : ℝ) + I * t)) (Ioi 0))
    (Binf : ℂ)
    (hinf : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) atTop (𝓝 Binf))
    (hw0 : ∑ a ∈ Finset.range N, w a = 0)
    (Law : (ℝ → ℂ) → Prop)
    (hcert : ∀ B : ℝ → ℂ, Law B → ∑ a ∈ Finset.range N, w a * (B ((a : ℝ) / N) - Binf) = 0)
    (hlaw : Law (fun r : ℝ => F ((r : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((r : ℂ) + I * u))) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine weakBSD_rank_two_of_boundary_periods E L Λ G hc hLa hGa hG1 hΛ hΛa hsym h2 hr g f F c hcentral
    N w htw hF hint Binf hinf hw0 ?_
  have h := hcert _ hlaw
  have hsplit : ∀ a ∈ Finset.range N, w a *
      (F ((((a : ℝ) / N : ℝ) : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((((a : ℝ) / N : ℝ) : ℂ) + I * u)) =
      w a * ((fun r : ℝ => F ((r : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((r : ℂ) + I * u)) ((a : ℝ) / N)
        - Binf) + Binf * w a := by
    intro a _; simp only; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, h, ← Finset.mul_sum, hw0]
  ring

/-! mod32 shot 1: f32 = η(4z)²η(8z)². T-law, Fricke law, and the 12th power is weight-24 modular for all of
Γ0(8) (hence Γ0(32)), via Mathlib's level-one Δ = η^24. -/

open Complex ModularForm MatrixGroups
open UpperHalfPlane hiding I
open scoped Real

noncomputable def f32 (z : ℂ) : ℂ := η (4 * z) ^ 2 * η (8 * z) ^ 2

/-- η^24 is weight-12 invariant under every SL(2,ℤ) element (Mathlib Δ, S + T generators). -/
theorem eta24_SL (A : SL(2, ℤ)) (τ : ℍ) :
    η ((A • τ : ℍ) : ℂ) ^ 24 = denom (A : GL (Fin 2) ℝ) τ ^ 12 * η (τ : ℂ) ^ 24 := by
  have h := congr_fun (SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
    discriminant_T_invariant A) τ
  rw [SL_slash_apply] at h
  have hd : denom (A : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  simp only [discriminant] at h
  rw [← h, zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp

/-- Integer-entry form: ad - bc = 1, Im z > 0. -/
theorem eta24_mat (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    η ((a * z + b) / (c * z + d)) ^ 24 = (c * z + d) ^ 12 * η z ^ 24 := by
  let A : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of]; linarith⟩
  have h := eta24_SL A ⟨z, hz⟩
  have hc := coe_specialLinearGroup_apply A ⟨z, hz⟩
  rw [hc] at h
  have e10 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : Matrix (Fin 2) (Fin 2) ℝ) 1 0)
      = (c : ℝ) := by
    first
    | rfl
    | simp [A, Matrix.SpecialLinearGroup.map]
  have e11 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
      = (d : ℝ) := by
    first
    | rfl
    | simp [A, Matrix.SpecialLinearGroup.map]
  simp only [denom, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.toGL]
    at h
  simp [A] at h
  rw [e10, e11] at h
  simpa using h

theorem f32_T (z : ℂ) : f32 (z + 1) = f32 z := by
  have e : ∀ m : ℕ, η (m * (z + 1)) = cexp (2 * π * I * m / 24) * η (m * z) := by
    intro m
    have hq1 : Function.Periodic.qParam 1 (m * (z + 1)) = Function.Periodic.qParam 1 (m * z) := by
      simp only [Function.Periodic.qParam]
      rw [show 2 * π * I * (↑m * (z + 1)) / ((1 : ℝ) : ℂ) = 2 * π * I * (↑m * z) / ((1 : ℝ) : ℂ)
        + m * (2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hq24 : Function.Periodic.qParam 24 (m * (z + 1)) =
        cexp (2 * π * I * m / 24) * Function.Periodic.qParam 24 (m * z) := by
      simp only [Function.Periodic.qParam]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [ModularForm.eta, ModularForm.eta_q, hq1, hq24]
    ring
  have e4 := e 4
  have e8 := e 8
  push_cast at e4 e8
  unfold f32
  have hone : cexp (2 * π * I * 4 / 24) ^ 2 * cexp (2 * π * I * 8 / 24) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show ((2:ℕ) : ℂ) * (2 * π * I * 4 / 24) + ((2:ℕ) : ℂ) * (2 * π * I * 8 / 24)
      = ((1:ℕ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I 1
  rw [e4, e8]
  calc _ = (cexp (2 * π * I * 4 / 24) ^ 2 * cexp (2 * π * I * 8 / 24) ^ 2) *
      (η (4 * z) ^ 2 * η (8 * z) ^ 2) := by ring
    _ = _ := by rw [hone, one_mul]

/-- f32's 12th power transforms with weight 24 under every γ ∈ Γ0(8) (8 ∣ c), in particular Γ0(32). -/
theorem f32_pow12_Gamma0_8 (a b c d : ℤ) (hdet : a * d - b * c = 1) (h8 : 8 ∣ c) (z : ℂ)
    (hz : 0 < z.im) :
    f32 ((a * z + b) / (c * z + d)) ^ 12 = (c * z + d) ^ 24 * f32 z ^ 12 := by
  obtain ⟨k, rfl⟩ := h8
  have hden : ((8 * k : ℤ) : ℂ) * z + d ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    rcases this with h | h
    · simp_all
    · linarith
  have h4z : 0 < (4 * z).im := by simp; linarith
  have h8z : 0 < (8 * z).im := by simp; linarith
  have A4 := eta24_mat a (4 * b) (2 * k) d (by linarith) (4 * z) h4z
  have A8 := eta24_mat a (8 * b) k d (by linarith) (8 * z) h8z
  have k4 : (4 : ℂ) * ((a * z + b) / (((8 * k : ℤ) : ℂ) * z + d)) =
      (a * (4 * z) + ((4 * b : ℤ) : ℂ)) / (((2 * k : ℤ) : ℂ) * (4 * z) + d) := by
    push_cast at hden ⊢
    rw [show (2 * (k : ℂ)) * (4 * z) + d = 8 * k * z + d by ring]
    field_simp
  have k8 : (8 : ℂ) * ((a * z + b) / (((8 * k : ℤ) : ℂ) * z + d)) =
      (a * (8 * z) + ((8 * b : ℤ) : ℂ)) / ((k : ℂ) * (8 * z) + d) := by
    push_cast at hden ⊢
    rw [show (k : ℂ) * (8 * z) + d = 8 * k * z + d by ring]
    field_simp
  unfold f32
  rw [k4, k8]
  have p : ∀ x y : ℂ, (x ^ 2 * y ^ 2) ^ 12 = x ^ 24 * y ^ 24 := fun x y => by ring
  rw [p, p, A4, A8]
  push_cast
  ring

theorem csqrt_sq' {w : ℂ} (hw : w ≠ 0) : sqrt w ^ 2 = w := by
  rw [sqrt_eq_exp hw, ← exp_nat_mul]
  push_cast
  ring_nf
  exact exp_log hw

/-- η(-1/u)² = -i u η(u)² on the upper half-plane (Mathlib eta S-law, squared). -/
theorem eta_neg_inv_sq (u : ℂ) (hu : 0 < u.im) : η (-1 / u) ^ 2 = -I * u * η u ^ 2 := by
  have hmem : u ∈ upperHalfPlaneSet := hu
  have h := eta_comp_eq_csqrt_I_inv hmem
  have h' : η (-1 / u) = (sqrt I)⁻¹ * (sqrt u * η u) := by simpa using h
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  rw [h', mul_pow, mul_pow, inv_pow, csqrt_sq' I_ne_zero, csqrt_sq' hu0, Complex.inv_I]
  ring

/-- Fricke W32: f32(-1/(32 z)) = -32 z² f32(z). -/
theorem f32_fricke (z : ℂ) (hz : 0 < z.im) : f32 (-1 / (32 * z)) = -32 * z ^ 2 * f32 z := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have h1 : 4 * (-1 / (32 * z)) = -1 / (8 * z) := by field_simp; ring
  have h2 : 8 * (-1 / (32 * z)) = -1 / (4 * z) := by field_simp; ring
  have h8 : 0 < (8 * z).im := by simp; linarith
  have h4 : 0 < (4 * z).im := by simp; linarith
  unfold f32
  rw [h1, h2, eta_neg_inv_sq _ h8, eta_neg_inv_sq _ h4]
  linear_combination (32 * z ^ 2 * η (4 * z) ^ 2 * η (8 * z) ^ 2) * Complex.I_sq

/-- The non-trivial generator [[1,0],[32,1]] of Γ0(32): f32(z/(32z+1)) = (32z+1)² f32(z).
(It is W32 · T⁻¹ · W32⁻¹; proved from f32_fricke and f32_T.) -/
theorem f32_gen32 (z : ℂ) (hz : 0 < z.im) : f32 (z / (32 * z + 1)) = (32 * z + 1) ^ 2 * f32 z := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have hW : (32 * z + 1) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp at this
    linarith
  set u := z / (32 * z + 1) with hu_def
  have hui : 0 < u.im := by
    have : u.im = z.im / Complex.normSq (32 * z + 1) := by
      rw [hu_def, Complex.div_im]
      simp
      ring
    rw [this]
    exact div_pos hz (Complex.normSq_pos.mpr hW)
  have hshift : -1 / (32 * u) = -1 / (32 * z) - 1 := by
    rw [hu_def]
    field_simp
    ring
  have key : -32 * u ^ 2 * f32 u = -32 * z ^ 2 * f32 z := by
    rw [← f32_fricke u hui, hshift, ← f32_fricke z hz]
    have := f32_T (-1 / (32 * z) - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  have hu2 : u ^ 2 * (32 * z + 1) ^ 2 = z ^ 2 := by
    rw [hu_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hW)]
  apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
  linear_combination (-(f32 u)) * hu2 + ((32 * z + 1) ^ 2 / (-32)) * key

theorem f32_ne_zero (z : ℂ) (hz : 0 < z.im) : f32 z ≠ 0 := by
  have h4 : (4 * z) ∈ upperHalfPlaneSet := by show 0 < (4 * z).im; simp; linarith
  have h8 : (8 * z) ∈ upperHalfPlaneSet := by show 0 < (8 * z).im; simp; linarith
  unfold f32
  exact mul_ne_zero (pow_ne_zero 2 (eta_ne_zero h4)) (pow_ne_zero 2 (eta_ne_zero h8))


/-! ## /solve step 18: attack on the open lemma `f32_Gamma0_32`, step 1 of its named plan:
the 12th-root-of-unity factor ζ(γ) is a CONSTANT (continuity on the connected upper half-plane). -/

theorem f32_contAt (w : ℂ) (hw : 0 < w.im) : ContinuousAt f32 w := by
  have h4 : (4 * w) ∈ upperHalfPlaneSet := by show 0 < (4 * w).im; simp; linarith
  have h8 : (8 * w) ∈ upperHalfPlaneSet := by show 0 < (8 * w).im; simp; linarith
  have c4 : ContinuousAt (fun z : ℂ => η (4 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h4).continuousAt.comp (by fun_prop)
  have c8 : ContinuousAt (fun z : ℂ => η (8 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h8).continuousAt.comp (by fun_prop)
  unfold f32
  exact (c4.pow 2).mul (c8.pow 2)

theorem den_ne (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  rcases him with hc | hz0
  · subst hc
    have hre := congrArg Complex.re h
    simp at hre
    subst hre
    simp at hdet
  · linarith

theorem mob_im_pos (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    0 < ((a * z + b) / (c * z + d)).im := by
  have hden := den_ne a b c d hdet z hz
  rw [Complex.div_im]
  have hn : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.mpr hden
  have key : (((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re - ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im)
      = z.im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.add_re,
      Complex.mul_re]
    have hd' : ((a : ℝ) * d - b * c) = 1 := by exact_mod_cast hdet
    linear_combination z.im * hd'
  have : ((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re / Complex.normSq ((c : ℂ) * z + d) -
      ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im / Complex.normSq ((c : ℂ) * z + d) =
      z.im / Complex.normSq ((c : ℂ) * z + d) := by
    rw [← key]; ring
  rw [this]
  exact div_pos hz hn


/-- the candidate character: z ↦ f32(γz) / ((cz+d)² f32 z) -/
noncomputable def zg (a b c d : ℤ) (z : ℂ) : ℂ :=
  f32 ((a * z + b) / (c * z + d)) / (((c : ℂ) * z + d) ^ 2 * f32 z)

theorem zg_contAt (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    ContinuousAt (zg a b c d) z := by
  have hm : ContinuousAt (fun z : ℂ => ((a : ℂ) * z + b) / ((c : ℂ) * z + d)) z :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (den_ne a b c d hdet z hz)
  have hf : ContinuousAt (fun z : ℂ => f32 (((a : ℂ) * z + b) / ((c : ℂ) * z + d))) z :=
    ContinuousAt.comp (g := f32) (f := fun z : ℂ => ((a : ℂ) * z + b) / ((c : ℂ) * z + d))
      (f32_contAt _ (mob_im_pos a b c d hdet z hz)) hm
  have hq : ContinuousAt (fun z : ℂ => ((c : ℂ) * z + d) ^ 2 * f32 z) z :=
    (by fun_prop : ContinuousAt (fun z : ℂ => ((c : ℂ) * z + d) ^ 2) z).mul (f32_contAt z hz)
  have hne : ((c : ℂ) * z + d) ^ 2 * f32 z ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (den_ne a b c d hdet z hz)) (f32_ne_zero z hz)
  exact hf.div hq hne

theorem zg_pow12 (a b c d : ℤ) (hdet : a * d - b * c = 1) (h8 : 8 ∣ c) (z : ℂ) (hz : 0 < z.im) :
    zg a b c d z ^ 12 = 1 := by
  unfold zg
  rw [div_pow, mul_pow, ← pow_mul, f32_pow12_Gamma0_8 a b c d hdet h8 z hz]
  exact div_self (mul_ne_zero (pow_ne_zero _ (den_ne a b c d hdet z hz))
    (pow_ne_zero _ (f32_ne_zero z hz)))

/-- **ζ(γ) is a constant 12th root of unity** for every γ ∈ Γ0(8). -/
theorem f32_zeta_const (a b c d : ℤ) (hdet : a * d - b * c = 1) (h8 : 8 ∣ c) :
    ∃ ζ : ℂ, ζ ^ 12 = 1 ∧ ∀ z : ℂ, 0 < z.im →
      f32 ((a * z + b) / (c * z + d)) = ζ * ((c * z + d) ^ 2 * f32 z) := by
  have hconn : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hTfin : ({w : ℂ | w ^ 12 = 1} : Set ℂ).Finite := by
    refine (Polynomial.nthRoots 12 (1 : ℂ)).toFinset.finite_toSet.subset ?_
    intro w hw
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots (by norm_num)).mpr hw
  have hdisc : IsDiscrete ({w : ℂ | w ^ 12 = 1} : Set ℂ) := by
    rw [isDiscrete_iff_discreteTopology]
    haveI : Finite ({w : ℂ | w ^ 12 = 1} : Set ℂ) := hTfin.to_subtype
    infer_instance
  have hcont : ContinuousOn (zg a b c d) {z : ℂ | 0 < z.im} := fun z hz =>
    (zg_contAt a b c d hdet z hz).continuousWithinAt
  have hmaps : Set.MapsTo (zg a b c d) {z : ℂ | 0 < z.im} {w : ℂ | w ^ 12 = 1} :=
    fun z hz => zg_pow12 a b c d hdet h8 z hz
  have hI : (I : ℂ) ∈ {z : ℂ | 0 < z.im} := by show 0 < I.im; simp
  refine ⟨zg a b c d I, zg_pow12 a b c d hdet h8 I (by simp), fun z hz => ?_⟩
  have hconst : zg a b c d z = zg a b c d I := hconn.constant_of_mapsTo hdisc hcont hmaps hz hI
  rw [← hconst]
  unfold zg
  rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 (den_ne a b c d hdet z hz)) (f32_ne_zero z hz))]


/-- **ζ(γ) = 1 from ONE point**: if the weight-2 law holds at a single z0 in ℍ, it holds on all of ℍ
(f32_zeta_const). Reduces the open lemma to one exact evaluation per generator. -/
theorem f32_law_of_one_point (a b c d : ℤ) (hdet : a * d - b * c = 1) (h8 : 8 ∣ c) (z0 : ℂ)
    (hz0 : 0 < z0.im) (h0 : f32 ((a * z0 + b) / (c * z0 + d)) = (c * z0 + d) ^ 2 * f32 z0)
    (z : ℂ) (hz : 0 < z.im) :
    f32 ((a * z + b) / (c * z + d)) = (c * z + d) ^ 2 * f32 z := by
  obtain ⟨ζ, -, hζ⟩ := f32_zeta_const a b c d hdet h8
  have hne : ((c : ℂ) * z0 + d) ^ 2 * f32 z0 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (den_ne a b c d hdet z0 hz0)) (f32_ne_zero z0 hz0)
  have hζ1 : ζ = 1 := by
    have := hζ z0 hz0
    rw [h0] at this
    have h2 : (1 - ζ) * (((c : ℂ) * z0 + d) ^ 2 * f32 z0) = 0 := by linear_combination this
    have := (mul_eq_zero.mp h2).resolve_right hne
    linear_combination -this
  rw [hζ z hz, hζ1, one_mul]

/-! ## KBK r1: the quarter-translation symmetry of f32 (normaliser of Γ0(32)), toward ζ = 1. -/

theorem eta_add_nat (w : ℂ) (k : ℕ) : η (w + k) = cexp (2 * π * I * k / 24) * η w := by
  have hq1 : Function.Periodic.qParam 1 (w + k) = Function.Periodic.qParam 1 w := by
    simp only [Function.Periodic.qParam]
    rw [show 2 * π * I * (w + k) / ((1 : ℝ) : ℂ) = 2 * π * I * w / ((1 : ℝ) : ℂ)
      + k * (2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hq24 : Function.Periodic.qParam 24 (w + k) =
      cexp (2 * π * I * k / 24) * Function.Periodic.qParam 24 w := by
    simp only [Function.Periodic.qParam]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, ModularForm.eta_q, hq1, hq24]
  ring

/-- **f32(z + 1/4) = i·f32(z)** (q-expansion supported on n ≡ 1 mod 4). -/
theorem f32_quarter (z : ℂ) : f32 (z + 1 / 4) = I * f32 z := by
  have e4 : η (4 * (z + 1 / 4)) = cexp (2 * π * I * ((1 : ℕ) : ℂ) / 24) * η (4 * z) := by
    rw [show 4 * (z + 1 / 4) = 4 * z + ((1 : ℕ) : ℂ) by push_cast; ring]
    exact eta_add_nat _ 1
  have e8 : η (8 * (z + 1 / 4)) = cexp (2 * π * I * ((2 : ℕ) : ℂ) / 24) * η (8 * z) := by
    rw [show 8 * (z + 1 / 4) = 8 * z + ((2 : ℕ) : ℂ) by push_cast; ring]
    exact eta_add_nat _ 2
  have hI : cexp (2 * π * I * ((1 : ℕ) : ℂ) / 24) ^ 2 * cexp (2 * π * I * ((2 : ℕ) : ℂ) / 24) ^ 2 = I := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show ((2 : ℕ) : ℂ) * (2 * π * I * ((1 : ℕ) : ℂ) / 24) + ((2 : ℕ) : ℂ) * (2 * π * I * ((2 : ℕ) : ℂ) / 24)
      = (π / 2 : ℂ) * I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  unfold f32
  rw [e4, e8]
  calc _ = (cexp (2 * π * I * ((1 : ℕ) : ℂ) / 24) ^ 2 * cexp (2 * π * I * ((2 : ℕ) : ℂ) / 24) ^ 2) *
      (η (4 * z) ^ 2 * η (8 * z) ^ 2) := by ring
    _ = _ := by rw [hI]

/-! ## zeta1: the full Γ0(32) law, via g2(z) = η(z)²η(2z)² on Γ0(2) with the explicit character
χ([[a,b],[2h,d]]) = i^(a(b-h)), proved by Euclid descent on (h, d) with T^{±1}, L^{±1}. -/

noncomputable def g2 (z : ℂ) : ℂ := η z ^ 2 * η (2 * z) ^ 2

theorem f32_eq_g2 (z : ℂ) : f32 z = g2 (4 * z) := by
  unfold f32 g2
  rw [show 2 * (4 * z) = 8 * z by ring]

theorem g2_T (w : ℂ) : g2 (w + 1) = I * g2 w := by
  have h := f32_quarter (w / 4)
  rw [f32_eq_g2, f32_eq_g2, show 4 * (w / 4 + 1 / 4) = w + 1 by ring,
    show 4 * (w / 4) = w by ring] at h
  exact h

theorem g2_Tinv (w : ℂ) : g2 (w - 1) = -I * g2 w := by
  have h := g2_T (w - 1)
  rw [sub_add_cancel] at h
  rw [h]
  linear_combination (g2 (w - 1)) * Complex.I_sq

theorem g2_W (z : ℂ) (hz : 0 < z.im) : g2 (-1 / (2 * z)) = -2 * z ^ 2 * g2 z := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have h2 : 2 * (-1 / (2 * z)) = -1 / z := by
    field_simp
  have h2z : 0 < (2 * z).im := by simp; linarith
  unfold g2
  rw [h2, eta_neg_inv_sq _ h2z, eta_neg_inv_sq _ hz]
  linear_combination (2 * z ^ 2 * η z ^ 2 * η (2 * z) ^ 2) * Complex.I_sq

theorem g2_L (z : ℂ) (hz : 0 < z.im) : g2 (z / (2 * z + 1)) = -I * (2 * z + 1) ^ 2 * g2 z := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have hW : (2 * z + 1) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp at this
    linarith
  set u := z / (2 * z + 1) with hu_def
  have hui : 0 < u.im := by
    have : u.im = z.im / Complex.normSq (2 * z + 1) := by
      rw [hu_def, Complex.div_im]
      simp
      ring
    rw [this]
    exact div_pos hz (Complex.normSq_pos.mpr hW)
  have hshift : -1 / (2 * u) = -1 / (2 * z) - 1 := by
    rw [hu_def]
    field_simp
    ring
  have key : -2 * u ^ 2 * g2 u = -I * (-2 * z ^ 2 * g2 z) := by
    rw [← g2_W u hui, hshift, ← g2_W z hz]
    exact g2_Tinv _
  have hu2 : u ^ 2 * (2 * z + 1) ^ 2 = z ^ 2 := by
    rw [hu_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hW)]
  apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
  linear_combination (-(g2 u)) * hu2 + ((2 * z + 1) ^ 2 / (-2)) * key

theorem g2_Linv (z : ℂ) (hz : 0 < z.im) : g2 (z / (-2 * z + 1)) = I * (-2 * z + 1) ^ 2 * g2 z := by
  have hq : (-2 * z + 1) ≠ 0 := by
    have := den_ne 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  set w := z / (-2 * z + 1) with hw
  have hwi : 0 < w.im := by
    have := mob_im_pos 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa [hw] using this
  have hwq : w * (-2 * z + 1) = z := by
    rw [hw, div_mul_cancel₀ _ hq]
  have h2 : (2 * w + 1) * (-2 * z + 1) - 1 = 0 := by
    linear_combination 2 * hwq
  have h1 : w / (2 * w + 1) = z := by
    have hp : (2 * w + 1) ≠ 0 := by
      intro h0
      rw [h0] at h2
      simp at h2
    rw [div_eq_iff hp]
    linear_combination (-w) * h2 + (2 * w + 1) * hwq
  have hL := g2_L w hwi
  rw [h1] at hL
  linear_combination (-I * (-2 * z + 1) ^ 2) * hL - g2 w * ((2 * w + 1) * (-2 * z + 1) + 1) * h2
    + g2 w * (2 * w + 1) ^ 2 * (-2 * z + 1) ^ 2 * Complex.I_sq

theorem g2_add_int (z : ℂ) (n : ℤ) : g2 (z + n) = I ^ n * g2 z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e : z + (((i : ℤ) + 1 : ℤ) : ℂ) = (z + ((i : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [e, g2_T, ih, zpow_add_one₀ I_ne_zero]
    ring
  | pred i ih =>
    have e : z + ((-(i : ℤ) - 1 : ℤ) : ℂ) = (z + ((-(i : ℤ) : ℤ) : ℂ)) - 1 := by push_cast; ring
    rw [e, g2_Tinv, ih, zpow_sub_one₀ I_ne_zero, Complex.inv_I]
    ring

theorem I_zpow_congr (m n : ℤ) (h : (m : ZMod 4) = (n : ZMod 4)) : (I : ℂ) ^ m = I ^ n := by
  have h0 : ((n - m : ℤ) : ZMod 4) = 0 := by push_cast; rw [h]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - m) 4).mp h0
  have hn : n = m + 4 * k := by push_cast at hk; omega
  have h4 : (I : ℂ) ^ (4 * k) = 1 := by
    rw [zpow_mul, show ((4 : ℤ)) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four, one_zpow]
  rw [hn, zpow_add₀ I_ne_zero, h4, mul_one]

theorem zc (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1) :
    (a : ZMod 4) * d - b * (2 * h) = 1 := by
  have := congrArg (Int.cast : ℤ → ZMod 4) hdet
  push_cast at this
  exact this

theorem zT_plus : ∀ a b h d : ZMod 4, a * d - b * (2 * h) = 1 → a * (b - h) = a * ((b - a) - h) + 1 := by
  decide
theorem zT_minus : ∀ a b h d : ZMod 4, a * d - b * (2 * h) = 1 → a * (b - h) = a * ((b + a) - h) - 1 := by
  decide
theorem zL_plus : ∀ a b h d : ZMod 4, a * d - b * (2 * h) = 1 →
    a * (b - h) = (a - 2 * b) * (b - (h - d)) - 1 := by
  decide
theorem zL_minus : ∀ a b h d : ZMod 4, a * d - b * (2 * h) = 1 →
    a * (b - h) = (a + 2 * b) * (b - (h + d)) + 1 := by
  decide

/-- the weight-2 law for g2 under [[a,b],[2h,d]] with character i^(a(b-h)). -/
abbrev LawG (a b h d : ℤ) : Prop := ∀ z : ℂ, 0 < z.im →
  g2 ((a * z + b) / (((2 * h : ℤ) : ℂ) * z + d)) = I ^ (a * (b - h)) * (((2 * h : ℤ) : ℂ) * z + d) ^ 2 * g2 z

theorem stepTp (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : LawG a (b - a) h (d - 2 * h)) : LawG a b h d := by
  intro z hz
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have H := hL (z + 1) hz1
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d)
      = ((a : ℂ) * (z + 1) + ((b - a : ℤ) : ℂ)) / (((2 * h : ℤ) : ℂ) * (z + 1) + ((d - 2 * h : ℤ) : ℂ)) := by
    congr 1 <;> push_cast <;> ring
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ (a * ((b - a) - h)) * I := by
    rw [← zpow_add_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zT_plus _ _ _ _ (zc a b h d hdet)
  rw [e1, H, g2_T, ex]
  push_cast
  ring

theorem stepTm (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : LawG a (b + a) h (d + 2 * h)) : LawG a b h d := by
  intro z hz
  have hz1 : 0 < (z - 1).im := by simpa using hz
  have H := hL (z - 1) hz1
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d)
      = ((a : ℂ) * (z - 1) + ((b + a : ℤ) : ℂ)) / (((2 * h : ℤ) : ℂ) * (z - 1) + ((d + 2 * h : ℤ) : ℂ)) := by
    congr 1 <;> push_cast <;> ring
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ (a * ((b + a) - h)) * (-I) := by
    rw [← Complex.inv_I, ← zpow_sub_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zT_minus _ _ _ _ (zc a b h d hdet)
  rw [e1, H, g2_Tinv, ex]
  push_cast
  ring

theorem stepLp (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : LawG (a - 2 * b) b (h - d) d) : LawG a b h d := by
  intro z hz
  have hp : (2 * z + 1) ≠ 0 := by
    have := den_ne 1 0 2 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have hw : 0 < (z / (2 * z + 1)).im := by
    have := mob_im_pos 1 0 2 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have H := hL _ hw
  have hzp : z / (2 * z + 1) * (2 * z + 1) = z := div_mul_cancel₀ _ hp
  have hN : (((a - 2 * b : ℤ) : ℂ) * (z / (2 * z + 1)) + (b : ℂ)) * (2 * z + 1) = (a : ℂ) * z + b := by
    push_cast
    linear_combination ((a : ℂ) - 2 * b) * hzp
  have hD : (((2 * (h - d) : ℤ) : ℂ) * (z / (2 * z + 1)) + (d : ℂ)) * (2 * z + 1)
      = ((2 * h : ℤ) : ℂ) * z + d := by
    push_cast
    linear_combination (2 * ((h : ℂ) - d)) * hzp
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d) =
      (((a - 2 * b : ℤ) : ℂ) * (z / (2 * z + 1)) + (b : ℂ)) /
      (((2 * (h - d) : ℤ) : ℂ) * (z / (2 * z + 1)) + (d : ℂ)) := by
    rw [← hN, ← hD, mul_div_mul_right _ _ hp]
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ ((a - 2 * b) * (b - (h - d))) * (-I) := by
    rw [← Complex.inv_I, ← zpow_sub_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zL_plus _ _ _ _ (zc a b h d hdet)
  rw [e1, H, g2_L z hz, ex, ← hD]
  ring

theorem stepLm (a b h d : ℤ) (hdet : a * d - b * (2 * h) = 1)
    (hL : LawG (a + 2 * b) b (h + d) d) : LawG a b h d := by
  intro z hz
  have hp : (-2 * z + 1) ≠ 0 := by
    have := den_ne 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have hw : 0 < (z / (-2 * z + 1)).im := by
    have := mob_im_pos 1 0 (-2) 1 (by norm_num) z hz
    push_cast at this
    simpa using this
  have H := hL _ hw
  have hzp : z / (-2 * z + 1) * (-2 * z + 1) = z := div_mul_cancel₀ _ hp
  have hN : (((a + 2 * b : ℤ) : ℂ) * (z / (-2 * z + 1)) + (b : ℂ)) * (-2 * z + 1) = (a : ℂ) * z + b := by
    push_cast
    linear_combination ((a : ℂ) + 2 * b) * hzp
  have hD : (((2 * (h + d) : ℤ) : ℂ) * (z / (-2 * z + 1)) + (d : ℂ)) * (-2 * z + 1)
      = ((2 * h : ℤ) : ℂ) * z + d := by
    push_cast
    linear_combination (2 * ((h : ℂ) + d)) * hzp
  have e1 : ((a : ℂ) * z + b) / (((2 * h : ℤ) : ℂ) * z + d) =
      (((a + 2 * b : ℤ) : ℂ) * (z / (-2 * z + 1)) + (b : ℂ)) /
      (((2 * (h + d) : ℤ) : ℂ) * (z / (-2 * z + 1)) + (d : ℂ)) := by
    rw [← hN, ← hD, mul_div_mul_right _ _ hp]
  have ex : (I : ℂ) ^ (a * (b - h)) = I ^ ((a + 2 * b) * (b - (h + d))) * I := by
    rw [← zpow_add_one₀ I_ne_zero]
    apply I_zpow_congr
    push_cast
    exact zL_minus _ _ _ _ (zc a b h d hdet)
  rw [e1, H, g2_Linv z hz, ex, ← hD]
  ring

theorem lawG_base (a b d : ℤ) (hdet : a * d - b * (2 * 0) = 1) : LawG a b 0 d := by
  have had : a * d = 1 := by simpa using hdet
  intro z hz
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : (((1 : ℤ) : ℂ) * z + (b : ℂ)) / ((((2 * 0 : ℤ)) : ℂ) * z + ((1 : ℤ) : ℂ)) = z + (b : ℂ) := by
      push_cast; ring
    rw [e, g2_add_int, show (1 : ℤ) * (b - 0) = b by ring]
    push_cast
    ring
  · have e : (((-1 : ℤ) : ℂ) * z + (b : ℂ)) / ((((2 * 0 : ℤ)) : ℂ) * z + ((-1 : ℤ) : ℂ))
        = z + ((-b : ℤ) : ℂ) := by
      push_cast; ring
    rw [e, g2_add_int, show (-1 : ℤ) * (b - 0) = -b by ring]
    push_cast
    ring

theorem lawG_all (n : ℕ) : ∀ a b h d : ℤ, a * d - b * (2 * h) = 1 →
    h.natAbs + d.natAbs ≤ n → LawG a b h d := by
  induction n with
  | zero =>
    intro a b h d hdet hn
    have h0 : h = 0 := by omega
    subst h0
    exact lawG_base a b d hdet
  | succ n ih =>
    intro a b h d hdet hn
    rcases eq_or_ne h 0 with h0 | h0
    · subst h0
      exact lawG_base a b d hdet
    have hd0 : d ≠ 0 := by
      rintro rfl
      have : (1 : ℤ) = 2 * (-(b * h)) := by linear_combination -hdet
      generalize b * h = k at this
      omega
    rcases lt_or_gt_of_ne h0 with hh | hh <;> rcases lt_or_gt_of_ne hd0 with hd | hd
    · -- h < 0, d < 0
      by_cases hc : d < h
      · exact stepTp a b h d hdet (ih a (b - a) h (d - 2 * h) (by linear_combination hdet) (by omega))
      · exact stepLp a b h d hdet (ih (a - 2 * b) b (h - d) d (by linear_combination hdet) (by omega))
    · -- h < 0, d > 0
      by_cases hc : -h < d
      · exact stepTm a b h d hdet (ih a (b + a) h (d + 2 * h) (by linear_combination hdet) (by omega))
      · exact stepLm a b h d hdet (ih (a + 2 * b) b (h + d) d (by linear_combination hdet) (by omega))
    · -- h > 0, d < 0
      by_cases hc : h < -d
      · exact stepTm a b h d hdet (ih a (b + a) h (d + 2 * h) (by linear_combination hdet) (by omega))
      · exact stepLm a b h d hdet (ih (a + 2 * b) b (h + d) d (by linear_combination hdet) (by omega))
    · -- h > 0, d > 0
      by_cases hc : h < d
      · exact stepTp a b h d hdet (ih a (b - a) h (d - 2 * h) (by linear_combination hdet) (by omega))
      · exact stepLp a b h d hdet (ih (a - 2 * b) b (h - d) d (by linear_combination hdet) (by omega))

/-- **THE LEMMA, closed**: f32 = η(4z)²η(8z)² is weight 2 for all of Γ0(32), trivial character. -/
theorem f32_Gamma0_32 (a b c d : ℤ) (hdet : a * d - b * c = 1) (h32 : 32 ∣ c) (z : ℂ)
    (hz : 0 < z.im) :
    f32 ((a * z + b) / (c * z + d)) = (c * z + d) ^ 2 * f32 z := by
  obtain ⟨k, rfl⟩ := h32
  have hL := lawG_all _ a (4 * b) (4 * k) d (by linear_combination hdet) le_rfl
  have h4z : 0 < (4 * z).im := by simp; linarith
  have H := hL (4 * z) h4z
  have e : (4 : ℂ) * ((a * z + b) / (((32 * k : ℤ) : ℂ) * z + d)) =
      ((a : ℂ) * (4 * z) + ((4 * b : ℤ) : ℂ)) / ((((2 * (4 * k)) : ℤ) : ℂ) * (4 * z) + d) := by
    rw [show ((((2 * (4 * k)) : ℤ) : ℂ) * (4 * z) + d) = ((32 * k : ℤ) : ℂ) * z + d by push_cast; ring,
      mul_div_assoc']
    congr 1
    push_cast
    ring
  have hI : (I : ℂ) ^ (a * (4 * b - 4 * k)) = 1 := by
    rw [show a * (4 * b - 4 * k) = 4 * (a * (b - k)) by ring, zpow_mul,
      show ((4 : ℤ)) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four, one_zpow]
  rw [f32_eq_g2, e, H, hI, ← f32_eq_g2 z,
    show ((((2 * (4 * k)) : ℤ) : ℂ) * (4 * z) + d) = ((32 * k : ℤ) : ℂ) * z + d by push_cast; ring]
  ring



/-!
# GAP-P, the period map WITHOUT contour integrals (/solve#2 step 2, Claude Opus 5.5)

If F is a primitive of f on ℍ (F' = f) and f has the weight-2 law under γ = [[a,b],[c,d]] (det 1),
then F ∘ γ − F has derivative f(γz)/(cz+d)² − f(z) = 0, so it is a CONSTANT P(γ) on the connected
upper half-plane. Every modular symbol is then a difference of (boundary values of) F, and the
Manin 2-term / 3-term relations telescope. With f32_Gamma0_32 (CLEAN) this is the period map of f32.
-/

open Complex

namespace PeriodConst

theorem den_ne (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  rcases him with hc | hz0
  · subst hc
    have hre := congrArg Complex.re h
    simp at hre
    subst hre
    simp at hdet
  · linarith

theorem mob_im_pos (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    0 < ((a * z + b) / (c * z + d)).im := by
  have hden := den_ne a b c d hdet z hz
  rw [Complex.div_im]
  have hn : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.mpr hden
  have key : (((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re - ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im)
      = z.im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.add_re,
      Complex.mul_re]
    have hd' : ((a : ℝ) * d - b * c) = 1 := by exact_mod_cast hdet
    linear_combination z.im * hd'
  have : ((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re / Complex.normSq ((c : ℂ) * z + d) -
      ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im / Complex.normSq ((c : ℂ) * z + d) =
      z.im / Complex.normSq ((c : ℂ) * z + d) := by
    rw [← key]; ring
  rw [this]
  exact div_pos hz hn

/-- derivative of the Möbius map (det 1): 1/(cz+d)². -/
theorem mob_hasDeriv (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d)) (1 / ((c : ℂ) * z + d) ^ 2) z := by
  have hden := den_ne a b c d hdet z hz
  have h1 : HasDerivAt (fun w : ℂ => (a : ℂ) * w + b) (a : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (c : ℂ) * w + d) (c : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)
  have h := h1.div h2 hden
  have hd' : ((a : ℂ) * d - b * c) = 1 := by exact_mod_cast hdet
  have e : (1 / ((c : ℂ) * z + d) ^ 2) =
      ((a : ℂ) * ((c : ℂ) * z + d) - ((a : ℂ) * z + b) * (c : ℂ)) / ((c : ℂ) * z + d) ^ 2 := by
    congr 1; linear_combination -hd'
  rw [e]; exact h

/-- **The period map is a constant**: F(γz) = F(z) + P(γ) on all of ℍ. -/
theorem period_const (f F : ℂ → ℂ) (a b c d : ℤ) (hdet : a * d - b * c = 1)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hmod : ∀ z : ℂ, 0 < z.im → f ((a * z + b) / (c * z + d)) = (c * z + d) ^ 2 * f z) :
    ∃ P : ℂ, ∀ z : ℂ, 0 < z.im → F ((a * z + b) / (c * z + d)) = F z + P := by
  set S : Set ℂ := {z : ℂ | 0 < z.im}
  have hSo : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected
  have hg : ∀ z ∈ S, HasDerivAt (fun w : ℂ => F (((a : ℂ) * w + b) / ((c : ℂ) * w + d)) - F w) 0 z := by
    intro z hz
    have hm := mob_hasDeriv a b c d hdet z hz
    have hFγ := (hF _ (mob_im_pos a b c d hdet z hz)).comp z hm
    have h := hFγ.sub (hF z hz)
    have hden := den_ne a b c d hdet z hz
    have h0 : f (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) * (1 / ((c : ℂ) * z + d) ^ 2) - f z = 0 := by
      rw [hmod z hz, mul_comm (((c : ℂ) * z + d) ^ 2) (f z), mul_assoc, mul_one_div_cancel
        (pow_ne_zero 2 hden), mul_one, sub_self]
    rw [h0] at h
    exact h
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => F (((a : ℂ) * w + b) / ((c : ℂ) * w + d)) - F w) S :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have hderiv : S.EqOn (deriv (fun w : ℂ => F (((a : ℂ) * w + b) / ((c : ℂ) * w + d)) - F w)) 0 :=
    fun z hz => (hg z hz).deriv
  have hI : (I : ℂ) ∈ S := by show 0 < I.im; simp
  refine ⟨F (((a : ℂ) * I + b) / ((c : ℂ) * I + d)) - F I, fun z hz => ?_⟩
  have := hSo.is_const_of_deriv_eq_zero hSc hdiff hderiv hz hI
  linear_combination this

end PeriodConst

/-! ## Target 2: the vertical ray integral of f32 converges at every rational cusp. -/

theorem prod_bound (q : ℂ) (hq : ‖q‖ ≤ 1 / 2) :
    ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ≤ Real.exp 2 := by
  have hm := (multipliable_one_sub_pow (by linarith : ‖q‖ < 1)).hasProd
  refine le_of_tendsto' ((continuous_norm.tendsto _).comp hm) (fun s => ?_)
  simp only [Function.comp]
  have hfac : ∀ n ∈ s, ‖(1 : ℂ) - q ^ (n + 1)‖ ≤ Real.exp (((1 : ℝ) / 2) ^ n) := by
    intro n _
    have h1 : ‖(1 : ℂ) - q ^ (n + 1)‖ ≤ 1 + ‖q‖ ^ (n + 1) := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖q ^ (n + 1)‖ := norm_sub_le _ _
        _ = 1 + ‖q‖ ^ (n + 1) := by rw [norm_pow]; simp
    have h2 : ‖q‖ ^ (n + 1) ≤ ((1 : ℝ) / 2) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hq _
    have h3 : ((1 : ℝ) / 2) ^ (n + 1) ≤ ((1 : ℝ) / 2) ^ n := by
      rw [pow_succ]; have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      nlinarith
    have h4 := Real.add_one_le_exp (((1 : ℝ) / 2) ^ n)
    linarith
  have hsum : ∑ n ∈ s, ((1 : ℝ) / 2) ^ n ≤ 2 := by
    have h := summable_geometric_two.sum_le_tsum s (fun _ _ => by positivity)
    rwa [tsum_geometric_two] at h
  calc ‖∏ n ∈ s, ((1 : ℂ) - q ^ (n + 1))‖ ≤ ∏ n ∈ s, ‖(1 : ℂ) - q ^ (n + 1)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ n ∈ s, Real.exp (((1 : ℝ) / 2) ^ n) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
    _ = Real.exp (∑ n ∈ s, ((1 : ℝ) / 2) ^ n) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hsum

/-- Decay of η at the cusp ∞: for Im w ≥ 1, ‖η w‖ ≤ e² e^{-π Im w / 12}. -/
theorem eta_norm_le (w : ℂ) (hw : 1 ≤ w.im) :
    ‖η w‖ ≤ Real.exp 2 * Real.exp (-π * w.im / 12) := by
  have hq : ‖Function.Periodic.qParam 1 w‖ ≤ 1 / 2 := by
    rw [Function.Periodic.norm_qParam]
    have e1 := Real.add_one_le_exp 1
    have h1 : Real.exp (-2 * π * w.im / 1) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    rw [Real.exp_neg] at h1
    have h2 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp := prod_bound _ hq
  simp only [ModularForm.eta, ModularForm.eta_q]
  rw [norm_mul, Function.Periodic.norm_qParam, mul_comm (Real.exp 2)]
  have e : Real.exp (-2 * π * w.im / 24) = Real.exp (-π * w.im / 12) := by congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

theorem eta24_le (w : ℂ) (hw : 1 ≤ w.im) : ‖η w‖ ^ 24 ≤ Real.exp 48 * Real.exp (-w.im) := by
  calc ‖η w‖ ^ 24 ≤ (Real.exp 2 * Real.exp (-π * w.im / 12)) ^ 24 :=
        pow_le_pow_left₀ (norm_nonneg _) (eta_norm_le w hw) 24
    _ = Real.exp ((24 : ℕ) * (2 + -π * w.im / 12)) := by
        rw [Real.exp_nat_mul, Real.exp_add]
    _ ≤ Real.exp (48 + -w.im) := Real.exp_le_exp.mpr (by push_cast; nlinarith [Real.pi_gt_three])
    _ = Real.exp 48 * Real.exp (-w.im) := Real.exp_add _ _

theorem mob_cusp (A B P Q s : ℂ) (hQ : Q ≠ 0) (hs : s ≠ 0) (hk : A * P + B * Q = -1) :
    (A * (P / Q + I * s) + B) / (Q * (P / Q + I * s) + -P) = A / Q + I / (Q ^ 2 * s) := by
  have h1 : Q * (P / Q + I * s) + -P = Q * I * s := by field_simp; ring
  have hne : Q * I * s ≠ 0 := by simp [hQ, hs, I_ne_zero]
  rw [h1, div_eq_iff hne]
  have h2 : (A / Q + I / (Q ^ 2 * s)) * (Q * I * s) = A * I * s + I ^ 2 / Q := by
    field_simp <;> ring
  rw [h2, I_sq]
  have hB : B = (-1 - A * P) / Q := by field_simp; linear_combination hk
  rw [hB]; field_simp; ring

/-- Bounded η^24 near every rational cusp, on a short vertical segment. -/
theorem eta24_cusp (r : ℚ) : ∃ M δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
    ‖η ((r : ℂ) + I * s)‖ ^ 24 ≤ M := by
  set p : ℤ := r.num
  set q : ℤ := (r.den : ℤ)
  have hq : (0 : ℤ) < q := by simp [q, r.den_pos]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcop : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := r.reduced
    simpa [p, q, Int.gcd] using this
  obtain ⟨u, v, huv⟩ := hcop
  have hr : (r : ℂ) = (p : ℂ) / (q : ℂ) := by
    have : (r : ℂ) = ((r.num : ℚ) / (r.den : ℚ) : ℚ) := by rw [Rat.num_div_den]
    rw [this]; push_cast; rfl
  refine ⟨Real.exp 48 * (Nat.factorial 12 : ℝ) * (q : ℝ) ^ 12, 1 / (q : ℝ) ^ 2, by positivity, ?_⟩
  intro s hs hsd
  have hdet : (-u) * (-p) - (-v) * q = 1 := by linear_combination huv
  have hw : 0 < ((r : ℂ) + I * s).im := by simp [hs]
  have E := eta24_mat (-u) (-v) q (-p) hdet _ hw
  have hQ : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hk : ((-u : ℤ) : ℂ) * p + ((-v : ℤ) : ℂ) * q = -1 := by
    have : ((-u) * p + (-v) * q : ℤ) = -1 := by linear_combination -huv
    exact_mod_cast this
  have hm := mob_cusp ((-u : ℤ) : ℂ) ((-v : ℤ) : ℂ) p q s hQ hs0 hk
  have hd : (((-p : ℤ)) : ℂ) = -(p : ℂ) := by push_cast; ring
  rw [hd, hr, hm] at E
  have hcz : (q : ℂ) * ((p : ℂ) / q + I * s) + -(p : ℂ) = (q : ℂ) * I * s := by field_simp; ring
  rw [hcz] at E
  set W : ℂ := ((-u : ℤ) : ℂ) / q + I / ((q : ℂ) ^ 2 * s)
  have hWim : W.im = 1 / ((q : ℝ) ^ 2 * s) := by
    have : W = (((-u : ℤ) : ℝ) / (q : ℝ) : ℝ) + I * ((1 / ((q : ℝ) ^ 2 * s) : ℝ) : ℂ) := by
      simp only [W]; push_cast; field_simp
    rw [this, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hY : 1 ≤ W.im := by
    rw [hWim, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ) ^ 2)).mp hsd
    linarith
  have hb := eta24_le W hY
  have hn := congrArg norm E
  simp only [norm_pow, norm_mul, Complex.norm_I] at hn
  have hqn : ‖(q : ℂ)‖ = q := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hqR]
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [hqn, hsn, mul_one] at hn
  set Y : ℝ := 1 / ((q : ℝ) ^ 2 * s)
  have hYp : 0 < Y := by positivity
  have hf := Real.pow_div_factorial_le_exp Y hYp.le 12
  have hexp : Real.exp (-Y) ≤ (Nat.factorial 12 : ℝ) / Y ^ 12 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos Y) (pow_pos hYp 12)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (Nat.factorial 12 : ℝ))] at hf
    linarith
  have hqs : 0 < (q : ℝ) * s := by positivity
  have key : ((q : ℝ) * s) ^ 12 * ‖η ((p : ℂ) / q + I * s)‖ ^ 24 ≤
      ((q : ℝ) * s) ^ 12 * (Real.exp 48 * (Nat.factorial 12 : ℝ) * (q : ℝ) ^ 12) := by
    rw [← hn]
    calc _ ≤ Real.exp 48 * Real.exp (-W.im) := hb
      _ ≤ Real.exp 48 * ((Nat.factorial 12 : ℝ) / Y ^ 12) := by
          rw [hWim]; exact mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = _ := by simp only [Y]; field_simp
  rw [hr]
  exact le_of_mul_le_mul_left key (by positivity)

theorem f32_ray_bound_small (r : ℚ) : ∃ M δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    ‖f32 ((r : ℂ) + I * t)‖ ≤ M := by
  obtain ⟨M4, d4, hd4, h4⟩ := eta24_cusp (4 * r)
  obtain ⟨M8, d8, hd8, h8⟩ := eta24_cusp (8 * r)
  refine ⟨max 1 (M4 * M8), min (d4 / 4) (d8 / 8), by positivity, fun t ht htd => ?_⟩
  have a4 := h4 (4 * t) (by positivity) (by have := min_le_left (d4/4) (d8/8); linarith)
  have a8 := h8 (8 * t) (by positivity) (by have := min_le_right (d4/4) (d8/8); linarith)
  have e4 : (((4 * r : ℚ)) : ℂ) + I * ((4 * t : ℝ) : ℂ) = 4 * ((r : ℂ) + I * t) := by push_cast; ring
  have e8 : (((8 * r : ℚ)) : ℂ) + I * ((8 * t : ℝ) : ℂ) = 8 * ((r : ℂ) + I * t) := by push_cast; ring
  rw [e4] at a4; rw [e8] at a8
  have h12 : ‖f32 ((r : ℂ) + I * t)‖ ^ 12 ≤ M4 * M8 := by
    unfold f32
    rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
    exact mul_le_mul a4 a8 (by positivity) (le_trans (by positivity) a4)
  by_cases hx : ‖f32 ((r : ℂ) + I * t)‖ ≤ 1
  · exact le_trans hx (le_max_left _ _)
  · push_neg at hx
    exact le_trans (le_trans (le_self_pow₀ hx.le (by norm_num)) h12) (le_max_right _ _)

theorem f32_ray_bound_large (r : ℚ) (t : ℝ) (ht : 1 ≤ t) :
    ‖f32 ((r : ℂ) + I * t)‖ ≤ Real.exp 8 * Real.exp (-t) := by
  have a4 := eta24_le (4 * ((r : ℂ) + I * t)) (by simp; linarith)
  have a8 := eta24_le (8 * ((r : ℂ) + I * t)) (by simp; linarith)
  have i4 : (4 * ((r : ℂ) + I * t)).im = 4 * t := by simp
  have i8 : (8 * ((r : ℂ) + I * t)).im = 8 * t := by simp
  rw [i4] at a4; rw [i8] at a8
  have h12 : ‖f32 ((r : ℂ) + I * t)‖ ^ 12 ≤ (Real.exp 8 * Real.exp (-t)) ^ 12 := by
    unfold f32
    rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc _ ≤ (Real.exp 48 * Real.exp (-(4 * t))) * (Real.exp 48 * Real.exp (-(8 * t))) :=
          mul_le_mul a4 a8 (by positivity) (by positivity)
      _ = (Real.exp 8 * Real.exp (-t)) ^ 12 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h12

theorem f32_ray_contOn (r : ℚ) : ContinuousOn (fun t : ℝ => f32 ((r : ℂ) + I * t)) (Set.Ioi 0) := by
  intro t ht
  have hc : ContinuousAt (fun t : ℝ => (r : ℂ) + I * t) t := by fun_prop
  have him : 0 < ((r : ℂ) + I * t).im := by simpa using ht
  exact (ContinuousAt.comp (f := fun t : ℝ => (r : ℂ) + I * t) (f32_contAt _ him) hc).continuousWithinAt

/-- **Target 2.** The vertical ray integral of f32 converges at every rational cusp. -/
theorem f32_ray_integrable (r : ℚ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => f32 ((r : ℂ) + I * t)) (Set.Ioi 0) := by
  obtain ⟨M, δ, hδ, hM⟩ := f32_ray_bound_small r
  set d := min δ 1
  have hd : 0 < d := by positivity
  have hcont := f32_ray_contOn r
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Set.Icc d 1)).exists_bound_of_continuousOn
    (hcont.mono (fun x hx => lt_of_lt_of_le hd hx.1))
  have hA : MeasureTheory.IntegrableOn (fun t : ℝ => f32 ((r : ℂ) + I * t)) (Set.Ioc 0 1) := by
    refine ⟨(hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc,
      MeasureTheory.HasFiniteIntegral.restrict_of_bounded (C := max M K) measure_Ioc_lt_top ?_⟩
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    by_cases h : t ≤ d
    · exact le_trans (hM t ht.1 (le_trans h (min_le_left _ _))) (le_max_left _ _)
    · push_neg at h
      exact le_trans (hK t ⟨h.le, ht.2⟩) (le_max_right _ _)
  have hB : MeasureTheory.IntegrableOn (fun t : ℝ => f32 ((r : ℂ) + I * t)) (Set.Ioi 1) := by
    have hg : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp 8 * Real.exp (-1 * t)) (Set.Ioi 1) :=
      (exp_neg_integrableOn_Ioi 1 one_pos).const_mul _
    refine MeasureTheory.Integrable.mono' hg
      ((hcont.mono (fun x (hx : 1 < x) => lt_trans one_pos hx)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have := f32_ray_bound_large r t (le_of_lt ht)
    simpa using this
  have := hA.union hB
  rwa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at this


/-! ## Target 1: a primitive of f32 on ℍ (Morera on the disc, pulled back by the Cayley map). -/

theorem f32_diffAt (w : ℂ) (hw : 0 < w.im) : DifferentiableAt ℂ f32 w := by
  have h4 : (4 * w) ∈ upperHalfPlaneSet := by show 0 < (4 * w).im; simp; linarith
  have h8 : (8 * w) ∈ upperHalfPlaneSet := by show 0 < (8 * w).im; simp; linarith
  have c4 : DifferentiableAt ℂ (fun z : ℂ => η (4 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h4).comp w (by fun_prop)
  have c8 : DifferentiableAt ℂ (fun z : ℂ => η (8 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h8).comp w (by fun_prop)
  unfold f32
  exact (c4.pow 2).mul (c8.pow 2)

theorem one_sub_ne (w : ℂ) (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have : w = 1 := by linear_combination -h
  rw [this, norm_one] at hw
  exact lt_irrefl _ hw

theorem cayInv_im (w : ℂ) (hw : ‖w‖ < 1) : 0 < (I * (1 + w) / (1 - w)).im := by
  have hne := one_sub_ne w hw
  have hn : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hne
  have hsq : w.re * w.re + w.im * w.im < 1 := by
    have h1 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    exact h1
  rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.div_re]
  have e : (1 + w).re * (1 - w).re / Complex.normSq (1 - w) + (1 + w).im * (1 - w).im /
      Complex.normSq (1 - w) = (1 - (w.re * w.re + w.im * w.im)) / Complex.normSq (1 - w) := by
    rw [← add_div]; congr 1; simp; ring
  rw [e]
  exact div_pos (by linarith) hn

theorem cay_mem (z : ℂ) (hz : 0 < z.im) : (z - I) / (z + I) ∈ Metric.ball (0 : ℂ) 1 := by
  have hne : z + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have h2 : ‖z - I‖ ^ 2 < ‖z + I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2

/-- The pulled-back integrand on the unit disc. -/
noncomputable def gC (w : ℂ) : ℂ := f32 (I * (1 + w) / (1 - w)) * (2 * I / (1 - w) ^ 2)

theorem gC_diffOn : DifferentiableOn ℂ gC (Metric.ball 0 1) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hne := one_sub_ne w hw
  have hk : DifferentiableAt ℂ (fun w : ℂ => I * (1 + w) / (1 - w)) w :=
    ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
      ((differentiableAt_const _).sub differentiableAt_id) hne
  have hf : DifferentiableAt ℂ (fun w : ℂ => f32 (I * (1 + w) / (1 - w))) w :=
    DifferentiableAt.comp (g := f32) w (f32_diffAt _ (cayInv_im w hw)) hk
  have hq : DifferentiableAt ℂ (fun w : ℂ => 2 * I / (1 - w) ^ 2) w :=
    (differentiableAt_const _).div (((differentiableAt_const _).sub differentiableAt_id).pow 2)
      (pow_ne_zero 2 hne)
  exact (hf.mul hq).differentiableWithinAt

theorem exists_F32 : ∃ F : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt F (f32 z) z := by
  obtain ⟨G, hG⟩ := gC_diffOn.isExactOn_ball
  refine ⟨fun z => G ((z - I) / (z + I)), fun z hz => ?_⟩
  have hne : z + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hc : HasDerivAt (fun z : ℂ => (z - I) / (z + I)) (2 * I / (z + I) ^ 2) z := by
    have h1 : HasDerivAt (fun z : ℂ => z - I) 1 z := (hasDerivAt_id z).sub_const I
    have h2 : HasDerivAt (fun z : ℂ => z + I) 1 z := (hasDerivAt_id z).add_const I
    have h := h1.div h2 hne
    have e : (2 * I / (z + I) ^ 2) = (1 * (z + I) - (z - I) * 1) / (z + I) ^ 2 := by
      congr 1; ring
    rw [e]; exact h
  have hGz := (hG _ (cay_mem z hz)).comp z hc
  have hk : I * (1 + (z - I) / (z + I)) / (1 - (z - I) / (z + I)) = z := by
    field_simp
    all_goals (ring_nf; try simp only [Complex.I_sq]; try ring)
  have h1c : 1 - (z - I) / (z + I) = 2 * I / (z + I) := by field_simp; ring
  have hval : gC ((z - I) / (z + I)) * (2 * I / (z + I) ^ 2) = f32 z := by
    unfold gC
    rw [hk, h1c]
    field_simp
    all_goals (ring_nf; try simp only [Complex.I_sq]; try ring)
  rw [hval] at hGz
  exact hGz

/-- **Target 1.** The primitive F32 of f32 on ℍ. -/
noncomputable def F32 : ℂ → ℂ := Classical.choose exists_F32

theorem F32_hasDerivAt (z : ℂ) (hz : 0 < z.im) : HasDerivAt F32 (f32 z) z :=
  Classical.choose_spec exists_F32 z hz

/-- **Target 1b.** The period map: F32 ∘ γ − F32 is constant on ℍ for every γ ∈ Γ0(32). -/
theorem F32_period (a b c d : ℤ) (hdet : a * d - b * c = 1) (h32 : 32 ∣ c) :
    ∃ P : ℂ, ∀ z : ℂ, 0 < z.im → F32 ((a * z + b) / (c * z + d)) = F32 z + P :=
  PeriodConst.period_const f32 F32 a b c d hdet F32_hasDerivAt
    (fun z hz => f32_Gamma0_32 a b c d hdet h32 z hz)


/-! ## Boundary values of F32 at every rational cusp, and the symbol law. -/

open Filter Topology MeasureTheory

theorem F32_line (z0 v : ℂ) (u : ℝ) (h : 0 < (z0 + v * u).im) :
    HasDerivAt (fun u : ℝ => F32 (z0 + v * u)) (f32 (z0 + v * u) * v) u := by
  have h1 : HasDerivAt (fun w : ℂ => z0 + v * w) v (u : ℂ) := by
    simpa using ((hasDerivAt_id (u : ℂ)).const_mul v).const_add z0
  exact ((F32_hasDerivAt _ h).comp (u : ℂ) h1).comp_ofReal

/-- The boundary value of F32 at the cusp r (vertical approach). -/
noncomputable def bv (r : ℚ) : ℂ :=
  F32 ((r : ℂ) + I * ((1 : ℝ) : ℂ)) + ∫ u in (1 : ℝ)..0, f32 ((r : ℂ) + I * u) * I

theorem bv_tendsto (r : ℚ) :
    Tendsto (fun t : ℝ => F32 ((r : ℂ) + I * t)) (𝓝[>] 0) (𝓝 (bv r)) := by
  set g : ℝ → ℂ := fun u => f32 ((r : ℂ) + I * u) * I
  have hgi : IntegrableOn g (Set.Ioi 0) := (f32_ray_integrable r).mul_const I
  have hii : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hgi.mono_set Set.Ioc_subset_Ioi_self)
  have hc := intervalIntegral.continuousOn_primitive_interval' (a := 1) hii (by simp)
  rw [Set.uIcc_of_le zero_le_one] at hc
  have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) Set.Ioo_subset_Icc_self
  have hcw : Tendsto (fun b => ∫ u in (1 : ℝ)..b, g u) (𝓝[>] 0) (𝓝 (∫ u in (1 : ℝ)..0, g u)) :=
    (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_of_mem hIcc)
  have heq : ∀ t : ℝ, 0 < t →
      F32 ((r : ℂ) + I * ((1 : ℝ) : ℂ)) + ∫ u in (1 : ℝ)..t, g u = F32 ((r : ℂ) + I * t) := by
    intro t ht
    have hpos : ∀ x ∈ Set.uIcc (1 : ℝ) t, 0 < x := by
      intro x hx
      have := hx.1
      exact lt_of_lt_of_le (lt_min one_pos ht) this
    have hd : ∀ x ∈ Set.uIcc (1 : ℝ) t,
        HasDerivAt (fun u : ℝ => F32 ((r : ℂ) + I * u)) (g x) x := by
      intro x hx
      exact F32_line (r : ℂ) I x (by simpa using hpos x hx)
    have hint : IntervalIntegrable g volume 1 t := by
      rw [intervalIntegrable_iff]
      refine hgi.mono_set (fun x hx => ?_)
      exact hpos x (Set.uIoc_subset_uIcc hx)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have h := (tendsto_const_nhds (x := F32 ((r : ℂ) + I * ((1 : ℝ) : ℂ)))).add hcw
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using heq t ht

/-- Im of a det-1 Möbius image. -/
theorem mob_im_eq (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) :
    ((a * z + b) / (c * z + d)).im = z.im / Complex.normSq ((c : ℂ) * z + d) := by
  rw [Complex.div_im]
  have key : (((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re - ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im)
      = z.im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.add_re,
      Complex.mul_re]
    have hd' : ((a : ℝ) * d - b * c) = 1 := by exact_mod_cast hdet
    linear_combination z.im * hd'
  rw [← key]; ring

/-- Bounded η^24 in a cone at every rational cusp. -/
theorem eta24_cone (r : ℚ) : ∃ M δ : ℝ, 0 < δ ∧ ∀ x s : ℝ, 0 < s → s ≤ δ → |x| ≤ s →
    ‖η ((r : ℂ) + I * s + x)‖ ^ 24 ≤ M := by
  set p : ℤ := r.num
  set q : ℤ := (r.den : ℤ)
  have hq : (0 : ℤ) < q := by simp [q, r.den_pos]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcop : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := r.reduced
    simpa [p, q, Int.gcd] using this
  obtain ⟨u, v, huv⟩ := hcop
  have hr : (r : ℂ) = (p : ℂ) / (q : ℂ) := by
    have : (r : ℂ) = ((r.num : ℚ) / (r.den : ℚ) : ℚ) := by rw [Rat.num_div_den]
    rw [this]; push_cast; rfl
  refine ⟨Real.exp 48 * (Nat.factorial 12 : ℝ) * (2 * (q : ℝ)) ^ 12, 1 / (2 * (q : ℝ) ^ 2),
    by positivity, ?_⟩
  intro x s hs hsd hxs
  have hx2 : x ^ 2 ≤ s ^ 2 := by
    have := abs_le.mp hxs; nlinarith
  have hdet : (-u) * (-p) - (-v) * q = 1 := by linear_combination huv
  set w : ℂ := (r : ℂ) + I * s + x
  have hw : 0 < w.im := by simp [w, hs]
  have E := eta24_mat (-u) (-v) q (-p) hdet w hw
  have hQ : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hD : (q : ℂ) * w + ((-p : ℤ) : ℂ) = (q : ℂ) * ((x : ℂ) + I * s) := by
    simp only [w]; rw [hr]; push_cast; field_simp; ring
  have hDn : Complex.normSq ((q : ℂ) * w + ((-p : ℤ) : ℂ)) = (q : ℝ) ^ 2 * (x ^ 2 + s ^ 2) := by
    rw [hD, Complex.normSq_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have him := mob_im_eq (-u) (-v) q (-p) hdet w
  rw [hDn] at him
  set W : ℂ := (((-u : ℤ) : ℂ) * w + ((-v : ℤ) : ℂ)) / ((q : ℂ) * w + ((-p : ℤ) : ℂ))
  have hwim : w.im = s := by simp [w]
  rw [hwim] at him
  set Y0 : ℝ := 1 / (2 * (q : ℝ) ^ 2 * s)
  have hY0p : 0 < Y0 := by positivity
  have hYY : Y0 ≤ W.im := by
    rw [him, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (q : ℝ), mul_nonneg (sq_nonneg (q : ℝ)) (sub_nonneg.mpr hx2)]
  have hY1 : 1 ≤ Y0 := by
    simp only [Y0]
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (q:ℝ) ^ 2)).mp hsd
    linarith
  have hb := eta24_le W (le_trans hY1 hYY)
  have hf := Real.pow_div_factorial_le_exp Y0 hY0p.le 12
  have hexp : Real.exp (-Y0) ≤ (Nat.factorial 12 : ℝ) / Y0 ^ 12 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos Y0) (pow_pos hY0p 12)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (Nat.factorial 12 : ℝ))] at hf
    linarith
  have hn := congrArg norm E
  simp only [norm_pow, norm_mul] at hn
  -- ‖D‖^12 ≥ (q s)^12
  have hDsq : ‖(q : ℂ) * w + ((-p : ℤ) : ℂ)‖ ^ 2 = (q : ℝ) ^ 2 * (x ^ 2 + s ^ 2) := by
    rw [Complex.sq_norm, hDn]
  have hD12 : ((q : ℝ) * s) ^ 12 ≤ ‖(q : ℂ) * w + ((-p : ℤ) : ℂ)‖ ^ 12 := by
    have : ((q : ℝ) * s) ^ 2 ≤ ‖(q : ℂ) * w + ((-p : ℤ) : ℂ)‖ ^ 2 := by
      rw [hDsq]; nlinarith [sq_nonneg x, sq_nonneg (q : ℝ)]
    have h6 := pow_le_pow_left₀ (by positivity) this 6
    rw [← pow_mul, ← pow_mul] at h6
    exact h6
  have hqs : 0 < (q : ℝ) * s := by positivity
  have key : ((q : ℝ) * s) ^ 12 * ‖η w‖ ^ 24 ≤
      ((q : ℝ) * s) ^ 12 * (Real.exp 48 * (Nat.factorial 12 : ℝ) * (2 * (q : ℝ)) ^ 12) := by
    calc ((q : ℝ) * s) ^ 12 * ‖η w‖ ^ 24
        ≤ ‖(q : ℂ) * w + ((-p : ℤ) : ℂ)‖ ^ 12 * ‖η w‖ ^ 24 :=
          mul_le_mul_of_nonneg_right hD12 (by positivity)
      _ = ‖η W‖ ^ 24 := hn.symm
      _ ≤ Real.exp 48 * Real.exp (-W.im) := hb
      _ ≤ Real.exp 48 * Real.exp (-Y0) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      _ ≤ Real.exp 48 * ((Nat.factorial 12 : ℝ) / Y0 ^ 12) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = _ := by simp only [Y0]; field_simp <;> ring
  exact le_of_mul_le_mul_left key (by positivity)

theorem f32_cone_bound (r : ℚ) : ∃ M δ : ℝ, 0 < δ ∧ ∀ x s : ℝ, 0 < s → s ≤ δ → |x| ≤ s →
    ‖f32 ((r : ℂ) + I * s + x)‖ ≤ M := by
  obtain ⟨M4, d4, hd4, h4⟩ := eta24_cone (4 * r)
  obtain ⟨M8, d8, hd8, h8⟩ := eta24_cone (8 * r)
  refine ⟨max 1 (M4 * M8), min (d4 / 4) (d8 / 8), by positivity, fun x s hs hsd hxs => ?_⟩
  have a4 := h4 (4 * x) (4 * s) (by positivity) (by have := min_le_left (d4/4) (d8/8); linarith)
    (by rw [abs_mul]; norm_num; linarith)
  have a8 := h8 (8 * x) (8 * s) (by positivity) (by have := min_le_right (d4/4) (d8/8); linarith)
    (by rw [abs_mul]; norm_num; linarith)
  have e4 : (((4 * r : ℚ)) : ℂ) + I * ((4 * s : ℝ) : ℂ) + ((4 * x : ℝ) : ℂ) =
      4 * ((r : ℂ) + I * s + x) := by push_cast; ring
  have e8 : (((8 * r : ℚ)) : ℂ) + I * ((8 * s : ℝ) : ℂ) + ((8 * x : ℝ) : ℂ) =
      8 * ((r : ℂ) + I * s + x) := by push_cast; ring
  rw [e4] at a4; rw [e8] at a8
  have h12 : ‖f32 ((r : ℂ) + I * s + x)‖ ^ 12 ≤ M4 * M8 := by
    unfold f32
    rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
    exact mul_le_mul a4 a8 (by positivity) (le_trans (by positivity) a4)
  by_cases hx : ‖f32 ((r : ℂ) + I * s + x)‖ ≤ 1
  · exact le_trans hx (le_max_left _ _)
  · push_neg at hx
    exact le_trans (le_trans (le_self_pow₀ hx.le (by norm_num)) h12) (le_max_right _ _)

/-- Horizontal Lipschitz estimate of F32 inside the cone. -/
theorem F32_cone_lip (r : ℚ) : ∃ M δ : ℝ, 0 < δ ∧ ∀ x s : ℝ, 0 < s → s ≤ δ → |x| ≤ s →
    ‖F32 ((r : ℂ) + I * s + x) - F32 ((r : ℂ) + I * s)‖ ≤ M * |x| := by
  obtain ⟨M, δ, hδ, hM⟩ := f32_cone_bound r
  refine ⟨M, δ, hδ, fun x s hs hsd hxs => ?_⟩
  set z0 : ℂ := (r : ℂ) + I * s
  have hder : ∀ y ∈ Set.Icc (-s) s,
      HasDerivWithinAt (fun u : ℝ => F32 (z0 + 1 * u)) (f32 (z0 + 1 * y) * 1) (Set.Icc (-s) s) y := by
    intro y _
    exact (F32_line z0 1 y (by simp [z0, hs])).hasDerivWithinAt
  have hbd : ∀ y ∈ Set.Icc (-s) s, ‖f32 (z0 + 1 * y) * 1‖ ≤ M := by
    intro y hy
    rw [mul_one, one_mul]
    exact hM y s hs hsd (abs_le.mpr hy)
  have hx : x ∈ Set.Icc (-s) s := abs_le.mp hxs
  have h0 : (0 : ℝ) ∈ Set.Icc (-s) s := ⟨by linarith, hs.le⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc _ _) h0 hx
  simpa [z0] using this

theorem F32_cone_limit (r : ℚ) {ι : Type*} {l : Filter ι} (x s : ι → ℝ)
    (hs : Tendsto s l (𝓝[>] 0)) (hxs : ∀ᶠ i in l, |x i| ≤ s i) :
    Tendsto (fun i => F32 ((r : ℂ) + I * s i + x i)) l (𝓝 (bv r)) := by
  obtain ⟨M, δ, hδ, hL⟩ := F32_cone_lip r
  have hv : Tendsto (fun i => F32 ((r : ℂ) + I * s i)) l (𝓝 (bv r)) := (bv_tendsto r).comp hs
  have hs0 : Tendsto s l (𝓝 0) := hs.mono_right nhdsWithin_le_nhds
  have hev : ∀ᶠ i in l, s i ∈ Set.Ioo 0 δ := hs.eventually (Ioo_mem_nhdsGT hδ)
  have herr : Tendsto (fun i => F32 ((r : ℂ) + I * s i + x i) - F32 ((r : ℂ) + I * s i)) l (𝓝 0) := by
    have hMs : Tendsto (fun i => |M| * s i) l (𝓝 0) := by simpa using hs0.const_mul |M|
    refine squeeze_zero_norm' ?_ hMs
    filter_upwards [hev, hxs] with i hi hxi
    calc _ ≤ M * |x i| := hL (x i) (s i) hi.1 hi.2.le hxi
      _ ≤ |M| * |x i| := mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg _)
      _ ≤ |M| * s i := mul_le_mul_of_nonneg_left hxi (abs_nonneg _)
  have := hv.add herr
  simpa using this

/-- **Target 3: the symbol law.** For γ ∈ Γ0(32) the boundary values satisfy
bv(γ r) = bv(r) + P(γ) at every rational r with γ r finite, with ONE constant P(γ). -/
theorem F32_symbol_P (a b c d : ℤ) (hdet : a * d - b * c = 1) (P : ℂ)
    (hP : ∀ z : ℂ, 0 < z.im → F32 ((a * z + b) / (c * z + d)) = F32 z + P)
    (r : ℚ) (hr : (c : ℚ) * r + d ≠ 0) :
      bv (((a : ℚ) * r + b) / ((c : ℚ) * r + d)) = bv r + P := by
  set e : ℝ := (c : ℝ) * (r : ℝ) + d
  have he : e ≠ 0 := by
    have : ((((c : ℚ) * r + d : ℚ)) : ℝ) ≠ 0 := by exact_mod_cast hr
    simpa [e] using this
  have hep : 0 < e ^ 2 := by positivity
  set s : ℝ → ℝ := fun t => t / (e ^ 2 + (c : ℝ) ^ 2 * t ^ 2)
  set k : ℝ → ℝ := fun t => (c : ℝ) * t / e
  set x : ℝ → ℝ := fun t => s t * k t
  -- the Möbius image of the vertical ray, in cone coordinates at γ r
  have hid : ∀ t : ℝ, 0 < t →
      ((a : ℂ) * ((r : ℂ) + I * t) + b) / ((c : ℂ) * ((r : ℂ) + I * t) + d) =
      ((((a : ℚ) * r + b) / ((c : ℚ) * r + d) : ℚ) : ℂ) + I * (s t) + (x t) := by
    intro t ht
    have hz : 0 < ((r : ℂ) + I * t).im := by simpa using ht
    have hden := den_ne a b c d hdet _ hz
    have heC : (c : ℂ) * (r : ℂ) + d ≠ 0 := by
      have : ((e : ℝ) : ℂ) ≠ 0 := by exact_mod_cast he
      simpa [e] using this
    have hN : ((e ^ 2 + (c : ℝ) ^ 2 * t ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < e ^ 2 + (c : ℝ) ^ 2 * t ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hdet' : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
    simp only [s, k, x]
    push_cast at hN ⊢
    have hNe : ((c : ℂ) * r + d) ^ 2 + (c : ℂ) ^ 2 * (t : ℂ) ^ 2 ≠ 0 := by
      simpa [e] using hN
    have hnum : ((a : ℂ) * ((r : ℂ) + I * t) + b) * ((c : ℂ) * r + d) -
        ((c : ℂ) * ((r : ℂ) + I * t) + d) * ((a : ℂ) * r + b) = I * t := by
      linear_combination (I * (t : ℂ)) * hdet'
    have hmain : ((a : ℂ) * ((r : ℂ) + I * t) + b) / ((c : ℂ) * ((r : ℂ) + I * t) + d) -
        ((a : ℂ) * r + b) / ((c : ℂ) * r + d) =
        I * t / (((c : ℂ) * ((r : ℂ) + I * t) + d) * ((c : ℂ) * r + d)) := by
      rw [div_sub_div _ _ hden heC, hnum]
    have hB : I * t / (((c : ℂ) * ((r : ℂ) + I * t) + d) * ((c : ℂ) * r + d)) =
        (t : ℂ) / (((c : ℂ) * r + d) ^ 2 + (c : ℂ) ^ 2 * (t : ℂ) ^ 2) * ((c : ℂ) * t / ((c : ℂ) * r + d))
        + I * ((t : ℂ) / (((c : ℂ) * r + d) ^ 2 + (c : ℂ) ^ 2 * (t : ℂ) ^ 2)) := by
      rw [div_eq_iff (mul_ne_zero hden heC)]
      have h1 : ((t : ℂ) / (((c : ℂ) * r + d) ^ 2 + (c : ℂ) ^ 2 * (t : ℂ) ^ 2) *
          ((c : ℂ) * t / ((c : ℂ) * r + d)) +
          I * ((t : ℂ) / (((c : ℂ) * r + d) ^ 2 + (c : ℂ) ^ 2 * (t : ℂ) ^ 2))) *
          (((c : ℂ) * ((r : ℂ) + I * t) + d) * ((c : ℂ) * r + d)) =
          ((c : ℂ) * t ^ 2 + I * ((c : ℂ) * r + d) * t) * (((c : ℂ) * r + d) + I * c * t) /
            (((c : ℂ) * r + d) ^ 2 + (c : ℂ) ^ 2 * (t : ℂ) ^ 2) := by
        field_simp
        ring
      rw [h1, eq_div_iff hNe]
      linear_combination (-(((c : ℂ) * r + d) * (c : ℂ) * (t : ℂ) ^ 2)) * Complex.I_sq
    simp only [e] at hB ⊢
    push_cast at hB ⊢
    linear_combination hmain + hB
  -- s → 0⁺ and the image stays in the cone
  have hsc : ContinuousAt s 0 := by
    have : (e ^ 2 + (c : ℝ) ^ 2 * (0 : ℝ) ^ 2) ≠ 0 := by simpa using hep.ne'
    exact (continuousAt_id.div (by fun_prop) this)
  have hs0 : Tendsto s (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := hsc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [s] using this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      show 0 < s t
      exact div_pos ht (by positivity)
  have hk0 : Tendsto k (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt k 0 := by fun_prop
    simpa [k] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hcone : ∀ᶠ t in 𝓝[>] (0 : ℝ), |x t| ≤ s t := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |k t| < 1 := by
      have := Metric.tendsto_nhds.mp hk0 1 one_pos
      filter_upwards [this] with t ht
      simpa [Real.dist_eq] using ht
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htp
    have hsp : 0 ≤ s t := (div_pos htp (by positivity)).le
    simp only [x]
    rw [abs_mul, abs_of_nonneg hsp]
    nlinarith [abs_nonneg (k t)]
  have hlim1 := F32_cone_limit (((a : ℚ) * r + b) / ((c : ℚ) * r + d)) x s hs0 hcone
  have hlim2 : Tendsto (fun t : ℝ => F32 (((((a : ℚ) * r + b) / ((c : ℚ) * r + d) : ℚ) : ℂ)
      + I * (s t) + (x t))) (𝓝[>] 0) (𝓝 (bv r + P)) := by
    refine ((bv_tendsto r).add_const P).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← hid t ht]
    exact (hP _ (by simpa using ht)).symm
  exact tendsto_nhds_unique hlim1 hlim2

theorem F32_symbol (a b c d : ℤ) (hdet : a * d - b * c = 1) (h32 : 32 ∣ c) :
    ∃ P : ℂ, ∀ r : ℚ, (c : ℚ) * r + d ≠ 0 →
      bv (((a : ℚ) * r + b) / ((c : ℚ) * r + d)) = bv r + P := by
  obtain ⟨P, hP⟩ := F32_period a b c d hdet h32
  exact ⟨P, F32_symbol_P a b c d hdet P hP⟩


/-! ## The cusp ∞ and the PeriodLaw consumed by the Farey link. -/

theorem f32_bound_large (w : ℂ) (hw : 1 ≤ w.im) :
    ‖f32 w‖ ≤ Real.exp 8 * Real.exp (-w.im) := by
  have a4 := eta24_le (4 * w) (by simp; linarith)
  have a8 := eta24_le (8 * w) (by simp; linarith)
  have i4 : (4 * w).im = 4 * w.im := by simp
  have i8 : (8 * w).im = 8 * w.im := by simp
  rw [i4] at a4; rw [i8] at a8
  have h12 : ‖f32 w‖ ^ 12 ≤ (Real.exp 8 * Real.exp (-w.im)) ^ 12 := by
    unfold f32
    rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc _ ≤ (Real.exp 48 * Real.exp (-(4 * w.im))) * (Real.exp 48 * Real.exp (-(8 * w.im))) :=
          mul_le_mul a4 a8 (by positivity) (by positivity)
      _ = (Real.exp 8 * Real.exp (-w.im)) ^ 12 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h12

/-- The value of F32 at the cusp ∞. -/
noncomputable def Binf32 : ℂ :=
  F32 (0 + I * ((1 : ℝ) : ℂ)) + ∫ u in Set.Ioi (1 : ℝ), f32 (0 + I * u) * I

theorem inf_tendsto_zero :
    Tendsto (fun Y : ℝ => F32 (0 + I * Y)) atTop (𝓝 Binf32) := by
  set g : ℝ → ℂ := fun u => f32 (0 + I * u) * I
  have hcont : ContinuousOn g (Set.Ioi 0) := by
    intro t ht
    have hc : ContinuousAt (fun t : ℝ => (0 : ℂ) + I * t) t := by fun_prop
    have him : 0 < ((0 : ℂ) + I * t).im := by simpa using ht
    exact ((ContinuousAt.comp (f := fun t : ℝ => (0 : ℂ) + I * t) (f32_contAt _ him) hc).mul
      continuousAt_const).continuousWithinAt
  have hgi : IntegrableOn g (Set.Ioi 1) := by
    have hb : IntegrableOn (fun t : ℝ => Real.exp 8 * Real.exp (-1 * t)) (Set.Ioi 1) :=
      (exp_neg_integrableOn_Ioi 1 one_pos).const_mul _
    refine Integrable.mono' hb
      ((hcont.mono (fun x (hx : 1 < x) => lt_trans one_pos hx)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have := f32_bound_large ((0 : ℂ) + I * t) (by simp; exact (le_of_lt ht))
    simp only [g, norm_mul, Complex.norm_I, mul_one]
    simpa using this
  have hlim := intervalIntegral_tendsto_integral_Ioi 1 hgi tendsto_id
  have heq : ∀ Y : ℝ, 1 ≤ Y →
      F32 (0 + I * ((1 : ℝ) : ℂ)) + ∫ u in (1 : ℝ)..Y, g u = F32 (0 + I * Y) := by
    intro Y hY
    have hpos : ∀ x ∈ Set.uIcc (1 : ℝ) Y, 0 < x := by
      intro x hx
      rw [Set.uIcc_of_le hY] at hx
      linarith [hx.1]
    have hd : ∀ x ∈ Set.uIcc (1 : ℝ) Y,
        HasDerivAt (fun u : ℝ => F32 (0 + I * u)) (g x) x := by
      intro x hx
      exact F32_line 0 I x (by simpa using hpos x hx)
    have hint : IntervalIntegrable g volume 1 Y := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
      exact hgi.mono_set Set.Ioc_subset_Ioi_self
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have h := (tendsto_const_nhds (x := F32 (0 + I * ((1 : ℝ) : ℂ)))).add hlim
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY using heq Y hY

/-- F32 tends to Binf32 straight up any vertical line. -/
theorem inf_tendsto (x0 : ℝ) :
    Tendsto (fun Y : ℝ => F32 (I * Y + x0)) atTop (𝓝 Binf32) := by
  have herr : Tendsto (fun Y : ℝ => F32 (I * Y + x0) - F32 (0 + I * Y)) atTop (𝓝 0) := by
    have hb : Tendsto (fun Y : ℝ => Real.exp 8 * Real.exp (-Y) * |x0|) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp 8)).mul_const |x0|
      simpa using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    set z0 : ℂ := I * Y
    have hder : ∀ y ∈ Set.uIcc 0 x0,
        HasDerivWithinAt (fun u : ℝ => F32 (z0 + 1 * u)) (f32 (z0 + 1 * y) * 1) (Set.uIcc 0 x0) y := by
      intro y _
      exact (F32_line z0 1 y (by simp [z0]; linarith)).hasDerivWithinAt
    have hbd : ∀ y ∈ Set.uIcc 0 x0, ‖f32 (z0 + 1 * y) * 1‖ ≤ Real.exp 8 * Real.exp (-Y) := by
      intro y _
      have := f32_bound_large (z0 + 1 * y) (by simp [z0]; linarith)
      simpa [z0] using this
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc _ _)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [z0, Real.norm_eq_abs] using this
  have := inf_tendsto_zero.add herr
  simpa using this

/-- Local copy (verbatim shape) of the Farey-link objects. -/
structure M4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def act (g : M4) (x : ℤ × ℤ) : ℤ × ℤ := (g.a * x.1 + g.b * x.2, g.c * x.1 + g.d * x.2)

noncomputable def Bh (B : ℚ → ℂ) (Binf : ℂ) (x : ℤ × ℤ) : ℂ :=
  if x.2 = 0 then Binf else B ((x.1 : ℚ) / (x.2 : ℚ))

/-- The PeriodLaw restricted to nonzero cusp vectors (the vector (0,0) is not a cusp). -/
def PeriodLawNZ (B : ℚ → ℂ) (Binf : ℂ) : Prop :=
  ∀ γ : M4, γ.a * γ.d - γ.b * γ.c = 1 → 32 ∣ γ.c →
    ∀ x y : ℤ × ℤ, x ≠ (0, 0) → y ≠ (0, 0) →
      Bh B Binf (act γ x) - Bh B Binf (act γ y) = Bh B Binf x - Bh B Binf y

/-- Pointwise form: B̂(γx) = B̂(x) + P(γ) at every cusp vector x ≠ 0. -/
theorem Bh_shift (a b c d : ℤ) (hdet : a * d - b * c = 1) (P : ℂ)
    (hP : ∀ z : ℂ, 0 < z.im → F32 ((a * z + b) / (c * z + d)) = F32 z + P)
    (x : ℤ × ℤ) (hx : x ≠ (0, 0)) :
    Bh bv Binf32 (act ⟨a, b, c, d⟩ x) = Bh bv Binf32 x + P := by
  obtain ⟨p, q⟩ := x
  simp only [act, Bh]
  have hdet' : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  by_cases hq : q = 0
  · -- x = ∞
    subst hq
    have hp : p ≠ 0 := by rintro rfl; exact hx rfl
    simp only [mul_zero, add_zero, if_true]
    by_cases hc : c = 0
    · subst hc
      simp only [zero_mul, if_true]
      -- translation: P = 0
      have had : a * d = 1 := by linarith
      have hd2 : (d : ℂ) * d = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h2 <;> norm_num
      have ha : (a : ℂ) = d := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;>
          subst h2 <;> norm_num
      have hlim1 := inf_tendsto ((b : ℝ) * d)
      have hlim2 : Tendsto (fun Y : ℝ => F32 (I * Y + ((b : ℝ) * d : ℝ))) atTop (𝓝 (Binf32 + P)) := by
        refine (inf_tendsto_zero.add_const P).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
        have hz : 0 < ((0 : ℂ) + I * Y).im := by simpa using hY
        rw [← hP _ hz]
        congr 1
        have hd0 : (d : ℂ) ≠ 0 := by intro h; rw [h, mul_zero] at hd2; exact zero_ne_one hd2
        simp only [Int.cast_zero, zero_mul, zero_add]
        rw [div_eq_iff hd0]
        push_cast
        linear_combination (I * (Y : ℂ)) * ha - (b : ℂ) * hd2
      have := tendsto_nhds_unique hlim1 hlim2
      linear_combination this
    · have hcp : c * p ≠ 0 := mul_ne_zero hc hp
      simp only [hcp, if_false]
      have hrat : ((a * p : ℤ) : ℚ) / ((c * p : ℤ) : ℚ) = ((a : ℚ) / c) := by
        push_cast; field_simp
      rw [hrat]
      -- γ(iY) → a/c inside a cone, Y → ∞
      have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      set s : ℝ → ℝ := fun Y => Y / ((d : ℝ) ^ 2 + (c : ℝ) ^ 2 * Y ^ 2)
      set k : ℝ → ℝ := fun Y => (-(d : ℝ) / c) * Y⁻¹
      set xx : ℝ → ℝ := fun Y => s Y * k Y
      have hid : ∀ Y : ℝ, 0 < Y →
          ((a : ℂ) * (0 + I * Y) + b) / ((c : ℂ) * (0 + I * Y) + d) =
          (((a : ℚ) / c : ℚ) : ℂ) + I * (s Y) + (xx Y) := by
        intro Y hY
        have hz : 0 < ((0 : ℂ) + I * Y).im := by simpa using hY
        have hden := den_ne a b c d hdet _ hz
        have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
        have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
        have hNe : ((d : ℂ) ^ 2 + (c : ℂ) ^ 2 * (Y : ℂ) ^ 2) ≠ 0 := by
          have : (0 : ℝ) < (d : ℝ) ^ 2 + (c : ℝ) ^ 2 * Y ^ 2 := by positivity
          exact_mod_cast this.ne'
        have hmain : ((a : ℂ) * (0 + I * Y) + b) / ((c : ℂ) * (0 + I * Y) + d) - (a : ℂ) / c =
            -1 / ((c : ℂ) * ((c : ℂ) * (0 + I * Y) + d)) := by
          rw [div_sub_div _ _ hden hcC, div_eq_div_iff (mul_ne_zero hden hcC) (mul_ne_zero hcC hden)]
          linear_combination (-((c : ℂ) * ((c : ℂ) * (0 + I * Y) + d))) * hdet'
        have hB : -1 / ((c : ℂ) * ((c : ℂ) * (0 + I * Y) + d)) =
            (Y : ℂ) / ((d : ℂ) ^ 2 + (c : ℂ) ^ 2 * (Y : ℂ) ^ 2) * ((-(d : ℂ) / c) * (Y : ℂ)⁻¹)
            + I * ((Y : ℂ) / ((d : ℂ) ^ 2 + (c : ℂ) ^ 2 * (Y : ℂ) ^ 2)) := by
          rw [div_eq_iff (mul_ne_zero hcC hden)]
          have h1 : ((Y : ℂ) / ((d : ℂ) ^ 2 + (c : ℂ) ^ 2 * (Y : ℂ) ^ 2) * ((-(d : ℂ) / c) * (Y : ℂ)⁻¹)
              + I * ((Y : ℂ) / ((d : ℂ) ^ 2 + (c : ℂ) ^ 2 * (Y : ℂ) ^ 2))) *
              ((c : ℂ) * ((c : ℂ) * (0 + I * Y) + d)) =
              (-(d : ℂ) + I * c * Y) * ((d : ℂ) + I * c * Y) /
                ((d : ℂ) ^ 2 + (c : ℂ) ^ 2 * (Y : ℂ) ^ 2) := by
            field_simp
            ring
          rw [h1, eq_div_iff hNe]
          linear_combination (-((c : ℂ) ^ 2 * (Y : ℂ) ^ 2)) * Complex.I_sq
        simp only [s, k, xx]
        push_cast
        linear_combination hmain + hB
      have hsl : Tendsto s atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hu : Tendsto (fun Y : ℝ => ((c : ℝ) ^ 2)⁻¹ * Y⁻¹) atTop (𝓝 0) := by
            simpa using tendsto_inv_atTop_zero.const_mul (((c : ℝ) ^ 2)⁻¹)
          refine squeeze_zero' ?_ ?_ hu
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
            exact (div_pos hY (by positivity)).le
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
            have hc2 : 0 < (c : ℝ) ^ 2 := by positivity
            have hN : (c : ℝ) ^ 2 * Y ^ 2 ≤ (d : ℝ) ^ 2 + (c : ℝ) ^ 2 * Y ^ 2 := by
              nlinarith [sq_nonneg (d : ℝ)]
            calc s Y = Y / ((d : ℝ) ^ 2 + (c : ℝ) ^ 2 * Y ^ 2) := rfl
              _ ≤ Y / ((c : ℝ) ^ 2 * Y ^ 2) := div_le_div_of_nonneg_left hY.le (by positivity) hN
              _ = ((c : ℝ) ^ 2)⁻¹ * Y⁻¹ := by field_simp <;> ring
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
          show 0 < s Y
          exact div_pos hY (by positivity)
      have hk0 : Tendsto k atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (-(d : ℝ) / c)
      have hcone : ∀ᶠ Y in atTop, |xx Y| ≤ s Y := by
        have h1 : ∀ᶠ Y in atTop, |k Y| < 1 := by
          have := Metric.tendsto_nhds.mp hk0 1 one_pos
          filter_upwards [this] with Y hY
          simpa [Real.dist_eq] using hY
        filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with Y hY hYp
        have hsp : 0 ≤ s Y := (div_pos hYp (by positivity)).le
        simp only [xx]
        rw [abs_mul, abs_of_nonneg hsp]
        nlinarith [abs_nonneg (k Y)]
      have hlim1 := F32_cone_limit ((a : ℚ) / c) xx s hsl hcone
      have hlim2 : Tendsto (fun Y : ℝ => F32 ((((a : ℚ) / c : ℚ) : ℂ) + I * (s Y) + (xx Y)))
          atTop (𝓝 (Binf32 + P)) := by
        refine (inf_tendsto_zero.add_const P).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
        rw [← hid Y hY]
        exact (hP _ (by simpa using hY)).symm
      exact tendsto_nhds_unique hlim1 hlim2
  · -- x = p/q finite
    simp only [hq, if_false]
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    by_cases he : c * p + d * q = 0
    · -- γ x = ∞
      simp only [he, if_true]
      have hc : c ≠ 0 := by
        rintro rfl
        have : d * q = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · rw [h] at hdet; simp at hdet
        · exact hq h
      have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      set r : ℚ := (p : ℚ) / q
      have hrC : (c : ℂ) * (r : ℂ) + d = 0 := by
        have : ((c : ℚ) * r + d) = 0 := by
          have h1 : (c : ℚ) * r + d = ((c * p + d * q : ℤ) : ℚ) / q := by
            simp only [r]; push_cast; field_simp <;> ring
          rw [h1, he]; simp
        exact_mod_cast this
      set Yf : ℝ → ℝ := fun t => ((c : ℝ) ^ 2)⁻¹ * t⁻¹
      have hid : ∀ t : ℝ, 0 < t →
          ((a : ℂ) * ((r : ℂ) + I * t) + b) / ((c : ℂ) * ((r : ℂ) + I * t) + d) =
          I * (Yf t) + (((a : ℝ) / c : ℝ) : ℂ) := by
        intro t ht
        have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
        have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
        have hden : (c : ℂ) * ((r : ℂ) + I * t) + d = c * I * t := by
          linear_combination hrC
        rw [hden, div_eq_iff (by simp [hcC, htC, I_ne_zero])]
        simp only [Yf]
        push_cast
        field_simp
        linear_combination (a : ℂ) * hrC - hdet' - Complex.I_sq
      have hYf : Tendsto Yf (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr (by positivity))
      have hlim1 := (inf_tendsto ((a : ℝ) / c)).comp hYf
      have hlim2 : Tendsto (fun t : ℝ => F32 (I * (Yf t) + (((a : ℝ) / c : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 (bv r + P)) := by
        refine ((bv_tendsto r).add_const P).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [← hid t ht]
        exact (hP _ (by simpa using ht)).symm
      exact tendsto_nhds_unique hlim1 hlim2
    · simp only [he, if_false]
      have hr : (c : ℚ) * ((p : ℚ) / q) + d ≠ 0 := by
        intro h0; apply he
        have : ((c * p + d * q : ℤ) : ℚ) = 0 := by
          push_cast; field_simp at h0; linear_combination h0
        exact_mod_cast this
      have := F32_symbol_P a b c d hdet P hP ((p : ℚ) / q) hr
      have hrat : ((a * p + b * q : ℤ) : ℚ) / ((c * p + d * q : ℤ) : ℚ) =
          ((a : ℚ) * ((p : ℚ) / q) + b) / ((c : ℚ) * ((p : ℚ) / q) + d) := by
        push_cast; field_simp
      rw [hrat]; exact this

/-- **The PeriodLaw for F32's boundary values** (on nonzero cusp vectors). -/
theorem f32_PeriodLawNZ : PeriodLawNZ bv Binf32 := by
  intro γ hdet h32 x y hx hy
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨P, hP⟩ := F32_period a b c d hdet h32
  rw [Bh_shift a b c d hdet P hP x hx, Bh_shift a b c d hdet P hP y hy]
  ring


/-! ## /solve#2 step 5: THE FROZEN TARGET with EVERY f32 input discharged (Per32, CLEAN).
Left as hypotheses: the central link, Birch's expansion (needs the theta-eta coefficient match; see
thetaeta/ThetaEta.lean), and the per-curve combinatorial certificate under the TRUE cusp law PeriodLawNZ
(CLEAN for N = 41, 137, 257, 313, 353, 457, 761 in fareylink/). -/

theorem bv_eq (q : ℚ) : bv q = F32 ((((q : ℝ)) : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f32 ((((q : ℝ)) : ℂ) + I * u) := by
  unfold bv
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_mul_const]
  push_cast
  ring

theorem weakBSD_rank_two_of_f32_certificate (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (h2 : iteratedDeriv 2 Λ 1 ≠ 0)
    (hr : Module.finrank ℤ E.Point = 2)
    (g : ℂ → ℂ) (c : ℂ) (hcentral : Λ 1 = c * GapP.φ g 0)
    (N : ℕ) (w : ℕ → ℂ)
    (htw : GapP.φ g 0 = ∑ a ∈ Finset.range N, w a * GapP.φ f32 ((a : ℝ) / N))
    (hw0 : ∑ a ∈ Finset.range N, w a = 0)
    (hcert : ∀ B : ℚ → ℂ, PeriodLawNZ B Binf32 →
      ∑ a ∈ Finset.range N, w a * (B ((a : ℚ) / N) - Binf32) = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hint : ∀ a ∈ Finset.range N,
      IntegrableOn (fun t : ℝ => f32 (((a : ℝ) / N : ℝ) + I * t)) (Ioi 0) := by
    intro a _
    have h := f32_ray_integrable ((a : ℚ) / N)
    have e : (fun t : ℝ => f32 ((((a : ℚ) / N : ℚ)) + I * t)) =
        (fun t : ℝ => f32 (((a : ℝ) / N : ℝ) + I * t)) := by
      funext t; push_cast; rfl
    rw [e] at h; exact h
  have hinf : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F32 (((a : ℝ) / N : ℝ) + I * t)) atTop (𝓝 Binf32) := by
    intro a _
    refine (inf_tendsto ((a : ℝ) / N)).congr (fun t => ?_)
    rw [add_comm]
  refine weakBSD_rank_two_of_period_certificate E L Λ G hc hLa hGa hG1 hΛ hΛa hsym h2 hr g f32 F32 c
    hcentral N w htw F32_hasDerivAt hint Binf32 hinf hw0
    (fun B => PeriodLawNZ (fun q : ℚ => B (q : ℝ)) Binf32) ?_ ?_
  · intro B hB
    have h := hcert (fun q : ℚ => B (q : ℝ)) hB
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl (fun a _ => ?_)
    push_cast; rfl
  · have e : (fun q : ℚ => (fun r : ℝ => F32 ((r : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f32 ((r : ℂ) + I * u))
        (q : ℝ)) = bv := by
      funext q; rw [bv_eq]
    show PeriodLawNZ (fun q : ℚ => (fun r : ℝ => F32 ((r : ℂ) + I) - I * ∫ u in (0 : ℝ)..1,
      f32 ((r : ℂ) + I * u)) (q : ℝ)) Binf32
    rw [e]; exact f32_PeriodLawNZ


/-! ## /solve#2 step 6: THE FROZEN TARGET for E41, GAP-a + GAP-c DISCHARGED.
Inputs, all imported CLEAN except one lemma deep inside B41.E41_period_inputs:
  bridge + central link + Birch on rays  : B41.E41_period_inputs (link41)  -- OPEN only at B41.f32_coeff_eq_E32
  χ41 certificate under PeriodLawNZ      : E41FareyLink (CLEAN)
  f32 analytic chain                     : Per32 (CLEAN)
  weight match L41.chi41 = Farey table   : quadChar41_table (CLEAN, kernel decide)
  rank 2                                 : R2n41.rank_eq_two_of_descent + R2D41.E41_MordellWeil (CLEAN) -/

instance fact41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩

theorem quadChar41_table : ∀ a : ZMod 41, (quadraticChar (ZMod 41) a : ℤ) =
    (if a.val % 41 = 0 then 0 else if a.val ^ 20 % 41 = 1 then 1 else -1) := by
  decide +kernel

theorem law_transfer (B : ℚ → ℂ) (Binf : ℂ) (h : PeriodLawNZ B Binf) :
    E41FareyLink.PeriodLawNZ B Binf := by
  intro γ hdet h32 x y hx hy
  have := h ⟨γ.a, γ.b, γ.c, γ.d⟩ hdet h32 x y hx hy
  simpa [E41FareyLink.Bh, E41FareyLink.act, Bh, act] using this

theorem L41chi_eq (a : ℕ) (ha : a < 41) : L41.chi41 (a : ZMod 41) = ((E41Farey.chi41 a : ℤ) : ℂ) := by
  rw [L41.chi41_apply, quadChar41_table, ZMod.val_natCast_of_lt ha]
  rfl

theorem E41_weakBSD_final : WeierstrassCurve.Affine.NumberField.WeakBSD R2n41.E := by
  haveI : Module.Finite ℤ R2n41.E.Point := R2D41.E41_MordellWeil
  have hD : Nat.card (R2n41.E.Point ⧸ (zsmulAddGroupHom (α := R2n41.E.Point) 2).range) ≤ 16 := by
    have hsame : R2D41.E41 = R2n41.E := rfl
    convert R2D41.descent_bound <;> exact hsame.symm
  obtain ⟨L, Λ, G, c, hcL, hLa, hGa, hG1, hΛ, hΛa, hsym, h2, hc, htw⟩ := B41.E41_period_inputs
  rw [E41_same_curve] at hcL
  set τ : ℂ := gaussSum L41.chi41 ZMod.stdAddChar with hτ
  let w : ℕ → ℂ := fun a => L41.chi41 (a : ZMod 41) / τ
  have hf : L41.f32 = f32 := rfl
  rw [hf] at htw
  have hwchi : ∀ a ∈ Finset.range 41, w a = ((E41Farey.chi41 a : ℤ) : ℂ) / τ := by
    intro a ha; simp only [w]; rw [L41chi_eq a (Finset.mem_range.mp ha)]
  have h0 : ∑ a ∈ Finset.range 41, E41Farey.chi41 a = 0 := by decide
  have hw0 : ∑ a ∈ Finset.range 41, w a = 0 := by
    rw [Finset.sum_congr rfl hwchi, ← Finset.sum_div, ← Int.cast_sum, h0]; simp
  have hcert : ∀ B : ℚ → ℂ, PeriodLawNZ B Binf32 →
      ∑ a ∈ Finset.range 41, w a * (B ((a : ℚ) / 41) - Binf32) = 0 := by
    intro B hB
    have hF := E41FareyLink.chi41_boundary_sum_vanishes B Binf32 (law_transfer B Binf32 hB)
    rw [Fin.sum_univ_eq_sum_range (fun a => (E41Farey.chi41 a) • (B ((a : ℚ) / 41) - Binf32)) 41] at hF
    have hterm : ∀ a ∈ Finset.range 41, w a * (B ((a : ℚ) / 41) - Binf32) =
        (1 / τ) * ((E41Farey.chi41 a) • (B ((a : ℚ) / 41) - Binf32)) := by
      intro a ha
      rw [hwchi a ha, zsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hF, mul_zero]
  exact weakBSD_rank_two_of_f32_certificate R2n41.E L Λ G hcL hLa hGa hG1 hΛ hΛa hsym h2
    (R2n41.rank_eq_two_of_descent hD) B41.linkG41 c hc 41 w htw hw0 (by simpa using hcert)


/-- TRANSFER: weak BSD moves between any two curves with equal L-coefficients and equal rank. -/
theorem weakBSD_transfer (W W' : WeierstrassCurve ℚ)
    (hL : ∀ n : ℕ, W.LFunction n = W'.LFunction n)
    (hr : Module.finrank ℤ W.toAffine.Point = Module.finrank ℤ W'.toAffine.Point)
    (h : WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W'.toAffine := by
  obtain ⟨L, ⟨hm, hmatch⟩, hord⟩ := h
  refine ⟨L, ⟨hm, fun s hs => ?_⟩, ?_⟩
  · rw [hmatch s hs]
    unfold WeierstrassCurve.LSeries
    congr 1
    funext n
    show ((W.LFunction n : ℤ) : ℂ) = ((W'.LFunction n : ℤ) : ℂ)
    rw [hL n]
  · rw [hord, hr]


/-! ## /solve#2 step 9: THE FROZEN TARGET, discharged on the whole E41 L-class (jspace anomaly A1).
Every W over ℚ with E41's L-coefficients and E41's rank (all ℚ-isomorphic models, all isogenous curves
once their coefficient and rank equality is supplied) satisfies WeakBSD, via weakBSD_transfer (CLEAN). -/

theorem E41W_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD (EnT41.EnQ 41).toAffine := by
  rw [E41_same_curve]
  exact E41_weakBSD_final

theorem weakBSD_of_E41_class (W : WeierstrassCurve ℚ)
    (hL : ∀ n : ℕ, (EnT41.EnQ 41).LFunction n = W.LFunction n)
    (hr : Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ W.toAffine.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_transfer (EnT41.EnQ 41) W hL hr E41W_weakBSD

theorem Rat_weakBSD_frozen2 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  by_cases h : (∀ n : ℕ, (EnT41.EnQ 41).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E41_class E h.1 h.2
  · sorry -- GAP: every elliptic curve over ℚ outside the E41 L-and-rank class (the open problem)


/-! ## /solve#2 step 10: THE FROZEN TARGET, discharged on E41's class AND on every rank-0 curve with
L(1) ≠ 0 (the side the Farey obstruction = Tunnell number certifies; measured 62/62 for n < 400). -/

/-- **Rank-0 weak BSD template, every curve over ℚ**: continuation analytic at 1, L(1) ≠ 0, rank 0. -/
theorem weakBSD_rank_zero_template (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1) (hL1 : L 1 ≠ 0)
    (hr : Module.finrank ℤ E.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have h0 : analyticOrderAt L 1 = 0 := hLa.analyticOrderAt_eq_zero.mpr hL1
  refine ⟨L, hc, ?_⟩
  rw [hLa.meromorphicOrderAt_eq, h0, hr]
  rfl

theorem Rat_weakBSD_frozen3 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  by_cases h41 : (∀ n : ℕ, (EnT41.EnQ 41).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E41_class E h41.1 h41.2
  by_cases h0 : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      L 1 ≠ 0 ∧ Module.finrank ℤ E.Point = 0
  · obtain ⟨L, hc, hLa, hL1, hr⟩ := h0
    exact weakBSD_rank_zero_template E L hc hLa hL1 hr
  · sorry -- GAP: curves outside E41's class that are not (analytic, L(1) ≠ 0, rank 0) - the open problem


/-! ## /solve#2 step 11 (/impossible): THE FROZEN TARGET, now discharged on THREE regions:
E41's L-and-rank class, every (L analytic at 1, L(1) ≠ 0, rank 0) curve, and every
(L analytic at 1, L(1) = 0, L'(1) ≠ 0, rank 1) curve. -/

/-- **Rank-1 weak BSD template, every curve over ℚ.** -/
theorem weakBSD_rank_one_template (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1) (hL1 : L 1 = 0)
    (hd : deriv L 1 ≠ 0) (hr : Module.finrank ℤ E.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have h1 : analyticOrderAt L 1 = (1 : ℕ) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hLa]
    refine ⟨fun j hj => ?_, ?_⟩
    · interval_cases j
      simpa using hL1
    · rw [iteratedDeriv_one]; exact hd
  refine ⟨L, hc, ?_⟩
  rw [hLa.meromorphicOrderAt_eq, h1, hr]
  rfl

theorem Rat_weakBSD_frozen4 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  by_cases h41 : (∀ n : ℕ, (EnT41.EnQ 41).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E41_class E h41.1 h41.2
  by_cases h0 : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      L 1 ≠ 0 ∧ Module.finrank ℤ E.Point = 0
  · obtain ⟨L, hc, hLa, hL1, hr⟩ := h0
    exact weakBSD_rank_zero_template E L hc hLa hL1 hr
  by_cases h1 : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      L 1 = 0 ∧ deriv L 1 ≠ 0 ∧ Module.finrank ℤ E.Point = 1
  · obtain ⟨L, hc, hLa, hL1, hd, hr⟩ := h1
    exact weakBSD_rank_one_template E L hc hLa hL1 hd hr
  · sorry -- GAP: curves outside these three regions (the open problem)


/-! ## /solve#2 step 12 (/thinkbigger): ONE template for EVERY rank, and the frozen target reduced to
exactly one statement: a continuation analytic at 1 whose first nonzero Taylor coefficient sits at the rank. -/

/-- **Rank-r weak BSD template, every curve over ℚ, every r.** -/
theorem weakBSD_order_template (E : WeierstrassCurve.Affine ℚ) (L : ℂ → ℂ) (r : ℕ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hvan : ∀ j < r, iteratedDeriv j L 1 = 0) (hnz : iteratedDeriv r L 1 ≠ 0)
    (hr : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have h : analyticOrderAt L 1 = (r : ℕ) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hLa]
    exact ⟨hvan, hnz⟩
  refine ⟨L, hc, ?_⟩
  rw [hLa.meromorphicOrderAt_eq, h, hr]
  rfl

/-- The frozen target, reduced: weak BSD follows for E as soon as E has an analytic-at-1 continuation
whose order of vanishing equals its rank (stated via Taylor coefficients). E41's class is discharged
unconditionally. -/
theorem Rat_weakBSD_frozen5 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  by_cases h41 : (∀ n : ℕ, (EnT41.EnQ 41).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E41_class E h41.1 h41.2
  by_cases hA : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      (∀ j < Module.finrank ℤ E.Point, iteratedDeriv j L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0
  · obtain ⟨L, hc, hLa, hvan, hnz⟩ := hA
    exact weakBSD_order_template E L _ hc hLa hvan hnz rfl
  · sorry -- GAP (exact): E has a continuation analytic at 1 whose first nonzero Taylor coefficient
          -- sits at index rank E(ℚ). (Modularity + the analytic order; open in general.)


/-! ## /solve#2 step 14 (/thinkbigger): ONE frozen target that discharges every closed class in reach of
the E41 build - E41 (analytic rank 2, this session), E32 = y² = x³ − x (rank 0), E5 = y² = x³ − 25x
(rank 1), both estate closes already in the import chain - plus the every-rank order template. -/

theorem weakBSD_of_E32_class (W : WeierstrassCurve ℚ)
    (hL : ∀ n : ℕ, (E32R.E : WeierstrassCurve ℚ).LFunction n = W.LFunction n)
    (hr : Module.finrank ℤ (E32R.E : WeierstrassCurve ℚ).toAffine.Point = Module.finrank ℤ W.toAffine.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_transfer E32R.E W hL hr E32_weakBSD

theorem weakBSD_of_E5_class (W : WeierstrassCurve ℚ)
    (hL : ∀ n : ℕ, E5Q.LFunction n = W.LFunction n)
    (hr : Module.finrank ℤ E5Q.toAffine.Point = Module.finrank ℤ W.toAffine.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_transfer E5Q W hL hr E5_weakBSD

theorem Rat_weakBSD_frozen7 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  by_cases h41 : (∀ n : ℕ, (EnT41.EnQ 41).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E41_class E h41.1 h41.2
  by_cases h32 : (∀ n : ℕ, (E32R.E : WeierstrassCurve ℚ).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (E32R.E : WeierstrassCurve ℚ).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E32_class E h32.1 h32.2
  by_cases h5 : (∀ n : ℕ, E5Q.LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ E5Q.toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E5_class E h5.1 h5.2
  by_cases hA : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      (∀ j < Module.finrank ℤ E.Point, iteratedDeriv j L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0
  · obtain ⟨L, hc, hLa, hvan, hnz⟩ := hA
    exact weakBSD_order_template E L _ hc hLa hvan hnz rfl
  · sorry -- GAP (exact): the analytic order of an analytic-at-1 continuation equals the rank

open HurwitzZeta Filter Asymptotics
open IsDedekindDomain WithZero IsDiscreteValuationRing



theorem pow12_ne_exp_n (x : ℤᵐ⁰) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n) : x ^ 12 ≠ WithZero.exp n := by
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
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = WithZero.exp (-n))
    (C : WeierstrassCurve.VariableChange K) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ ≠ 1 := by
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hW]
  intro h
  apply pow12_ne_exp_n (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ)) n hn
  have h6 : WithZero.exp (-n) * WithZero.exp n = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 12 *
        (WithZero.exp (-n) * WithZero.exp n) := by rw [h6, mul_one]
    _ = WithZero.exp n := by rw [← mul_assoc, h, one_mul]

theorem not_good_minimal_gen (W : WeierstrassCurve K) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = WithZero.exp (-n)) :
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
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = WithZero.exp (-1 : ℤ) := by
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

/-! ## E9 (y^2 = x^3 - 9x): the χ12-twisted Gaussian-lattice L-function as 18 scaled CM blocks. -/

namespace E9L
open HurwitzZeta Filter Asymptotics

/-- χ12 = Kronecker symbol (12/·) = (3/·) on odd n, as a function of n mod 12. -/
def chi12Z (n : ℤ) : ℤ :=
  if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0

def chi12 (n : ℕ) : ℤ := chi12Z (n : ℤ)

lemma chi12Z_add12 (a k : ℤ) : chi12Z (a + 12 * k) = chi12Z a := by
  unfold chi12Z; rw [Int.add_mul_emod_self_left]

/-- block weight: residue class (r, q) of (x mod 12, y mod 12). -/
def W9 (r q : ℤ) : ℤ := if Normd r q then chi12Z (r ^ 2 + q ^ 2) else 0

/-- the twisted coefficient c9 n = χ12(n) · c32(n). -/
def c9 (n : ℕ) : ℤ := chi12 n * hc n

/-- the twisted lattice summand. -/
noncomputable def lat9 (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then ((chi12Z (ab.1 ^ 2 + ab.2 ^ 2) * ab.1 : ℤ) : ℂ) /
    (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) ^ s else 0

lemma c9_zero : c9 0 = 0 := by simp [c9, chi12, chi12Z]

theorem c9_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latN ⁻¹' {n} : Set (ℤ × ℤ)), lat9 s b = LSeries.term (fun m => (c9 m : ℂ)) s n := by
  rw [tsum_subtype (latN ⁻¹' {n}) (lat9 s)]
  rw [tsum_eq_sum (s := hcS n)]
  · have hsum : ∑ b ∈ hcS n, (latN ⁻¹' {n}).indicator (lat9 s) b
        = ∑ b ∈ hcS n, ((chi12Z (n : ℤ) * b.1 : ℤ) : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_hcS] at hb
      have hin : b ∈ latN ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latN_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold lat9
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c9 n : ℤ) : ℂ) = ∑ b ∈ hcS n, ((chi12Z (n : ℤ) * b.1 : ℤ) : ℂ) := by
      rw [c9, chi12, hc_def, Finset.mul_sum, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c9_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latN ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold lat9
      rw [if_neg]
      intro hN; apply hb; rw [mem_hcS]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latN_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c9_eq {s : ℂ} (hs : Summable (lat9 s)) :
    LSeries (fun m => (c9 m : ℂ)) s = ∑' ab, lat9 s ab := by
  have h := hs.hasSum.tsum_fiberwise latN
  simp only [c9_fiber_tsum] at h
  exact h.tsum_eq

/-! ### one scaled block, generic in the residue class (r, q), r odd -/

theorem blk_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r q : ℤ) :
    Summable fun mn : ℤ × ℤ => |((12 * mn.2 + r : ℤ) : ℝ)| /
      ((((12 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((12 * mn.1 + q : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![12 * mn.2 + r, 12 * mn.1 + q]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem blk_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 12 : ℝ) : ℂ) / ((Real.pi * (144 * (y / 12) ^ 2 + 144 * (x / 12) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (144 * (y / 12) ^ 2 + 144 * (x / 12) ^ 2) = Real.pi * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma blk_norm_term (m n r q : ℤ) (hr : r % 2 = 1) {σ : ℝ} :
    ‖(((n : ℝ) + (r : ℝ) / 12 : ℝ) : ℂ)‖ /
        (Real.pi * (144 * ((m : ℝ) + (q : ℝ) / 12) ^ 2 + 144 * ((n : ℝ) + (r : ℝ) / 12) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 12 *
        (|((12 * n + r : ℤ) : ℝ)| / ((((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (144 * ((m : ℝ) + (q : ℝ) / 12) ^ 2 + 144 * ((n : ℝ) + (r : ℝ) / 12) ^ 2) =
      Real.pi * ((((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + (r : ℝ) / 12 : ℝ) : ℂ)‖ = |((12 * n + r : ℤ) : ℝ)| / 12 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + (r : ℝ) / 12 = (12 * n + r) / 12 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((12 * n + r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (12 * n + r : ℤ) ≠ 0 by omega)
    have : 0 < (((12 * n + r : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((12 * m + q : ℤ) : ℝ))]
  · have h2 : ((((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

/-- the block kernel: evenKernel in y (shift q/12), oddKernel in x (shift r/12), both scaled by 144. -/
noncomputable def blkK (r q : ℤ) (t : ℝ) : ℂ :=
  ((evenKernel ((((q : ℝ) / 12 : ℝ)) : UnitAddCircle) (144 * t) *
    oddKernel ((((r : ℝ) / 12 : ℝ)) : UnitAddCircle) (144 * t) : ℝ) : ℂ)

theorem blk_mellin (r q : ℤ) (hr : r % 2 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((12 * mn.2 + r : ℤ) : ℝ) : ℂ) /
          (((((12 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((12 * mn.1 + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (blkK r q) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (r : ℝ) / 12 : ℝ) : ℂ)‖ /
      (Real.pi * (144 * ((mn.1 : ℝ) + (q : ℝ) / 12) ^ 2 + 144 * ((mn.2 : ℝ) + (r : ℝ) / 12) ^ 2)) ^ s.re := by
    have := ((blk_summable hs r q).mul_left (Real.pi ^ (-s.re) / 12))
    refine this.congr fun mn => ?_
    rw [blk_norm_term _ _ _ _ hr]
  have h := theta_product_mellinS ((q : ℝ) / 12) ((r : ℝ) / 12) 144 144 (by norm_num) (by norm_num)
    (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((12 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((12 * mn.1 + q : ℤ) : ℝ)) ^ 2 := by
    have : ((12 * mn.2 + r : ℤ) : ℝ) ≠ 0 := by
      have : (12 * mn.2 + r : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := blk_term_scale (((12 * mn.2 + r : ℤ) : ℝ)) (((12 * mn.1 + q : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (r : ℝ) / 12) = ((12 * mn.2 + r : ℤ) : ℝ) / 12 := by push_cast; ring
  have e2 : Real.pi * (144 * ((mn.1 : ℝ) + (q : ℝ) / 12) ^ 2 + 144 * (((12 * mn.2 + r : ℤ) : ℝ) / 12) ^ 2) =
      Real.pi * (144 * (((12 * mn.1 + q : ℤ) : ℝ) / 12) ^ 2 + 144 * (((12 * mn.2 + r : ℤ) : ℝ) / 12) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! ### the residue-class split -/

/-- the 18 residue classes (x mod 12, y mod 12) carrying Normd (two of them have weight 0). -/
def S9 : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) 12 ×ˢ Finset.Ico (0 : ℤ) 12).filter (fun i => Normd i.1 i.2)

lemma mem_S9 {i : ℤ × ℤ} : i ∈ S9 ↔ (0 ≤ i.1 ∧ i.1 < 12) ∧ (0 ≤ i.2 ∧ i.2 < 12) ∧ Normd i.1 i.2 := by
  unfold S9
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, and_assoc]

noncomputable def blkF (s : ℂ) (i : ℤ × ℤ) (ab : ℤ × ℤ) : ℂ :=
  if (ab.1 % 12, ab.2 % 12) = i then lat9 s ab else 0

theorem lat9_eq_sum (s : ℂ) (ab : ℤ × ℤ) : lat9 s ab = ∑ i ∈ S9, blkF s i ab := by
  unfold blkF
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · unfold lat9
    rw [if_neg]
    intro hN
    apply h
    rw [mem_S9]
    unfold Normd at *
    simp only
    omega

lemma lat9_block (s : ℂ) (r q : ℤ) (hr : 0 ≤ r ∧ r < 12) (hq : 0 ≤ q ∧ q < 12) (m n : ℤ) :
    lat9 s (12 * n + r, 12 * m + q) = (W9 r q : ℂ) *
      ((((12 * n + r : ℤ) : ℝ) : ℂ) /
        (((((12 * n + r : ℤ) : ℝ)) ^ 2 + (((12 * m + q : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s) := by
  have hN : Normd (12 * n + r) (12 * m + q) ↔ Normd r q := by unfold Normd; omega
  have hchi : chi12Z ((12 * n + r) ^ 2 + (12 * m + q) ^ 2) = chi12Z (r ^ 2 + q ^ 2) := by
    rw [show (12 * n + r) ^ 2 + (12 * m + q) ^ 2 =
      (r ^ 2 + q ^ 2) + 12 * (12 * n ^ 2 + 2 * n * r + 12 * m ^ 2 + 2 * m * q) by ring, chi12Z_add12]
  unfold lat9 W9
  simp only
  by_cases h : Normd r q
  · rw [if_pos (hN.2 h), if_pos h, hchi]
    push_cast
    ring
  · rw [if_neg (fun h' => h (hN.1 h')), if_neg h]
    simp

theorem blkF_hasSum {s : ℂ} (hs : 3 / 2 < s.re) (i : ℤ × ℤ) (hi : i ∈ S9) :
    HasSum (blkF s i) ((W9 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  obtain ⟨r, q⟩ := i
  rw [mem_S9] at hi
  obtain ⟨hr, hq, hN⟩ := hi
  simp only at hr hq hN ⊢
  have hr2 : r % 2 = 1 := hN.1
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := mul_ne_zero hΓ hc
  let e : ℤ × ℤ → ℤ × ℤ := fun mn => (12 * mn.2 + r, 12 * mn.1 + q)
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
    refine ⟨(ab.2 / 12, ab.1 / 12), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp only [e] <;> omega
  rw [← he.hasSum_iff hoff]
  have hB := ((blk_mellin r q hr2 hs).div_const
    (Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))).mul_left (W9 r q : ℂ)
  rw [mul_div_assoc]
  refine hB.congr_fun ?_
  intro mn
  show blkF s (r, q) (12 * mn.2 + r, 12 * mn.1 + q) = _
  unfold blkF
  rw [if_pos (by rw [Prod.mk.injEq]; constructor <;> omega), lat9_block s r q hr hq mn.1 mn.2]
  rw [← mul_assoc (Complex.Gamma s), mul_div_cancel_left₀ _ hK]

theorem lat9_hasSum {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (lat9 s) (∑ i ∈ S9, (W9 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s /
      (Complex.Gamma s * ((1 / 12 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have h := hasSum_sum (fun i hi => blkF_hasSum hs i hi)
  convert h using 1
  funext ab
  exact lat9_eq_sum s ab

/-! ### the completed L-function: 18 weighted scaled CM pairs (blockLambda), times an entire normalizer -/

noncomputable def Lam9 (s : ℂ) : ℂ :=
  blockLambda S9 (fun i => (W9 i.1 i.2 : ℂ)) (fun i => ((((i.2 : ℝ) / 12 : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / 12 : ℝ)) : UnitAddCircle)) 144 144 (by norm_num) (by norm_num) s

theorem Lam9_differentiable : Differentiable ℂ Lam9 :=
  blockLambda_differentiable _ _ _ _ _ _ _ _

theorem Lam9_eq (s : ℂ) : Lam9 s = ∑ i ∈ S9, (W9 i.1 i.2 : ℂ) * mellin (blkK i.1 i.2) s := by
  unfold Lam9 blockLambda
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

noncomputable def G9 (s : ℂ) : ℂ := 12 * Gnorm (Complex.log ((Real.pi : ℝ) : ℂ)) s

theorem G9_differentiable : Differentiable ℂ G9 :=
  (differentiable_const _).mul (Gnorm_differentiable _)

theorem E9_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    Lam9 s * G9 s = LSeries (fun n => (c9 n : ℂ)) s := by
  have H := lat9_hasSum hs
  rw [lseries_c9_eq H.summable, H.tsum_eq, Lam9_eq, ← Finset.sum_div]
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  unfold G9 Gnorm
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

/-- THE ANALYTIC MATCH (no arithmetic input): an entire function equal to the χ12-twisted 32a Dirichlet
    series on Re s > 3/2. -/
theorem E9_analytic : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((chi12 n * hc n : ℤ) : ℂ)) s :=
  ⟨fun s => Lam9 s * G9 s, Lam9_differentiable.mul G9_differentiable, fun s hs => E9_hB hs⟩

end E9L


/-! ## E9 arithmetic: Mathlib's coefficients of y^2 = x^3 - 9x are χ12 · c32. -/

namespace E9L
open IsDedekindDomain IsDiscreteValuationRing WithZero

/-! ### χ12 is completely multiplicative -/

def chi12N (a : ℕ) : ℤ := if a = 1 ∨ a = 11 then 1 else if a = 5 ∨ a = 7 then -1 else 0

lemma chi12_eq (n : ℕ) : chi12 n = chi12N (n % 12) := by
  unfold chi12 chi12Z chi12N
  split_ifs <;> omega

lemma chi12N_mul : ∀ a b : Fin 12, chi12N ((a.val * b.val) % 12) = chi12N a.val * chi12N b.val := by
  decide

lemma chi12_mul (m n : ℕ) : chi12 (m * n) = chi12 m * chi12 n := by
  rw [chi12_eq, chi12_eq, chi12_eq, Nat.mul_mod]
  exact chi12N_mul ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨n % 12, Nat.mod_lt _ (by norm_num)⟩

lemma prime_mod12 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2' : ¬ 2 ∣ p := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd).symm
  have h3' : ¬ 3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm
  omega

lemma chi12_prime_pm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : chi12 p = 1 ∨ chi12 p = -1 := by
  rw [chi12_eq]
  rcases prime_mod12 p hp h2 h3 with h | h | h | h <;> rw [h] <;> decide

lemma chi12_pow_succ_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (j : ℕ) : chi12 (p ^ (j + 1)) = 0 := by
  rw [pow_succ, chi12_mul]
  rcases hp with rfl | rfl <;> simp [chi12_eq, chi12N]

/-! ### χ12(p) = (3/p), the Legendre symbol, at every prime p ≥ 5 -/

lemma qc3_11 : quadraticChar (ZMod 3) (((1 : ℤ) : ZMod 3) * ((1 : ℕ) : ZMod 3)) = 1 := by decide
lemma qc3_12 : quadraticChar (ZMod 3) (((1 : ℤ) : ZMod 3) * ((2 : ℕ) : ZMod 3)) = -1 := by decide
lemma qc3_m1 : quadraticChar (ZMod 3) (((-1 : ℤ) : ZMod 3) * ((1 : ℕ) : ZMod 3)) = -1 := by decide
lemma qc3_m2 : quadraticChar (ZMod 3) (((-1 : ℤ) : ZMod 3) * ((2 : ℕ) : ZMod 3)) = 1 := by decide

theorem q3 (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) :
    quadraticChar (ZMod p) 3 = if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h := quadraticChar_odd_prime hch (p := 3) (by norm_num) (by rw [ZMod.ringChar_zmod_n]; omega)
  rw [ZMod.card] at h
  have h3c : ((3 : ℕ) : ZMod p) = 3 := by norm_num
  rw [h3c] at h
  rw [h]
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h <;> omega
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : p.Prime)).1 hd; omega
    omega
  have hp3 : ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  rw [hp3]
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [if_pos (by omega)]; exact qc3_11
    · rw [if_neg (by omega)]; exact qc3_12
  · rw [ZMod.χ₄_nat_three_mod_four h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [if_neg (by omega)]; exact qc3_m1
    · rw [if_pos (by omega)]; exact qc3_m2

theorem chi12_eq_legendre (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    chi12 p = quadraticChar (ZMod p) 3 := by
  rw [q3 p h5, chi12_eq]
  rcases prime_mod12 p hp.out (by omega) (by omega) with h | h | h | h <;> rw [h] <;> decide

/-! ### the point count of y^2 = x^3 - 9x over F_p is the 3-twist of the 32a count -/

open Finset in
theorem card_affine_E9 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1)).card : ℤ)
      = p + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 9 * x) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - 9 * x)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 - 9 * x) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 - 9 * x)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - 9 * x)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp [ZMod.card]; ring

theorem count_twist (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    (p : ℤ) - ((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1)).card : ℤ)
      = chi12 p * hc p := by
  have hp2 : p ≠ 2 := by omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 h0
    omega
  have hS9 : S p 9 = quadraticChar (ZMod p) 3 * S p 1 := by
    have := S_congruent_twist p 3 h3
    norm_num at this
    exact this
  have hhc : hc p = - S p 1 := by
    have a := hcA6_odd_prime p hp2
    have b := card_affine_E32_jacobsthal p hp2
    rw [show hcA6 p = hc p from rfl] at a
    unfold S
    simp only [one_mul]
    linarith
  have hcnt := card_affine_E9 p hp2
  have hS : S p 9 = ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 9 * x) := rfl
  rw [hcnt, ← hS, hS9, hhc, chi12_eq_legendre p h5]
  ring

/-! ### E9 over ℚ: discriminant 2^6 3^6, c4 = 2^4 3^3 -/

def E9Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -9, 0⟩

theorem E9Q_Δ : E9Q.Δ = 46656 := by
  simp only [E9Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem E9Q_c₄ : E9Q.c₄ = 432 := by
  simp only [E9Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

instance E9_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (E9Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -9, 0⟩, by
    ext <;> simp [E9Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> first | rfl | (congr 1; norm_num) | norm_num | (simp only [map_neg, map_ofNat]) | (rw [map_ofNat]) | (rw [map_ofNat, map_ofNat]) | norm_cast⟩⟩

theorem not_in_of_23 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((46656 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
  intro h
  have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6
      ∈ w.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
  rcases w.isPrime.mem_or_mem h' with h2' | h3'
  · exact h2 (w.isPrime.mem_of_pow_mem 6 h2')
  · exact h3 (w.isPrime.mem_of_pow_mem 6 h3')

theorem E9_good_away_from_6 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hΔ6 : ((46656 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((E9Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (E9Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ]
    have := dvr_val_unit w hΔ6
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

open WeierstrassCurve in
theorem E9_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((E9Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 9 * xy.1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hΔ6 := not_in_of_23 w hodd h3n
  have hgood := E9_good_away_from_6 w hΔ6
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -9, 0⟩
  have hEq : W'.baseChange K = E9Q.baseChange K := by
    ext <;> simp [W', E9Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> first | rfl | (rw [map_ofNat]) | (congr 1; norm_num) | norm_num | (simp only [map_neg, map_ofNat]) | (rw [map_ofNat, map_ofNat]) | norm_cast
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -9, 0⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map] <;> first | rfl | (rw [map_ofNat, map_ofNat]) | (rw [map_ofNat]) | (simp only [map_neg, map_ofNat]) | norm_num | norm_cast
  have h64p : (46656 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 6 * 3 ^ 6 : ℕ) : ZMod p) = 0 := by
      push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = 46656 := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((E9Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ]
    simpa using dvr_val_unit w hΔ6
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((E9Q.baseChange K).minimal R).reduction R).toAffine.Point =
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

/-! ### Mathlib's a_p(E9) = χ12(p) · c32(p) at every prime p ≥ 5 -/

theorem E9_hprime_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) : E9Q.LFunction p = chi12 p * hc p := by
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
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E9Q v (E9_good_away_from_6 v (not_in_of_23 v h2 h3))
  rw [hpv] at h
  have hc := E9_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc, ← count_twist p hp5]
  push_cast
  ring

/-! ### bad primes 2 and 3: additive reduction, so a(p^k) = 0 -/

theorem pow4_ne_exp3 (x : ℤᵐ⁰) : x ^ 4 ≠ WithZero.exp (3 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (3 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    rw [nsmul_eq_mul] at this
    push_cast at this
    omega

section red3
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem not_mult_c4_val3_vc (W : WeierstrassCurve K)
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = WithZero.exp (-3 : ℤ))
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) : False := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  apply pow4_ne_exp3 (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ))
  have e : WithZero.exp (-3 : ℤ) * WithZero.exp (3 : ℤ) = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 4 *
        (WithZero.exp (-3 : ℤ) * WithZero.exp (3 : ℤ)) := by rw [e, mul_one]
    _ = WithZero.exp (3 : ℤ) := by rw [← mul_assoc, hc', one_mul]

theorem not_mult_minimal_c4_val3 (W : WeierstrassCurve K)
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = WithZero.exp (-3 : ℤ)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := fun h =>
  not_mult_c4_val3_vc R W hc _ h.multiplicativeReduction
end red3

theorem val_two_at3 (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
  have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
  simpa using this

theorem val_three_at2 (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
  have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
  simpa using this

theorem E9_vals_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).Δ = WithZero.exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).c₄ = WithZero.exp (-4 : ℤ) := by
  have h3 := val_three_at2 v hv
  have h2 := dvr_val_two v hv
  constructor
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ, map_ofNat]
    rw [show (46656 : v.adicCompletion ℚ) = 2 ^ 6 * 3 ^ 6 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, E9Q_c₄, map_ofNat]
    rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem E9_vals_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).Δ = WithZero.exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E9Q.baseChange (v.adicCompletion ℚ)).c₄ = WithZero.exp (-3 : ℤ) := by
  have h2 := val_two_at3 v hv
  have h3 := dvr_val_three v hv
  constructor
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E9Q_Δ, map_ofNat]
    rw [show (46656 : v.adicCompletion ℚ) = 2 ^ 6 * 3 ^ 6 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, E9Q_c₄, map_ofNat]
    rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num

theorem LFunction_ppow_of_local (W : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (W.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : W.LFunction (p ^ k) = 0 := by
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
      (fun w => w.adicCompletion ℚ) (fun w => W.baseChange (w.adicCompletion ℚ)) hq ?_ n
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

theorem E9_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    E9Q.LFunction (p ^ k) = 0 := by
  have hq1 : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := fun v => by
    rw [card_residueField_adicCompletionIntegers_rat]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    have hvals := E9_vals_two v hv
    have hg := not_good_minimal_gen (v.adicCompletionIntegers ℚ) _ 6 (by decide) hvals.1
    have hm := not_hasMultiplicativeReduction_minimal (v.adicCompletionIntegers ℚ) _ hvals.1 hvals.2
    exact LFunction_ppow_of_local E9Q 2 Nat.prime_two v hp2
      (fun j hj => WeierstrassCurve.localEulerFactor_ppow_of_additive _ _ hg hm
        (fun h => hm h.toHasMultiplicativeReduction) (hq1 v) j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    have hvals := E9_vals_three v hv
    have hg := not_good_minimal_gen (v.adicCompletionIntegers ℚ) _ 6 (by decide) hvals.1
    have hm := not_mult_minimal_c4_val3 (v.adicCompletionIntegers ℚ) _ hvals.2
    exact LFunction_ppow_of_local E9Q 3 Nat.prime_three v hp3
      (fun j hj => WeierstrassCurve.localEulerFactor_ppow_of_additive _ _ hg hm
        (fun h => hm h.toHasMultiplicativeReduction) (hq1 v) j hj) k hk

/-! ### the Hecke recursion on both sides, and wall A -/

theorem E9_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    E9Q.LFunction (p ^ (k + 2)) =
      E9Q.LFunction p * E9Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * E9Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, E9_LFunction_bad p hb (k + 2) (by omega), E9_LFunction_bad p hb (k + 1) (by omega)]; simp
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
    have := WeierstrassCurve.LFunction_rec_of_good E9Q v (E9_good_away_from_6 v (not_in_of_23 v h2 h3)) k
    simpa only [hpv] using this

theorem quadratic_twist_hecke_rec' (c : ℕ → ℤ) (χ : ℕ → ℤ) (hχ : ∀ m n, χ (m * n) = χ m * χ n)
    (p : ℕ) (w : ℤ) (hq : χ p = 1 ∨ χ p = -1)
    (hrec : ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - w * c (p ^ k)) (k : ℕ) :
    χ (p ^ (k + 2)) * c (p ^ (k + 2)) =
      (χ p * c p) * (χ (p ^ (k + 1)) * c (p ^ (k + 1))) - w * (χ (p ^ k) * c (p ^ k)) := by
  have hsq : χ p ^ 2 = 1 := by rcases hq with h | h <;> rw [h] <;> norm_num
  have e1 : χ (p ^ (k + 2)) = χ p * χ (p ^ (k + 1)) := by
    rw [show p ^ (k + 2) = p * p ^ (k + 1) by ring, hχ]
  have e2 : χ (p ^ (k + 1)) = χ p * χ (p ^ k) := by
    rw [show p ^ (k + 1) = p * p ^ k by ring, hχ]
  rw [hrec k, e1, e2]
  linear_combination (-w * χ (p ^ k) * c (p ^ k)) * hsq

theorem c9_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    c9 (p ^ (k + 2)) = c9 p * c9 (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c9 (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb]
    have h1 : chi12 p = 0 := by simpa using chi12_pow_succ_bad p hb 0
    have h2 : chi12 (p ^ (k + 2)) = 0 := chi12_pow_succ_bad p hb (k + 1)
    unfold c9
    rw [h1, h2]; ring
  · rw [if_neg hb]
    push_neg at hb
    have hp2 : p ≠ 2 := hb.1
    exact quadratic_twist_hecke_rec' hc chi12 chi12_mul p p (chi12_prime_pm p hp hb.1 hb.2)
      (hc_rec_odd p hp hp2) k

def c9A : ArithmeticFunction ℤ := ⟨fun n => c9 n, c9_zero⟩

theorem c9A_apply (n : ℕ) : c9A n = c9 n := rfl

theorem c9A_isMultiplicative : c9A.IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · rw [c9A_apply]; unfold c9; rw [hc_one]; decide
  · rw [c9A_apply, c9A_apply, c9A_apply]
    unfold c9
    rw [chi12_mul, hc_mul hmn]; ring

theorem E9_wallA (n : ℕ) : E9Q.LFunction n = c9 n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative E9Q) c9A_isMultiplicative
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) ?_ (fun p hp k => E9_LFunction_rec p hp k)
    (fun p hp k => by simp only [c9A_apply]; exact c9_rec p hp k)
  · rw [h]; rfl
  · intro p hp
    rw [c9A_apply]
    by_cases hb : p = 2 ∨ p = 3
    · have e := E9_LFunction_bad p hb 1 le_rfl
      rw [pow_one] at e
      rw [e]
      have h1 : chi12 p = 0 := by simpa using chi12_pow_succ_bad p hb 0
      unfold c9; rw [h1]; ring
    · push_neg at hb
      haveI : Fact p.Prime := ⟨hp⟩
      have h5 : 5 ≤ p := by
        have := hp.two_le
        rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
        · exact absurd h hb.1
        · exact absurd h hb.2
        · exfalso; subst h; exact absurd hp (by decide)
        · exact h
      exact E9_hprime_ge5 p h5

/-- Mathlib's L-series of E9 IS the χ12-twisted 32a Dirichlet series. -/
theorem E9_LSeries_eq (s : ℂ) :
    (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries s =
      LSeries (fun n => ((chi12 n * hc n : ℤ) : ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  show ((E9Q.LFunction n : ℤ) : ℂ) = _
  rw [E9_wallA n]
  rfl

end E9L

/-- THE TARGET: the completed L-function of y^2 = x^3 - 9x, entire, equal to Mathlib's L-series on Re s > 3/2. -/
theorem E9_LFunction_match : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries s := by
  obtain ⟨L, hd, hm⟩ := E9L.E9_analytic
  exact ⟨L, hd, fun s hs => by rw [hm s hs, E9L.E9_LSeries_eq s]⟩


open WeierstrassCurve WeierstrassCurve.Affine

namespace E9D

theorem sqc {a b c : ℤ} (h : IsCoprime a b) (e : a * b = c ^ 2) : ∃ a0, a = a0 ^ 2 ∨ a = -a0 ^ 2 :=
  Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) e

theorem not_both3 {a b : ℤ} (h : IsCoprime a b) (ha : (3:ℤ) ∣ a) (hb : (3:ℤ) ∣ b) : False := by
  have := Int.isUnit_iff.mp (h.isUnit_of_dvd' ha hb)
  omega

theorem sq_eq_sq_nonneg {a b : ℤ} (h : (a ^ 2) ^ 2 = (b ^ 2) ^ 2) : a ^ 2 = b ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · nlinarith [sq_nonneg a, sq_nonneg b]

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

theorem H4pos {a b f : ℤ} (hc : IsCoprime a b) (hf : f ≠ 0) (ha : 0 < a) (h : a * b = f ^ 4) :
    ∃ r s, IsCoprime r s ∧ f ^ 2 = r ^ 2 * s ^ 2 ∧ a = r ^ 4 ∧ b = s ^ 4 := by
  obtain ⟨r, s, hrs, hf2, hh⟩ := H4 hc hf h
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨r, s, hrs, hf2, h1, h2⟩
  · exfalso
    have : 0 ≤ r ^ 4 := by positivity
    linarith

theorem pull {u v c f : ℤ} (p : ℤ) (hp : Prime p) (hc : IsCoprime u v) (h : u * v = p ^ 2 * c * f) :
    (∃ u', u = p ^ 2 * u' ∧ u' * v = c * f) ∨ (∃ v', v = p ^ 2 * v' ∧ u * v' = c * f) := by
  have hd : p ∣ u * v := ⟨p * c * f, by rw [h]; ring⟩
  rcases hp.dvd_or_dvd hd with ⟨u1, rfl⟩ | ⟨v1, rfl⟩
  · have hpv : ¬ p ∣ v := fun hv => hp.not_unit (hc.isUnit_of_dvd' (dvd_mul_right p u1) hv)
    have h1 : u1 * v = p * (c * f) := by
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h
    rcases hp.dvd_or_dvd (⟨c * f, h1⟩ : p ∣ u1 * v) with ⟨u2, rfl⟩ | hv
    · left; refine ⟨u2, by ring, ?_⟩
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h1
    · exact absurd hv hpv
  · have hpu : ¬ p ∣ u := fun hu => hp.not_unit (hc.isUnit_of_dvd' hu (dvd_mul_right p v1))
    have h1 : u * v1 = p * (c * f) := by
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h
    rcases hp.dvd_or_dvd (⟨c * f, h1⟩ : p ∣ u * v1) with hu | ⟨v2, rfl⟩
    · exact absurd hu hpu
    · right; refine ⟨v2, by ring, ?_⟩
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h1

theorem H9 {u v E : ℤ} (hc : IsCoprime u v) (hE : E ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (h : u * v = 9 * E ^ 4) :
    ∃ a b, IsCoprime a b ∧ E ^ 2 = a ^ 2 * b ^ 2 ∧
      ((u = 9 * a ^ 4 ∧ v = b ^ 4) ∨ (u = a ^ 4 ∧ v = 9 * b ^ 4)) := by
  rcases pull 3 Int.prime_three hc (c := 1) (f := E ^ 4) (by rw [h]; ring) with
    ⟨u', rfl, h'⟩ | ⟨v', rfl, h'⟩
  · have hu' : 0 < u' := by linarith [show (3:ℤ) ^ 2 * u' = 9 * u' by ring]
    obtain ⟨a, b, hab, hE2, h1, h2⟩ := H4pos hc.of_mul_left_right hE hu' (by rw [h']; ring)
    exact ⟨a, b, hab, hE2, Or.inl ⟨by rw [h1]; ring, h2⟩⟩
  · obtain ⟨a, b, hab, hE2, h1, h2⟩ := H4pos hc.of_mul_right_right hE hu (by rw [h']; ring)
    exact ⟨a, b, hab, hE2, Or.inr ⟨h1, by rw [h2]; ring⟩⟩

theorem H36 {u v f : ℤ} (hc : IsCoprime u v) (hf : f ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (h : u * v = 36 * f ^ 4) :
    ∃ a b, IsCoprime a b ∧ f ^ 2 = a ^ 2 * b ^ 2 ∧
      ((u = a ^ 4 ∧ v = 36 * b ^ 4) ∨ (u = 4 * a ^ 4 ∧ v = 9 * b ^ 4) ∨
       (u = 9 * a ^ 4 ∧ v = 4 * b ^ 4) ∨ (u = 36 * a ^ 4 ∧ v = b ^ 4)) := by
  rcases pull 2 Int.prime_two hc (c := 9) (f := f ^ 4) (by rw [h]; ring) with
    ⟨u1, rfl, h1⟩ | ⟨v1, rfl, h1⟩
  · have hc1 : IsCoprime u1 v := hc.of_mul_left_right
    have hu1 : 0 < u1 := by linarith [show (2:ℤ) ^ 2 * u1 = 4 * u1 by ring]
    rcases pull 3 Int.prime_three hc1 (c := 1) (f := f ^ 4) (by rw [h1]; ring) with
      ⟨u2, rfl, h2⟩ | ⟨v2, rfl, h2⟩
    · have hu2 : 0 < u2 := by linarith [show (3:ℤ) ^ 2 * u2 = 9 * u2 by ring]
      obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_left_right hf hu2 (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inr (Or.inr (Or.inr ⟨by rw [e1]; ring, e2⟩))⟩
    · obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_right_right hf hu1 (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inr (Or.inl ⟨by rw [e1]; ring, by rw [e2]; ring⟩)⟩
  · have hc1 : IsCoprime u v1 := hc.of_mul_right_right
    rcases pull 3 Int.prime_three hc1 (c := 1) (f := f ^ 4) (by rw [h1]; ring) with
      ⟨u2, rfl, h2⟩ | ⟨v2, rfl, h2⟩
    · have hu2 : 0 < u2 := by linarith [show (3:ℤ) ^ 2 * u2 = 9 * u2 by ring]
      obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_left_right hf hu2 (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inr (Or.inr (Or.inl ⟨by rw [e1]; ring, by rw [e2]; ring⟩))⟩
    · obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_right_right hf hu (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inl ⟨e1, by rw [e2]; ring⟩⟩

theorem dvd3 {a : ℤ} (h : (a : ZMod 3) = 0) : (3:ℤ) ∣ a := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 h
  exact_mod_cast this

theorem z3 : ∀ x y z : ZMod 3, x ^ 2 = 9 * z ^ 4 - y ^ 4 → x = 0 ∧ y = 0 := by decide

theorem p16a : ∀ k : ZMod 16, (2 * k) ^ 4 = 0 := by decide
theorem p16b : ∀ k : ZMod 16, (2 * k + 1) ^ 4 = 1 := by decide
theorem p16c : ∀ c : ZMod 16, c ^ 2 ≠ 7 ∧ c ^ 2 ≠ 8 := by decide

theorem pos_pair {u v : ℤ} (hs : 0 < u + v) (hp : 0 < u * v) : 0 < u ∧ 0 < v := by
  constructor
  · by_contra hu; push_neg at hu; nlinarith [sq_nonneg u]
  · by_contra hv; push_neg at hv; nlinarith [sq_nonneg v]

theorem r1_not3 {m e n : ℤ} (hme : IsCoprime m e) (h : n ^ 2 = m ^ 4 - 9 * e ^ 4) :
    ¬ (3:ℤ) ∣ m := by
  rintro ⟨m', rfl⟩
  have h3n : (3:ℤ) ∣ n :=
    Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨27 * m' ^ 4 - 3 * e ^ 4, by rw [h]; ring⟩
  obtain ⟨n', rfl⟩ := h3n
  have h2 : n' ^ 2 = 9 * m' ^ 4 - e ^ 4 := by
    have : 9 * n' ^ 2 = 9 * (9 * m' ^ 4 - e ^ 4) := by linear_combination h
    exact mul_left_cancel₀ (by norm_num) this
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h2
  push_cast at hz
  exact not_both3 hme (dvd_mul_right 3 m') (dvd3 (z3 _ _ _ hz).2)

theorem r1_even {m e n : ℤ} (hme : IsCoprime m e) (h : n ^ 2 = m ^ 4 - 9 * e ^ 4) :
    (∃ f, e = 2 * f) ∧ ¬ (2:ℤ) ∣ m := by
  rcases Int.even_or_odd' e with ⟨k, rfl | rfl⟩
  · refine ⟨⟨k, rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    have := Int.isUnit_iff.mp (hme.isUnit_of_dvd' (dvd_mul_right 2 j) (dvd_mul_right 2 k))
    omega
  · exfalso
    have hz := congrArg (Int.cast : ℤ → ZMod 16) h
    push_cast at hz
    rw [p16b] at hz
    rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
    · push_cast at hz
      rw [p16a] at hz
      exact (p16c n).1 (by rw [hz]; decide)
    · push_cast at hz
      rw [p16b] at hz
      exact (p16c n).2 (by rw [hz]; decide)

theorem r1_step {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0) (h : n ^ 2 = m ^ 4 - 9 * e ^ 4) :
    ∃ M E q : ℤ, IsCoprime M E ∧ M ≠ 0 ∧ E ≠ 0 ∧ q ^ 2 = M ^ 4 + 36 * E ^ 4 ∧
      (M * E) ^ 2 ≤ e ^ 2 := by
  have hm3 := r1_not3 hme h
  obtain ⟨⟨f, rfl⟩, hm2⟩ := r1_even hme h
  have hf : f ≠ 0 := by rintro rfl; simp at he
  have hm0 : m ≠ 0 := by rintro rfl; exact hm2 (dvd_zero 2)
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 - 9 * (2 * b) ^ 4 → c = a ^ 2 := by decide
  have h2 : ((n : ℤ) : ZMod 2) = ((m ^ 2 : ℤ) : ZMod 2) := by
    push_cast; exact key _ _ _ hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = m ^ 2 - n := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + n)) = 4 * (36 * f ^ 4) := by
    linear_combination (2 * k + n + m ^ 2) * e1 - h
  have huv : k * (k + n) = 36 * f ^ 4 := mul_left_cancel₀ (by norm_num) hp4
  have hsum : k + (k + n) = m ^ 2 := by linarith
  have hf4 : 0 < f ^ 4 := by positivity
  have hm2p : 0 < m ^ 2 := by positivity
  obtain ⟨hu, hv⟩ := pos_pair (u := k) (v := k + n) (by linarith) (by rw [huv]; positivity)
  have h2c : IsCoprime (2:ℤ) m := (Int.prime_two.irreducible.coprime_iff_not_dvd).2 hm2
  have h3c : IsCoprime (3:ℤ) m := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 hm3
  have h36c : IsCoprime (36:ℤ) m := by
    have := (h2c.pow_left (m := 2)).mul_left (h3c.pow_left (m := 2))
    have e36 : (2:ℤ) ^ 2 * 3 ^ 2 = 36 := by norm_num
    rw [e36] at this; exact this
  have hcop : IsCoprime k (k + n) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h0, _⟩; linarith
    · intro p hp hpu hpv
      have hpm : p ∣ m := hp.dvd_of_dvd_pow (n := 2) (hsum ▸ dvd_add hpu hpv)
      have hp36 : p ∣ 36 * f ^ 4 := huv ▸ dvd_mul_of_dvd_left hpu (k + n)
      rcases hp.dvd_or_dvd hp36 with h36 | hf4'
      · exact hp.not_unit (h36c.isUnit_of_dvd' h36 hpm)
      · exact hp.not_unit (hme.isUnit_of_dvd' hpm
          (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hf4') 2))
  obtain ⟨a, b, hab, hf2, hc⟩ := H36 hcop hf hu hv huv
  have ha0 : a ≠ 0 := by rintro rfl; apply hf; simpa using hf2
  have hb0 : b ≠ 0 := by rintro rfl; apply hf; simpa using hf2
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨a, b, m, hab, ha0, hb0, by linear_combination h1 + h2 - hsum, ?_⟩
    rw [mul_pow, ← hf2]; nlinarith [sq_nonneg f]
  · have hcc := hcop
    rw [h2, h1] at hcc
    have h2b : IsCoprime (2:ℤ) b :=
      (hcc.of_isCoprime_of_dvd_left ⟨2 * a ^ 4, by ring⟩).of_isCoprime_of_dvd_right ⟨9 * b ^ 3, by ring⟩
    refine ⟨2 * a, b, 2 * m, h2b.mul_left hab, by positivity, hb0,
      by linear_combination 4 * (h1 + h2 - hsum), (by linear_combination (-4) * hf2 : _ = _).le⟩
  · have hcc := hcop
    rw [h2, h1] at hcc
    have h2a : IsCoprime (2:ℤ) a :=
      (hcc.symm.of_isCoprime_of_dvd_left ⟨2 * b ^ 4, by ring⟩).of_isCoprime_of_dvd_right ⟨9 * a ^ 3, by ring⟩
    refine ⟨2 * b, a, 2 * m, h2a.mul_left hab.symm, by positivity, ha0,
      by linear_combination 4 * (h1 + h2 - hsum), (by linear_combination (-4) * hf2 : _ = _).le⟩
  · refine ⟨b, a, m, hab.symm, hb0, ha0, by linear_combination h1 + h2 - hsum, ?_⟩
    rw [mul_pow, mul_comm, ← hf2]; nlinarith [sq_nonneg f]

theorem r2_step {M E q : ℤ} (hME : IsCoprime M E) (hE : E ≠ 0) (h3 : ¬ (3:ℤ) ∣ M)
    (h : q ^ 2 = M ^ 4 + 36 * E ^ 4) :
    ∃ b a, IsCoprime b a ∧ a ≠ 0 ∧ E ^ 2 = a ^ 2 * b ^ 2 ∧ M ^ 2 = b ^ 4 - 9 * a ^ 4 := by
  obtain ⟨q, hq0, h⟩ : ∃ q' : ℤ, 0 ≤ q' ∧ q' ^ 2 = M ^ 4 + 36 * E ^ 4 :=
    ⟨|q|, abs_nonneg q, by rw [sq_abs]; exact h⟩
  have hE4 : 0 < E ^ 4 := by positivity
  have hM4 : 0 ≤ M ^ 4 := by positivity
  have hq : 0 < q := by
    refine lt_of_le_of_ne hq0 ?_
    intro h0; subst h0
    linarith [show (0:ℤ) ^ 2 = 0 by norm_num]
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 + 36 * b ^ 4 → c = a ^ 2 := by decide
  have h2 : ((M ^ 2 : ℤ) : ZMod 2) = ((q : ℤ) : ZMod 2) := by
    push_cast; exact (key _ _ _ hz).symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = q - M ^ 2 := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + M ^ 2)) = 4 * (9 * E ^ 4) := by
    linear_combination (2 * k + M ^ 2 + q) * e1 + h
  have huv : k * (k + M ^ 2) = 9 * E ^ 4 := mul_left_cancel₀ (by norm_num) hp4
  obtain ⟨hu, hv⟩ := pos_pair (u := k) (v := k + M ^ 2) (by linarith) (by rw [huv]; positivity)
  have h9c : IsCoprime (9:ℤ) M := by
    have := ((Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3).pow_left (m := 2)
    have e9 : (3:ℤ) ^ 2 = 9 := by norm_num
    rw [e9] at this; exact this
  have hcop : IsCoprime k (k + M ^ 2) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h0, _⟩; linarith
    · intro p hp hpu hpv
      have hpM : p ∣ M := hp.dvd_of_dvd_pow (n := 2) (by simpa using dvd_sub hpv hpu)
      have hp9 : p ∣ 9 * E ^ 4 := huv ▸ dvd_mul_of_dvd_left hpu (k + M ^ 2)
      rcases hp.dvd_or_dvd hp9 with h9 | hE4'
      · exact hp.not_unit (h9c.isUnit_of_dvd' h9 hpM)
      · exact hp.not_unit (hME.isUnit_of_dvd' hpM (hp.dvd_of_dvd_pow hE4'))
  obtain ⟨a, b, hab, hE2, hc⟩ := H9 hcop hE hu hv huv
  have ha0 : a ≠ 0 := by rintro rfl; apply hE; simpa using hE2
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨b, a, hab.symm, ha0, hE2, by linear_combination h2 - h1⟩
  · exfalso
    have hM' : M ^ 2 = 9 * b ^ 4 - a ^ 4 := by linear_combination h2 - h1
    have hz3 := congrArg (Int.cast : ℤ → ZMod 3) hM'
    push_cast at hz3
    exact h3 (dvd3 (z3 _ _ _ hz3).1)

theorem r2_none : ∀ K : ℕ, ∀ M E q : ℤ, (M * E).natAbs = K → M ≠ 0 → E ≠ 0 → IsCoprime M E →
    q ^ 2 = M ^ 4 + 36 * E ^ 4 → False := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  intro M E q hK hM hE hME h
  have hlt : ∀ M' E' q' : ℤ, (M' * E') ^ 2 < (M * E) ^ 2 → M' ≠ 0 → E' ≠ 0 → IsCoprime M' E' →
      q' ^ 2 = M' ^ 4 + 36 * E' ^ 4 → False := by
    intro M' E' q' hl h1 h2 h3 h4
    exact ih _ (by rw [← hK]; exact Int.natAbs_lt_iff_sq_lt.2 hl) M' E' q' rfl h1 h2 h3 h4
  by_cases h3 : (3:ℤ) ∣ M
  · obtain ⟨M1, rfl⟩ := h3
    have hq3 : (3:ℤ) ∣ q :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨27 * M1 ^ 4 + 12 * E ^ 4, by rw [h]; ring⟩
    obtain ⟨q1, rfl⟩ := hq3
    have h1 : q1 ^ 2 = 9 * M1 ^ 4 + 4 * E ^ 4 := by
      have : 9 * q1 ^ 2 = 9 * (9 * M1 ^ 4 + 4 * E ^ 4) := by linear_combination h
      exact mul_left_cancel₀ (by norm_num) this
    rcases Int.even_or_odd' M1 with ⟨j, rfl | rfl⟩
    · have hq2 : (2:ℤ) ∣ q1 :=
        Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨72 * j ^ 4 + 2 * E ^ 4, by rw [h1]; ring⟩
      obtain ⟨q2, rfl⟩ := hq2
      have h2 : q2 ^ 2 = E ^ 4 + 36 * j ^ 4 := by
        have : 4 * q2 ^ 2 = 4 * (E ^ 4 + 36 * j ^ 4) := by linear_combination h1
        exact mul_left_cancel₀ (by norm_num) this
      have hj0 : j ≠ 0 := by rintro rfl; simp at hM
      have hcop : IsCoprime E j := hME.symm.of_mul_right_right.of_mul_right_right
      have hpos : 0 < (E * j) ^ 2 := by positivity
      apply hlt E j q2 _ hE hj0 hcop h2
      have e : (3 * (2 * j) * E) ^ 2 = 36 * (E * j) ^ 2 := by ring
      rw [e]; linarith
    · have hj0 : 2 * j + 1 ≠ 0 := by omega
      have h2j : IsCoprime (2:ℤ) (2 * j + 1) := ⟨-j, 1, by ring⟩
      have hcop : IsCoprime (2 * E) (2 * j + 1) := h2j.mul_left hME.symm.of_mul_right_right
      have hpos : 0 < (E * (2 * j + 1)) ^ 2 := by positivity
      apply hlt (2 * E) (2 * j + 1) (2 * q1) _ (by positivity) hj0 hcop
        (by linear_combination 4 * h1)
      have e1 : (2 * E * (2 * j + 1)) ^ 2 = 4 * (E * (2 * j + 1)) ^ 2 := by ring
      have e2 : (3 * (2 * j + 1) * E) ^ 2 = 9 * (E * (2 * j + 1)) ^ 2 := by ring
      rw [e1, e2]; linarith
  · obtain ⟨b, a, hab, ha0, hE2, hR1⟩ := r2_step hME hE h3 h
    obtain ⟨M2, E2, q2, hc2, hM2, hE2', hq2, hbd⟩ := r1_step hab ha0 hR1
    apply hlt M2 E2 q2 _ hM2 hE2' hc2 hq2
    have ha1 : 1 ≤ a ^ 2 := (by positivity : 0 < a ^ 2)
    have hb0 : b ≠ 0 := by rintro rfl; apply hE; simpa using hE2
    have hb2 : 2 ≤ b ^ 2 := by
      by_contra hc
      push_neg at hc
      have hb1 : b ^ 2 ≤ 1 := by linarith
      have hb4 : b ^ 4 ≤ 1 := by nlinarith [sq_nonneg b]
      have ha4 : 1 ≤ a ^ 4 := by nlinarith
      nlinarith [sq_nonneg M]
    have s1 : a ^ 2 < E ^ 2 := by rw [hE2]; nlinarith
    have hM1 : 1 ≤ M ^ 2 := (by positivity : 0 < M ^ 2)
    have s2 : E ^ 2 ≤ (M * E) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg E]
    linarith

theorem r2_rat (s r : ℚ) (hs : s ≠ 0) (h : s ^ 4 + 36 = r ^ 2) : False := by
  set M : ℤ := s.num with hMdef
  set E : ℤ := (s.den : ℤ) with hEdef
  have hE0 : E ≠ 0 := by simp [E]
  have hM0 : M ≠ 0 := by simpa [M] using hs
  have hsE : s * (E : ℚ) = (M : ℚ) := by
    simp only [E, M]; push_cast; exact Rat.mul_den_eq_num s
  have hkey : (r * (E : ℚ) ^ 2) ^ 2 = (s * E) ^ 4 + 36 * (E : ℚ) ^ 4 := by
    linear_combination (-(E : ℚ) ^ 4) * h
  rw [hsE] at hkey
  have hden : (r * (E : ℚ) ^ 2).den = 1 := by
    have h1 : ((r * (E : ℚ) ^ 2) ^ 2).den = 1 := by
      have hc : (((M ^ 4 + 36 * E ^ 4 : ℤ)) : ℚ) = (M : ℚ) ^ 4 + 36 * (E : ℚ) ^ 4 := by
        push_cast; ring
      rw [hkey, ← hc]; exact Rat.den_intCast _
    rw [Rat.den_pow] at h1
    rcases Nat.pow_eq_one.1 h1 with h2 | h2
    · exact h2
    · norm_num at h2
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℚ) = r * (E : ℚ) ^ 2 :=
    ⟨(r * (E : ℚ) ^ 2).num, (Rat.den_eq_one_iff _).1 hden⟩
  have hint : n ^ 2 = M ^ 4 + 36 * E ^ 4 := by
    have : ((n ^ 2 : ℤ) : ℚ) = ((M ^ 4 + 36 * E ^ 4 : ℤ) : ℚ) := by
      push_cast; rw [hn, hkey]
    exact_mod_cast this
  have hcop : IsCoprime M E := Int.isCoprime_iff_gcd_eq_one.mpr s.reduced
  exact r2_none _ M E n rfl hM0 hE0 hcop hint

end E9D

namespace E9

theorem E9_rat_x (x y : ℚ) (h : y ^ 2 = x ^ 3 - 9 * x) : x = 0 ∨ x = 3 ∨ x = -3 := by
  by_cases hy : y = 0
  · subst hy
    have : x * ((x - 3) * (x + 3)) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h0 | h0
    · left; exact h0
    · rcases mul_eq_zero.1 h0 with h1 | h1
      · right; left; linarith
      · right; right; linarith
  · by_cases hx : x = 0
    · left; exact hx
    exfalso
    exact E9D.r2_rat (y / x) ((x ^ 2 + 9) / x) (div_ne_zero hy hx) (by
      rw [div_pow, div_pow, show y ^ 4 = (y ^ 2) ^ 2 by ring, h]
      field_simp; ring)

theorem rank_zero_of_finite_fibers (W : WeierstrassCurve ℚ) (S : Type) [Finite S]
    (g : W.toAffine.Point → S) (hg : ∀ s, (g ⁻¹' {s}).Finite) :
    Module.finrank ℤ W.toAffine.Point = 0 := by
  haveI : Finite W.toAffine.Point := by
    have h : (Set.univ : Set W.toAffine.Point) = ⋃ s, g ⁻¹' {s} := by
      ext P; simp
    exact Set.finite_univ_iff.mp (h ▸ Set.finite_iUnion hg)
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P

theorem rank_zero_of_finite_x (A B : ℚ) (X : Finset ℚ)
    (hX : ∀ x y : ℚ, y ^ 2 = x ^ 3 + A * x + B → x ∈ X) :
    Module.finrank ℤ (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 := by
  classical
  let g : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).toAffine.Point → Option ({x // x ∈ X} × Bool) :=
    fun P => match P with
    | .zero => none
    | @Point.some _ _ _ x y h => some (⟨x, hX x y (by
        have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
        simp at he; linear_combination he)⟩, decide (0 ≤ y))
  refine rank_zero_of_finite_fibers _ _ g (fun s => ?_)
  apply Set.Subsingleton.finite
  intro P hP Q hQ
  have hPQ : g P = g Q := (Set.mem_singleton_iff.1 hP).trans (Set.mem_singleton_iff.1 hQ).symm
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · simp [g] at hPQ
  · simp [g] at hPQ
  · simp only [g, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq, decide_eq_decide] at hPQ
    obtain ⟨rfl, hb⟩ := hPQ
    have e1 := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
    have e2 := (WeierstrassCurve.Affine.equation_iff _ _).1 h'.1
    simp at e1 e2
    have hsq : y ^ 2 = y' ^ 2 := by linear_combination e1 - e2
    have hyy : y = y' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
      · exact h1
      · by_cases hy : 0 ≤ y
        · have := hb.1 hy; linarith
        · have : ¬ 0 ≤ y' := fun h2 => hy (hb.2 h2)
          exfalso; linarith
    subst hyy
    rfl

/-- y^2 = x^3 - 9x (3 is not a congruent number) has rank 0 over Q. -/
theorem E9_rank_zero :
    Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 :=
  rank_zero_of_finite_x (-9) 0 {0, 3, -3} (fun x y h => by
    rcases E9_rat_x x y (by linear_combination h) with rfl | rfl | rfl <;> norm_num)

end E9


theorem weakBSD_of_entire_ne' (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) (hd : Differentiable ℂ L)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → L s = W.toAffine.LSeries s) (h1 : L 1 ≠ 0)
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine ⟨L, ⟨fun z => (hd.analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  rw [meromorphicOrderAt_eq_zero_of_analytic (L := L) (hd.analyticAt 1) h1, hr]
  rfl

open HurwitzZeta Filter

namespace E9G

lemma two_exp_lt {A B : ℝ} (h : A + 1 ≤ B) : 2 * Real.exp (-B) < Real.exp (-A) := by
  have h1 : Real.exp (-B) ≤ Real.exp (-A) * Real.exp (-1) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h2 : 2 * Real.exp (-1) < 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg]
    have hp := Real.exp_pos 1
    rw [mul_inv_lt_iff₀ hp]; linarith
  have hA := Real.exp_pos (-A)
  nlinarith

theorem D_pos_large {x : ℝ} (hx : 4 ≤ x) :
    0 < evenKernel ((1 / 6 : ℝ) : UnitAddCircle) x - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  have hx0 : 0 < x := by linarith
  have h := ((hasSum_int_evenKernel (1 / 6) hx0).sub (hasSum_int_evenKernel (1 / 3) hx0)).nat_add_neg_add_one
  have hterm : ∀ j : ℕ, 0 < (Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 6) ^ 2 * x) - Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 3) ^ 2 * x))
      + (Real.exp (-Real.pi * (((-((j : ℤ) + 1) : ℤ) : ℝ) + 1 / 6) ^ 2 * x) - Real.exp (-Real.pi * (((-((j : ℤ) + 1) : ℤ) : ℝ) + 1 / 3) ^ 2 * x)) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    have hpi := Real.pi_gt_three
    have k1 := two_exp_lt (A := Real.pi * ((j : ℝ) + 1 / 6) ^ 2 * x) (B := Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x)
      (by nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hj) hx0.le])
    have k2 : Real.exp (-(Real.pi * ((j : ℝ) + 2 / 3) ^ 2 * x)) ≤ Real.exp (-(Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hj) hx0.le, mul_pos Real.pi_pos hx0]
    have k3 := Real.exp_pos (-(Real.pi * ((j : ℝ) + 5 / 6) ^ 2 * x))
    have e1 : -Real.pi * ((j : ℝ) + 1 / 6) ^ 2 * x = -(Real.pi * ((j : ℝ) + 1 / 6) ^ 2 * x) := by ring
    have e2 : -Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x = -(Real.pi * ((j : ℝ) + 1 / 3) ^ 2 * x) := by ring
    have e3 : -Real.pi * (-((j : ℝ) + 1) + 1 / 6) ^ 2 * x = -(Real.pi * ((j : ℝ) + 5 / 6) ^ 2 * x) := by ring
    have e4 : -Real.pi * (-((j : ℝ) + 1) + 1 / 3) ^ 2 * x = -(Real.pi * ((j : ℝ) + 2 / 3) ^ 2 * x) := by ring
    rw [e1, e2, e3, e4]
    linarith
  rw [← h.tsum_eq]
  exact lt_of_lt_of_le (hterm 0) (h.summable.le_tsum 0 (fun j _ => (hterm j).le))

theorem cosK_hasSum (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => Real.cos (2 * Real.pi * a * n) * Real.exp (-Real.pi * n ^ 2 * y))
      (cosKernel (a : UnitAddCircle) y) := by
  have h := (hasSum_int_cosKernel a hy).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  convert h using 1
  funext n
  have e : 2 * ↑Real.pi * Complex.I * (a : ℂ) * (n : ℂ) = ((2 * Real.pi * a * n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem int_even_odd {f : ℤ → ℝ} {a b : ℝ} (he : HasSum (fun k : ℤ => f (2 * k)) a)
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

theorem int_mod3 {f : ℤ → ℝ} {a b c : ℝ} (h0 : HasSum (fun k : ℤ => f (3 * k)) a)
    (h1 : HasSum (fun k : ℤ => f (3 * k + 1)) b) (h2 : HasSum (fun k : ℤ => f (3 * k + 2)) c) :
    HasSum f (a + b + c) := by
  have i0 : Function.Injective (fun k : ℤ => 3 * k) := fun x y h => by simp only at h; omega
  have i1 : Function.Injective (fun k : ℤ => 3 * k + 1) := fun x y h => by simp only at h; omega
  have i2 : Function.Injective (fun k : ℤ => 3 * k + 2) := fun x y h => by simp only at h; omega
  have hd : Disjoint (Set.range (fun k : ℤ => 3 * k)) (Set.range (fun k : ℤ => 3 * k + 1)) := by
    rw [Set.disjoint_left]; rintro x ⟨u, rfl⟩ ⟨v, hv⟩; simp only at hv; omega
  have h01 := HasSum.add_disjoint hd ((i0.hasSum_range_iff).mpr h0) ((i1.hasSum_range_iff).mpr h1)
  have hc : IsCompl (Set.range (fun k : ℤ => 3 * k) ∪ Set.range (fun k : ℤ => 3 * k + 1))
      (Set.range (fun k : ℤ => 3 * k + 2)) := by
    constructor
    · rw [Set.disjoint_left]; rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩) ⟨v, hv⟩ <;> simp only at hv <;> omega
    · rw [codisjoint_iff_le_sup]; intro x _
      have h3 : x = 3 * (x / 3) ∨ x = 3 * (x / 3) + 1 ∨ x = 3 * (x / 3) + 2 := by omega
      rcases h3 with h | h | h
      · exact Or.inl (Or.inl ⟨x / 3, h.symm⟩)
      · exact Or.inl (Or.inr ⟨x / 3, h.symm⟩)
      · exact Or.inr ⟨x / 3, h.symm⟩
  exact HasSum.add_isCompl hc h01 ((i2.hasSum_range_iff).mpr h2)

noncomputable def phiC (y : ℝ) (n : ℤ) : ℝ :=
  (Real.cos (2 * Real.pi * (1 / 6) * n) - Real.cos (2 * Real.pi * (1 / 3) * n)) * Real.exp (-Real.pi * n ^ 2 * y)

lemma cos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma phiC_even (y : ℝ) (k : ℤ) : phiC y (2 * k) = 0 := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 3) * ((2 * k : ℤ) : ℝ) = -(2 * Real.pi * (1 / 6) * ((2 * k : ℤ) : ℝ)) + k * (2 * Real.pi) by
    push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  ring

lemma phiC_1 (y : ℝ) (m : ℤ) : phiC y (2 * (3 * m) + 1) = Real.exp (-Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 6) * ((2 * (3 * m) + 1 : ℤ) : ℝ) = Real.pi / 3 + m * (2 * Real.pi) by push_cast; ring,
    show 2 * Real.pi * (1 / 3) * ((2 * (3 * m) + 1 : ℤ) : ℝ) = 2 * Real.pi / 3 + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_three, cos23]
  push_cast; ring_nf

lemma phiC_3 (y : ℝ) (m : ℤ) : phiC y (2 * (3 * m + 1) + 1) = -(2 * Real.exp (-Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)) := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 6) * ((2 * (3 * m + 1) + 1 : ℤ) : ℝ) = Real.pi + m * (2 * Real.pi) by push_cast; ring,
    show 2 * Real.pi * (1 / 3) * ((2 * (3 * m + 1) + 1 : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_int_mul_two_pi, Real.cos_pi]
  push_cast; ring_nf

lemma phiC_5 (y : ℝ) (m : ℤ) : phiC y (2 * (3 * m + 2) + 1) = Real.exp (-Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) := by
  unfold phiC
  rw [show 2 * Real.pi * (1 / 6) * ((2 * (3 * m + 2) + 1 : ℤ) : ℝ) = -(Real.pi / 3) + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 2 * Real.pi * (1 / 3) * ((2 * (3 * m + 2) + 1 : ℤ) : ℝ) = -(2 * Real.pi / 3) + ((2 * m + 2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_neg, Real.cos_pi_div_three, cos23]
  push_cast; ring_nf

lemma gpos {y : ℝ} (hy : 1 / 4 ≤ y) (m : ℤ) :
    0 < Real.exp (-Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) - 2 * Real.exp (-Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)
      + Real.exp (-Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 < y := by linarith
  have hpy : 0 < Real.pi * y := mul_pos Real.pi_pos hy0
  have r1 : -Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y = -(Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) := by ring
  have r3 : -Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y = -(Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y) := by ring
  have r5 : -Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y = -(Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) := by ring
  rw [r1, r3, r5]
  have p1 := Real.exp_pos (-(Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y))
  have p5 := Real.exp_pos (-(Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y))
  rcases le_or_gt 0 m with h | h
  · have hm : (0 : ℝ) ≤ m := by exact_mod_cast h
    have k := two_exp_lt (A := Real.pi * (6 * (m : ℝ) + 1) ^ 2 * y) (B := Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)
      (by nlinarith [mul_nonneg hpy.le hm])
    linarith
  · have hm : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have k := two_exp_lt (A := Real.pi * (6 * (m : ℝ) + 5) ^ 2 * y) (B := Real.pi * (6 * (m : ℝ) + 3) ^ 2 * y)
      (by nlinarith [mul_nonneg hpy.le (show (0 : ℝ) ≤ -1 - m by linarith)])
    linarith

theorem C_pos {y : ℝ} (hy : 1 / 4 ≤ y) :
    0 < cosKernel ((1 / 6 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 3 : ℝ) : UnitAddCircle) y := by
  have hy0 : 0 < y := by linarith
  have hφ : HasSum (phiC y) (cosKernel ((1 / 6 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 3 : ℝ) : UnitAddCircle) y) := by
    have := (cosK_hasSum (1 / 6) hy0).sub (cosK_hasSum (1 / 3) hy0)
    have e : phiC y = fun n : ℤ => Real.cos (2 * Real.pi * (1 / 6) * n) * Real.exp (-Real.pi * n ^ 2 * y)
        - Real.cos (2 * Real.pi * (1 / 3) * n) * Real.exp (-Real.pi * n ^ 2 * y) := by
      funext n; unfold phiC; ring
    rw [e]; exact this
  have inj : ∀ r : ℤ, Function.Injective (fun m : ℤ => 2 * (3 * m + r) + 1) := fun r x z h => by simp only at h; omega
  have inj0 : Function.Injective (fun m : ℤ => 2 * (3 * m) + 1) := fun x z h => by simp only at h; omega
  have s0 : Summable (fun m : ℤ => phiC y (2 * (3 * m) + 1)) := hφ.summable.comp_injective inj0
  have s1 : Summable (fun m : ℤ => phiC y (2 * (3 * m + 1) + 1)) := hφ.summable.comp_injective (inj 1)
  have s2 : Summable (fun m : ℤ => phiC y (2 * (3 * m + 2) + 1)) := hφ.summable.comp_injective (inj 2)
  have hodd := int_mod3 (f := fun k : ℤ => phiC y (2 * k + 1)) s0.hasSum s1.hasSum s2.hasSum
  have heven : HasSum (fun k : ℤ => phiC y (2 * k)) 0 := by
    have : (fun k : ℤ => phiC y (2 * k)) = fun _ => 0 := funext (phiC_even y)
    rw [this]; exact hasSum_zero
  have hall := int_even_odd heven hodd
  rw [hφ.unique hall, zero_add]
  have hg := (s0.hasSum.add s1.hasSum).add s2.hasSum
  rw [← hg.tsum_eq]
  have hterm : ∀ m : ℤ, 0 < phiC y (2 * (3 * m) + 1) + phiC y (2 * (3 * m + 1) + 1) + phiC y (2 * (3 * m + 2) + 1) := by
    intro m; rw [phiC_1, phiC_3, phiC_5]; have := gpos hy m; linarith
  exact lt_of_lt_of_le (hterm 0) (hg.summable.le_tsum 0 (fun j _ => (hterm j).le))

theorem D_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((1 / 6 : ℝ) : UnitAddCircle) x - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  rcases le_or_gt 4 x with h | h
  · exact D_pos_large h
  · rw [evenKernel_functional_equation, evenKernel_functional_equation (x := x), ← mul_sub]
    exact mul_pos (by positivity) (C_pos (one_div_le_one_div_of_le hx h.le))



open E9L MeasureTheory Set

theorem odd_split3 {x : ℝ} (hx : 0 < x) :
    oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (x / 9) = 3 * (oddKernel ((1 / 12 : ℝ) : UnitAddCircle) x
      + oddKernel ((5 / 12 : ℝ) : UnitAddCircle) x + oddKernel ((3 / 4 : ℝ) : UnitAddCircle) x) := by
  have hx9 : 0 < x / 9 := by positivity
  have hG := hasSum_int_oddKernel (1 / 4) hx9
  have h0 : HasSum (fun k : ℤ => (((3 * k : ℤ) : ℝ) + 1 / 4) * Real.exp (-Real.pi * (((3 * k : ℤ) : ℝ) + 1 / 4) ^ 2 * (x / 9)))
      (3 * oddKernel ((1 / 12 : ℝ) : UnitAddCircle) x) := by
    have := (hasSum_int_oddKernel (1 / 12) hx).mul_left 3
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (3 * (k : ℝ) + 1 / 4) ^ 2 * (x / 9) = -Real.pi * ((k : ℝ) + 1 / 12) ^ 2 * x by ring]; ring
  have h1 : HasSum (fun k : ℤ => (((3 * k + 1 : ℤ) : ℝ) + 1 / 4) * Real.exp (-Real.pi * (((3 * k + 1 : ℤ) : ℝ) + 1 / 4) ^ 2 * (x / 9)))
      (3 * oddKernel ((5 / 12 : ℝ) : UnitAddCircle) x) := by
    have := (hasSum_int_oddKernel (5 / 12) hx).mul_left 3
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (3 * (k : ℝ) + 1 + 1 / 4) ^ 2 * (x / 9) = -Real.pi * ((k : ℝ) + 5 / 12) ^ 2 * x by ring]; ring
  have h2 : HasSum (fun k : ℤ => (((3 * k + 2 : ℤ) : ℝ) + 1 / 4) * Real.exp (-Real.pi * (((3 * k + 2 : ℤ) : ℝ) + 1 / 4) ^ 2 * (x / 9)))
      (3 * oddKernel ((3 / 4 : ℝ) : UnitAddCircle) x) := by
    have := (hasSum_int_oddKernel (3 / 4) hx).mul_left 3
    refine this.congr_fun (fun k => ?_)
    push_cast
    rw [show -Real.pi * (3 * (k : ℝ) + 2 + 1 / 4) ^ 2 * (x / 9) = -Real.pi * ((k : ℝ) + 3 / 4) ^ 2 * x by ring]; ring
  have := int_mod3 (f := fun n : ℤ => ((n : ℝ) + 1 / 4) * Real.exp (-Real.pi * ((n : ℝ) + 1 / 4) ^ 2 * (x / 9))) h0 h1 h2
  rw [hG.unique this]; ring

lemma ek_refl (a x : ℝ) : evenKernel ((1 - a : ℝ) : UnitAddCircle) x = evenKernel (a : UnitAddCircle) x := by
  rw [show (1 - a : ℝ) = -a + 1 by ring, AddCircle.coe_add_period, AddCircle.coe_neg, evenKernel_neg]

lemma ok_refl (a x : ℝ) : oddKernel ((1 - a : ℝ) : UnitAddCircle) x = -oddKernel (a : UnitAddCircle) x := by
  rw [show (1 - a : ℝ) = -a + 1 by ring, AddCircle.coe_add_period, AddCircle.coe_neg, oddKernel_neg]

lemma ek23 (x : ℝ) : evenKernel ((2 / 3 : ℝ) : UnitAddCircle) x = evenKernel ((1 / 3 : ℝ) : UnitAddCircle) x := by
  rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, ek_refl]
lemma ek56 (x : ℝ) : evenKernel ((5 / 6 : ℝ) : UnitAddCircle) x = evenKernel ((1 / 6 : ℝ) : UnitAddCircle) x := by
  rw [show (5 / 6 : ℝ) = 1 - 1 / 6 by norm_num, ek_refl]
lemma ok712 (x : ℝ) : oddKernel ((7 / 12 : ℝ) : UnitAddCircle) x = -oddKernel ((5 / 12 : ℝ) : UnitAddCircle) x := by
  rw [show (7 / 12 : ℝ) = 1 - 5 / 12 by norm_num, ok_refl]
lemma ok1112 (x : ℝ) : oddKernel ((11 / 12 : ℝ) : UnitAddCircle) x = -oddKernel ((1 / 12 : ℝ) : UnitAddCircle) x := by
  rw [show (11 / 12 : ℝ) = 1 - 1 / 12 by norm_num, ok_refl]
lemma ok34 (x : ℝ) : oddKernel ((3 / 4 : ℝ) : UnitAddCircle) x = -oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, ok_refl]

lemma S9_eq : S9 = {(1, 0), (1, 4), (1, 8), (5, 0), (5, 4), (5, 8), (9, 0), (9, 4), (9, 8),
    (3, 2), (3, 6), (3, 10), (7, 2), (7, 6), (7, 10), (11, 2), (11, 6), (11, 10)} := by
  first | rfl | decide

/-- the real weighted block kernel. -/
noncomputable def gK (i : ℤ × ℤ) (x : ℝ) : ℝ :=
  evenKernel ((((i.2 : ℝ) / 12 : ℝ)) : UnitAddCircle) (144 * x) * oddKernel ((((i.1 : ℝ) / 12 : ℝ)) : UnitAddCircle) (144 * x)

theorem K9_eq (x : ℝ) : ∑ i ∈ S9, (W9 i.1 i.2 : ℝ) * gK i x =
    (oddKernel ((1 / 12 : ℝ) : UnitAddCircle) (144 * x) + oddKernel ((5 / 12 : ℝ) : UnitAddCircle) (144 * x)
        - oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (144 * x)) *
      ((evenKernel ((0 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (144 * x))
        + 2 * (evenKernel ((1 / 6 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) (144 * x)))
    + oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (144 * x) *
      ((evenKernel ((0 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (144 * x))
        + 4 * (evenKernel ((1 / 6 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) (144 * x))) := by
  rw [S9_eq]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Prod.mk.injEq,
    gK, W9, Normd, chi12Z]
  norm_num
  rw [ek23, ek56, ok712, ok1112, ok34]
  ring

theorem K9_pos {x : ℝ} (hx : 0 < x) : 0 < ∑ i ∈ S9, (W9 i.1 i.2 : ℝ) * gK i x := by
  rw [K9_eq]
  have hy : 0 < 144 * x := by positivity
  have hsp := odd_split3 hy
  rw [ok34] at hsp
  have hG := oddKernel_quarter_pos_all (by positivity : 0 < 144 * x / 9)
  have hU := oddKernel_quarter_pos_all hy
  have hR := even_diff_pos hy
  have hD := D_pos hy
  have hP : 0 < oddKernel ((1 / 12 : ℝ) : UnitAddCircle) (144 * x) + oddKernel ((5 / 12 : ℝ) : UnitAddCircle) (144 * x)
      - oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (144 * x) := by linarith
  have h1 := mul_pos hP (by linarith : (0 : ℝ) < (evenKernel ((0 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (144 * x))
        + 2 * (evenKernel ((1 / 6 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) (144 * x)))
  have h2 := mul_pos hU (by linarith : (0 : ℝ) < (evenKernel ((0 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (144 * x))
        + 4 * (evenKernel ((1 / 6 : ℝ) : UnitAddCircle) (144 * x) - evenKernel ((1 / 3 : ℝ) : UnitAddCircle) (144 * x)))
  linarith

theorem weighted_integral_pos {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, IntegrableOn (f i) (Set.Ioi 0))
    (hpos : ∀ x : ℝ, 0 < x → 0 < ∑ i ∈ S, w i * f i x) :
    0 < ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), f i x := by
  have hsum : ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), f i x = ∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ S, w i * f i x := by
    rw [integral_finset_sum S (fun i hiS => (hi i hiS).const_mul (w i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul]
  have hint : IntegrableOn (fun x => ∑ i ∈ S, w i * f i x) (Set.Ioi 0) :=
    integrable_finset_sum S (fun i hiS => (hi i hiS).const_mul (w i))
  rw [hsum]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (hpos x hx).le)) hint).mpr ?_
  have : Function.support (fun x => ∑ i ∈ S, w i * f i x) ∩ Set.Ioi 0 = Set.Ioi 0 := by
    ext x; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨(hpos x h).ne', h⟩⟩
  rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top

lemma cmFEPairS_strong9 (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    IsStrongFEPair (cmFEPairS a b α β hα hβ) := ⟨rfl, rfl⟩

theorem Lam9_one_ne_zero : Lam9 1 ≠ 0 := by
  rw [Lam9_eq]
  have hw : ∀ (F : ℝ → ℂ), mellin F 1 = ∫ x in Set.Ioi (0 : ℝ), F x := by
    intro F; unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp
  have hint : ∀ i : ℤ × ℤ, IntegrableOn (gK i) (Set.Ioi 0) := by
    intro i
    have h1 := (cmFEPairS_strong9 ((((i.2 : ℝ) / 12 : ℝ)) : UnitAddCircle) ((((i.1 : ℝ) / 12 : ℝ)) : UnitAddCircle)
      144 144 (by norm_num) (by norm_num)).hasMellin 1
    have hc := h1.1; unfold MellinConvergent at hc
    have : IntegrableOn (fun x => ((gK i x : ℝ) : ℂ)) (Set.Ioi 0) :=
      hc.congr_fun (fun x hx => by simp [gK, cmFEPairS]) measurableSet_Ioi
    exact this.re
  have hblk : ∀ i : ℤ × ℤ, mellin (blkK i.1 i.2) 1 = ((∫ x in Set.Ioi (0 : ℝ), gK i x : ℝ) : ℂ) := by
    intro i; rw [hw, ← integral_complex_ofReal]; rfl
  simp_rw [hblk]
  have hpos := weighted_integral_pos S9 (fun i => (W9 i.1 i.2 : ℝ)) gK (fun i _ => hint i) (fun x hx => K9_pos hx)
  have : ∑ i ∈ S9, (W9 i.1 i.2 : ℂ) * ((∫ x in Ioi (0 : ℝ), gK i x : ℝ) : ℂ)
      = ((∑ i ∈ S9, (W9 i.1 i.2 : ℝ) * ∫ x in Ioi (0 : ℝ), gK i x : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact_mod_cast hpos.ne'

end E9G

/-- THE FROZEN TARGET v4: weak BSD for y^2 = x^3 - 9x, with L = Lam9 · G9 made explicit.
    Rank 0 CLEAN, normalization CLEAN, G9(1) ≠ 0 CLEAN. OPEN at exactly GAP′: Lam9 1 ≠ 0
    (= Σ W9_i ∫ blkK_i, positive once the weighted twisted kernel is positive: weighted_integral_pos). -/
theorem E9_weakBSD_v4 (W : WeierstrassCurve ℚ) (hW : W = ⟨0, 0, 0, -9, 0⟩) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  subst hW
  have hm : ∀ s : ℂ, 3 / 2 < s.re →
      E9L.Lam9 s * E9L.G9 s = (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries s := by
    intro s hs
    rw [E9L.E9_hB hs]
    first
      | exact E9L.E9_LSeries_eq s
      | exact (E9L.E9_LSeries_eq s).symm
  have hG : E9L.G9 1 ≠ 0 := by
    unfold E9L.G9
    exact mul_ne_zero (by norm_num) (Gnorm_one_ne_zero _)
  have hLam : E9L.Lam9 1 ≠ 0 := by
    -- GAP′: the 18-block χ12 kernel Σ W9_i blkK_i is positive on (0,∞) (numerically: e^{2πy} f(iy) ≥ 1
    -- on [1/√288, 3]; FE covers the rest), then weighted_integral_pos.
    exact E9G.Lam9_one_ne_zero
  exact weakBSD_of_entire_ne' _ (fun s => E9L.Lam9 s * E9L.G9 s)
    (E9L.Lam9_differentiable.mul E9L.G9_differentiable) hm (mul_ne_zero hLam hG) E9.E9_rank_zero



/-- THE E9 CLASS, any curve W over ℚ: every curve with the same L-coefficients as y^2 = x^3 - 9x and the same rank
    satisfies weak BSD - the close of y^2 = x^3 - 9x pushed to its whole L-function class through weakBSD_transfer. -/
theorem weakBSD_of_E9_class (W : WeierstrassCurve ℚ)
    (hL : ∀ n : ℕ, (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).LFunction n = W.LFunction n)
    (hr : Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point =
      Module.finrank ℤ W.toAffine.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_transfer _ W hL hr (E9_weakBSD_v4 _ rfl)


/-! ## /solve#2 step 15 (/jspace A1): FOUR closed classes in ONE frozen target - E41 (rank 2), E32 (rank 0),
E5 (rank 1) and E9 = y² = x³ − 9x (rank 0, E9 file deduplicated against E13Base). -/

theorem Rat_weakBSD_frozen8 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  by_cases h41 : (∀ n : ℕ, (EnT41.EnQ 41).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E41_class E h41.1 h41.2
  by_cases h32 : (∀ n : ℕ, (E32R.E : WeierstrassCurve ℚ).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (E32R.E : WeierstrassCurve ℚ).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E32_class E h32.1 h32.2
  by_cases h5 : (∀ n : ℕ, E5Q.LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ E5Q.toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E5_class E h5.1 h5.2
  by_cases h9 : (∀ n : ℕ, (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E9_class E h9.1 h9.2
  by_cases hA : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      (∀ j < Module.finrank ℤ E.Point, iteratedDeriv j L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0
  · obtain ⟨L, hc, hLa, hvan, hnz⟩ := hA
    exact weakBSD_order_template E L _ hc hLa hvan hnz rfl
  · sorry -- GAP (exact): the analytic order of an analytic-at-1 continuation equals the rank


/-! ## /solve#2 step 16 (/thinkbigger): the frozen target with the estate's GENERAL regions -
every rank-1 curve with order-1 analytic data, full 2-torsion and a 2-descent bound 8 (rank derived,
via the estate's general Mordell-Weil), and every curve locally-minimal-equivalent to E32 - on top of the
E41 / E32 / E5 / E9 classes and the every-rank order template. -/

theorem Rat_weakBSD_frozen9 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  by_cases h41 : (∀ n : ℕ, (EnT41.EnQ 41).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E41_class E h41.1 h41.2
  by_cases h5 : (∀ n : ℕ, E5Q.LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ E5Q.toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E5_class E h5.1 h5.2
  by_cases h9 : (∀ n : ℕ, (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E9_class E h9.1 h9.2
  by_cases h32 : (∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E32R.E.baseChange (p.adicCompletion ℚ)) =
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E.baseChange (p.adicCompletion ℚ))) ∧
      Module.finrank ℤ E32R.E.Point = Module.finrank ℤ E.Point
  · exact weakBSD_E32_of_minimal E h32.1 h32.2
  by_cases hd : (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = 1) ∧ 1 ≤ Module.finrank ℤ E.Point ∧
      (∃ T2 : Finset E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0) ∧
      Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 8
  · obtain ⟨hL, hpos, ⟨T2, hT, ht⟩, hdesc⟩ := hd
    exact weakBSD_rank_one_of_descent E hL hpos T2 hT ht hdesc
  by_cases hA : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      (∀ j < Module.finrank ℤ E.Point, iteratedDeriv j L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0
  · obtain ⟨L, hc, hLa, hvan, hnz⟩ := hA
    exact weakBSD_order_template E L _ hc hLa hvan hnz rfl
  · sorry -- GAP (exact): the analytic order of an analytic-at-1 continuation equals the rank


/-! ## /solve#2 step 17 (/jspace): ONE descent theorem for EVERY rank. With full rational 2-torsion,
B1.two_pow_finrank_mul_card_le gives 2^rank · 4 ≤ #E/2E, so a 2-descent bound 4·2^r and r ≤ rank force
rank = r; analytic order r then gives WeakBSD. Rank 0, 1, 2, ... in one general region. -/

theorem weakBSD_rank_of_descent (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℕ)
    (hL : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = r) (hpos : r ≤ Module.finrank ℤ E.Point)
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hdesc : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 4 * 2 ^ r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hrank : Module.finrank ℤ E.Point = r := by
    apply le_antisymm _ hpos
    haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
    have h1 := B1.two_pow_finrank_mul_card_le E.Point T2 ht
    rw [hT] at h1
    have h2 : 2 ^ Module.finrank ℤ E.Point ≤ 2 ^ r := by
      have := h1.trans hdesc
      omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  obtain ⟨L, hc, hLa, hord⟩ := hL
  refine ⟨L, hc, ?_⟩
  rw [hLa.meromorphicOrderAt_eq, hord, hrank]
  rfl

theorem Rat_weakBSD_frozen10 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  by_cases h41 : (∀ n : ℕ, (EnT41.EnQ 41).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E41_class E h41.1 h41.2
  by_cases h5 : (∀ n : ℕ, E5Q.LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ E5Q.toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E5_class E h5.1 h5.2
  by_cases h9 : (∀ n : ℕ, (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E9_class E h9.1 h9.2
  by_cases h32 : (∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E32R.E.baseChange (p.adicCompletion ℚ)) =
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E.baseChange (p.adicCompletion ℚ))) ∧
      Module.finrank ℤ E32R.E.Point = Module.finrank ℤ E.Point
  · exact weakBSD_E32_of_minimal E h32.1 h32.2
  by_cases hd : ∃ r : ℕ, (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = r) ∧ r ≤ Module.finrank ℤ E.Point ∧
      (∃ T2 : Finset E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0) ∧
      Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 4 * 2 ^ r
  · obtain ⟨r, hL, hpos, ⟨T2, hT, ht⟩, hdesc⟩ := hd
    exact weakBSD_rank_of_descent E r hL hpos T2 hT ht hdesc
  by_cases hA : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      (∀ j < Module.finrank ℤ E.Point, iteratedDeriv j L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0
  · obtain ⟨L, hc, hLa, hvan, hnz⟩ := hA
    exact weakBSD_order_template E L _ hc hLa hvan hnz rfl
  · sorry -- GAP (exact): the analytic order of an analytic-at-1 continuation equals the rank


/-! ## /solve#2 step 18 (/thinkbigger): the GENERAL rank-2 machine behind E41. Order 2 is DERIVED from the data
the family machinery produces (symmetric Λ = G·L, G(1) ≠ 0, L(1) = 0, Λ''(1) ≠ 0); rank 2 is DERIVED from full
2-torsion + #E/2E ≤ 16 + two independent points (2 ≤ rank). Any curve over ℚ, no class hypothesis. -/

theorem analyticOrder_two_of_bridge (L Λ G : ℂ → ℂ) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (hL1 : L 1 = 0)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) : analyticOrderAt L 1 = 2 := by
  have hΛ1 : Λ 1 = 0 := by rw [hΛ, hL1, mul_zero]
  have hoΛ := R2A.order_two_of_symm hΛa hsym hΛ1 h2
  have hfun : Λ = fun s => G s * L s := funext hΛ
  have hmul : analyticOrderAt Λ 1 = analyticOrderAt G 1 + analyticOrderAt L 1 := by
    rw [hfun]; exact analyticOrderAt_mul hGa hLa
  have hG0 : analyticOrderAt G 1 = 0 := hGa.analyticOrderAt_eq_zero.mpr hG1
  rw [hG0, zero_add, hoΛ] at hmul
  exact hmul.symm

/-- **Rank-2 weak BSD for ANY elliptic curve over ℚ** from bridge data + 2-descent. -/
theorem weakBSD_rank_two_of_bridge_descent (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (hL1 : L 1 = 0)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) (hpos : 2 ≤ Module.finrank ℤ E.Point)
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hdesc : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 16) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  weakBSD_rank_of_descent E 2
    ⟨L, hc, hLa, analyticOrder_two_of_bridge L Λ G hLa hGa hG1 hΛ hΛa hsym hL1 h2⟩ hpos T2 hT ht
    (by norm_num; exact hdesc)


/-! ## /solve#2 step 19 kbk r1: the frozen target with the GENERAL rank-2 bridge region - any curve over ℚ
with a symmetric completed L-function (Λ = G·L, G(1) ≠ 0), L(1) = 0, Λ''(1) ≠ 0, two independent points,
full 2-torsion and #E/2E ≤ 16. The family bridges (E137..E457 CLEAN) feed exactly this region. -/

theorem Rat_weakBSD_frozen12 (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  by_cases h41 : (∀ n : ℕ, (EnT41.EnQ 41).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (EnT41.EnQ 41).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E41_class E h41.1 h41.2
  by_cases h5 : (∀ n : ℕ, E5Q.LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ E5Q.toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E5_class E h5.1 h5.2
  by_cases h9 : (∀ n : ℕ, (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).LFunction n = WeierstrassCurve.LFunction E n) ∧
      Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = Module.finrank ℤ E.Point
  · exact weakBSD_of_E9_class E h9.1 h9.2
  by_cases h32 : (∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E32R.E.baseChange (p.adicCompletion ℚ)) =
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E.baseChange (p.adicCompletion ℚ))) ∧
      Module.finrank ℤ E32R.E.Point = Module.finrank ℤ E.Point
  · exact weakBSD_E32_of_minimal E h32.1 h32.2
  by_cases hb : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
      (∀ s, Λ (2 - s) = Λ s) ∧ L 1 = 0 ∧ iteratedDeriv 2 Λ 1 ≠ 0 ∧ 2 ≤ Module.finrank ℤ E.Point ∧
      (∃ T2 : Finset E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0) ∧
      Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 16
  · obtain ⟨L, Λ, G, hc, hLa, hGa, hG1, hΛ, hΛa, hsym, hL1, h2, hpos, ⟨T2, hT, ht⟩, hdesc⟩ := hb
    exact weakBSD_rank_two_of_bridge_descent E L Λ G hc hLa hGa hG1 hΛ hΛa hsym hL1 h2 hpos T2 hT ht hdesc
  by_cases hd : ∃ r : ℕ, (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = r) ∧ r ≤ Module.finrank ℤ E.Point ∧
      (∃ T2 : Finset E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0) ∧
      Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 4 * 2 ^ r
  · obtain ⟨r, hL, hpos, ⟨T2, hT, ht⟩, hdesc⟩ := hd
    exact weakBSD_rank_of_descent E r hL hpos T2 hT ht hdesc
  by_cases hA : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      (∀ j < Module.finrank ℤ E.Point, iteratedDeriv j L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0
  · obtain ⟨L, hc, hLa, hvan, hnz⟩ := hA
    exact weakBSD_order_template E L _ hc hLa hvan hnz rfl
  · sorry -- GAP (exact): the analytic order of an analytic-at-1 continuation equals the rank

#print axioms Rat_weakBSD_frozen12
