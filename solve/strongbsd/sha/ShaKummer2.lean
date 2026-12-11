import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.MordellWeil

/-!
# Sha campaign, step 2a: every point over an algebraically closed field is twice a point

The Kummer map E(K)/N → H¹(G_K, E[N]) needs N-divisibility of E(K̄). Mathlib does not yet link its
division polynomials to multiplication by n (an open TODO there), so the general case waits on that
formula. For N = 2 the halving equation is explicit: x(2Q) = (x⁴ − b₄x² − 2b₆x − b₈)/(4x³ + b₂x² +
2b₄x + b₆) (Stoll's port), so solving a quartic and then a quadratic in an algebraically closed
field gives Q.

Inventor: Jared Wilder.
-/

namespace FullBSDSha

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-- **Every point of an elliptic curve over an algebraically closed field is twice a point.** -/
theorem exists_two_smul_eq {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
    (W : Affine F) [W.IsElliptic] (P : W.Point) : ∃ Q : W.Point, 2 • Q = P := by
  cases P with
  | zero => exact ⟨0, smul_zero _⟩
  | some x0 y0 h0 =>
    -- the x-coordinate: a root of N(x) − x₀ D(x), a monic quartic
    let R : F[X] := X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈ -
      C x0 * (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆)
    have hRdeg : R.natDegree = 4 := by simp only [R]; compute_degree!
    obtain ⟨x1, hx1⟩ := IsAlgClosed.exists_root R
      (Polynomial.degree_ne_of_natDegree_ne (by rw [hRdeg]; norm_num))
    -- the y-coordinate: a root of the Weierstrass equation at x₁, a monic quadratic
    let S : F[X] := X ^ 2 + C (W.a₁ * x1 + W.a₃) * X -
      C (x1 ^ 3 + W.a₂ * x1 ^ 2 + W.a₄ * x1 + W.a₆)
    have hSdeg : S.natDegree = 2 := by simp only [S]; compute_degree!
    obtain ⟨y1, hy1⟩ := IsAlgClosed.exists_root S
      (Polynomial.degree_ne_of_natDegree_ne (by rw [hSdeg]; norm_num))
    simp only [R, S, IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx1 hy1
    have heq : W.Equation x1 y1 := by
      rw [equation_iff]; linear_combination hy1
    have hns : W.Nonsingular x1 y1 := equation_iff_nonsingular.mp heq
    have hD : 4 * x1 ^ 3 + W.b₂ * x1 ^ 2 + 2 * W.b₄ * x1 + W.b₆ ≠ 0 := by
      intro hD
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero hns with h | h
      · exact h hD
      · apply h; linear_combination hx1 + x0 * hD
    have hy : y1 ≠ W.negY x1 y1 := fun h => hD ((den_duplication_eq_zero_iff heq).mpr h)
    have hx : W.addX x1 x1 (W.slope x1 x1 y1 y1) = x0 := by
      rw [addX_self_of_Y_ne heq hy, div_eq_iff hD]
      linear_combination hx1
    have hns2 := nonsingular_add hns hns fun hxy => hy hxy.right
    have h2 : 2 • (Point.some x1 y1 hns) = Point.some _ _ hns2 := by
      rw [two_nsmul, Point.add_self_of_Y_ne hy]
    rcases Y_eq_of_X_eq hns2.left h0.left hx with hY | hY
    · refine ⟨Point.some x1 y1 hns, ?_⟩
      rw [h2, Point.some.injEq]
      exact ⟨hx, hY⟩
    · refine ⟨-Point.some x1 y1 hns, ?_⟩
      rw [smul_neg, h2, Point.neg_some, Point.some.injEq]
      refine ⟨hx, ?_⟩
      rw [hY, hx, negY_negY]

/-! ## The Kummer cocycle, algebraically

For a group G acting on an abelian group M, an invariant P and any Q with N•Q = P, the map
σ ↦ σ•Q − Q is a crossed homomorphism with values in M[N]; it is principal *inside M[N]* exactly
when P ∈ N•(M^G). This is the injectivity of E(K)/N → H¹(G_K, E[N]) once M = E(K̄). -/

section Kummer

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- The Kummer cocycle of Q. -/
def kummer (Q : M) : G → M := fun σ => σ • Q - Q

theorem kummer_crossed (Q : M) (σ τ : G) :
    kummer Q (σ * τ) = kummer Q σ + σ • kummer Q τ := by
  simp only [kummer, mul_smul, smul_sub]; abel

theorem kummer_add (Q Q' : M) (σ : G) : kummer (Q + Q') σ = kummer Q σ + kummer Q' σ := by
  simp only [kummer, smul_add]; abel

theorem kummer_torsion (n : ℕ) {P Q : M} (hP : ∀ σ : G, σ • P = P) (hQ : n • Q = P) (σ : G) :
    n • kummer Q σ = 0 := by
  simp only [kummer, smul_sub, smul_comm n σ Q, hQ, hP, sub_self]

/-- **Kummer kernel**: the cocycle of Q is principal with an N-torsion witness iff P = N•R for an
invariant R. -/
theorem kummer_principal_iff (n : ℕ) {P Q : M} (hQ : n • Q = P) :
    (∃ T : M, n • T = 0 ∧ ∀ σ : G, kummer Q σ = σ • T - T) ↔
      ∃ R : M, (∀ σ : G, σ • R = R) ∧ n • R = P := by
  constructor
  · rintro ⟨T, hT, hσ⟩
    refine ⟨Q - T, fun σ => ?_, by rw [smul_sub, hQ, hT, sub_zero]⟩
    have h := hσ σ
    simp only [kummer] at h
    rw [smul_sub]
    have : σ • Q = σ • T - T + Q := by rw [← h]; abel
    rw [this]; abel
  · rintro ⟨R, hR, hnR⟩
    refine ⟨Q - R, by rw [smul_sub, hQ, hnR, sub_self], fun σ => ?_⟩
    simp only [kummer, smul_sub, hR]; abel

/-- **Lifting an N-torsion class into M[N].** If N•f is the principal crossed homomorphism of m and
m = N•m', then f minus the principal crossed homomorphism of m' takes values in M[N]. With M = E(K̄)
and N = 2, `exists_two_smul_eq` supplies m'. -/
theorem lift_torsion (n : ℕ) (f : G → M) {m m' : M} (hm : n • m' = m)
    (hn : ∀ g : G, n • f g = g • m - m) (g : G) :
    n • (f g - (g • m' - m')) = 0 := by
  rw [smul_sub, hn, smul_sub, smul_comm n g m', hm, sub_self]

theorem lift_torsion_crossed {f : G → M} (hf : ∀ σ τ : G, f (σ * τ) = f σ + σ • f τ) (m' : M)
    (σ τ : G) :
    (fun g => f g - (g • m' - m')) (σ * τ) =
      (fun g => f g - (g • m' - m')) σ + σ • (fun g => f g - (g • m' - m')) τ := by
  simp only [hf, mul_smul, smul_sub, smul_add]; abel

end Kummer

end FullBSDSha

#print axioms FullBSDSha.exists_two_smul_eq
#print axioms FullBSDSha.kummer_crossed
#print axioms FullBSDSha.kummer_add
#print axioms FullBSDSha.kummer_torsion
#print axioms FullBSDSha.kummer_principal_iff
#print axioms FullBSDSha.lift_torsion
#print axioms FullBSDSha.lift_torsion_crossed
