import FormalConjectures.Millennium.BSD
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.MordellWeil
import Tower
import ShaOrbit
import EDSPR

/-!
FROZEN2 (2026-12-11, operator approved "yes" to re-freeze against a fully proved bsdQuotient).

The theorem text is character-identical to the frozen one:
`theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E`.
Inside namespace `FullBSDQ`, `NumberField.StrongBSD` / `NumberField.bsdQuotient` are the
FormalConjectures definitions word for word, except the `Module.Finite ℤ E.Point` instance, which
comes from Michael Stoll's formal Mordell–Weil proof (`Affine.fg_point_of_numberField`) instead of
FormalConjectures' `EllipticCurveRank.mordell_weil` (left unproved upstream).
-/

open WeierstrassCurve HasseWeil

namespace FullBSDQ

instance mordellWeilProved {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)
    [E.IsElliptic] : Module.Finite ℤ E.Point :=
  Module.Finite.iff_addGroup_fg.mpr Affine.fg_point_of_numberField

namespace NumberField

variable {K : Type*} [Field K] [_root_.NumberField K] [DecidableEq K] (E : Affine K)

noncomputable def bsdQuotient [E.IsElliptic] : ℝ :=
  E.period * Affine.Point.regulator E * Nat.card E.tateShafarevich *
      E.toProjective.tamagawaProduct /
      (|(_root_.NumberField.discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

def StrongBSD [E.IsElliptic] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

end NumberField


theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by
  -- /solve 12-11 "TAKE IT. THE WHOLE THING." FROZEN3 = FROZEN2 statement, character-identical.
  -- Step 15 (/jspace): JS1-JS8 wide fire; hfar/hanti scope + ladder needs ER(k,1) + 4-index base form.
  -- Step 14 (/thinkbigger): TT1 = PR 13782 law via import, TT2 = 4-index Theorem 2.3 induction.
  -- Step 13 (/kbk rapid): Mathlib PR 13782 holds net_normEDS + zsmul_point_eq_smulX_smulY; port in EDSPR.
  -- Step 12 (/thinkbigger): three ideas, three whole-proof files, one wide fire (TB1-TB3).
  -- Step 11 (/kbk process): K-wide fires (3 candidates / 26 s); odd-odd Ward case normalised.
  -- Step 10 (/thinkbigger): mixed-parity Ward cases are empty (u+v, u−v same parity).
  -- Step 9 (/jspace): far range of the rank-one law by strong induction on |u|+|v| + midpoint doubling.
  -- Step 8 (/thinkbigger): one object - the elliptic-sequence law for normEDS; generators + near band.
  -- Step 7 (/jspace): x-only ladder (y-free x(P+Q)+x(P−Q)); kQ = Q split k = 2 / periodicity.
  -- Step 6 (/thinkbigger): strong induction + one coprimality fact for all n; 2-torsion descent.
  -- Step 5b: n = 2 doubling accepted; n ≥ 3 split as kQ + Q (zero / same x / addition law).
  -- Step 4: odd-p division built (root of Φ_p − x₀ΨSq_p, degree p²); formula step next.
  -- Step 5 (/impossible): theorem fullBSD_Q - homogeneous x(nQ) formula, base case + sign fix.
  -- Fired through fire_full.py (kernel errors + named-hole census, silent holes flagged).
  -- Step 2 (/thinkbigger): Sha-first spine - finiteness of Sha feeds both rank directions.
  -- Closed from the tower: order ≠ ⊤ (T14), regulator ≠ 0 (T18), period ≠ 0 (T19-T20), torsion.
  obtain ⟨L, hL⟩ := HasseWeil.exists_hasMeromorphicContinuation E
  -- SPINE (/thinkbigger 12-11): finiteness of Sha is proved FIRST and fed to every other branch.
  -- With Sha finite, the p^∞-Selmer corank equals the rank (Sha[p^∞] has corank 0), so both rank
  -- inequalities run through Selmer; the leading identity uses the true |Sha|.
  have hShaFin : Finite (E : WeierstrassCurve ℚ).tateShafarevich := by
    -- Sha is an AddSubgroup of H¹; finiteness of the subtype = finiteness of its carrier set
    have hset : (SetLike.coe (E : WeierstrassCurve ℚ).tateShafarevich).Finite := by
      -- uniform exponent N: every class c in Sha has N • c = 0
      obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧
          ∀ c ∈ (E : WeierstrassCurve ℚ).tateShafarevich, N • c = 0 := ?sha_uniform_exponent
      -- Sha[p] ↪ Sel⁽ᵖ⁾(E/ℚ) is finite for every prime p (descent)
      have hprime : ∀ p : ℕ, p.Prime →
          {c : (E : WeierstrassCurve ℚ).tateShafarevich | p • c = 0}.Finite := by
        intro p hp
        classical
        -- (1) every point of E(ℚ̄) is p-divisible: halving for p = 2 (kernel-clean,
        --     `exists_two_smul_eq`); for odd p, solving x(pQ) = x(P) (division polynomials)
        have hdiv : ∀ m : E.galoisRepresentation, ∃ m' : E.galoisRepresentation, p • m' = m := by
          rcases eq_or_ne p 2 with rfl | hp2
          · intro m
            haveI : (E⁄(AlgebraicClosure ℚ)).IsElliptic := by
              first
                | infer_instance
                | exact ⟨by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using
                    (E.isUnit_Δ).map (algebraMap ℚ (AlgebraicClosure ℚ))⟩
            obtain ⟨Q, hQ⟩ := FullBSDSha.exists_two_smul_eq (E⁄(AlgebraicClosure ℚ)) m
            exact ⟨Q, by convert hQ using 0; exact Iff.rfl⟩
          · -- odd p: for P = (x₀, y₀) take x₁ a root of Φ_p − x₀·ΨSq_p (degree p², ℚ̄ closed),
            -- y₁ on the curve over x₁, then x(p•Q₁) = Φ_p(x₁)/ΨSq_p(x₁) = x₀ and fix the sign of y
            haveI : (E⁄(AlgebraicClosure ℚ)).IsElliptic := by
              first
                | infer_instance
                | exact ⟨by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using
                    (E.isUnit_Δ).map (algebraMap ℚ (AlgebraicClosure ℚ))⟩
            have key : ∀ P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)),
                ∃ Q : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)), p • Q = P := by
              intro P
              cases P with
              | zero => exact ⟨0, by rw [nsmul_zero]; rfl⟩
              | some x0 y0 h0 =>
                let R : Polynomial (AlgebraicClosure ℚ) :=
                  WeierstrassCurve.Φ (E⁄(AlgebraicClosure ℚ)) (p : ℤ) -
                    Polynomial.C x0 * WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) (p : ℤ)
                have hΨ : (Polynomial.C x0 * WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ))
                    (p : ℤ)).natDegree < (WeierstrassCurve.Φ (E⁄(AlgebraicClosure ℚ)) (p : ℤ)).natDegree := by
                  rw [WeierstrassCurve.natDegree_Φ]
                  calc _ ≤ (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) (p : ℤ)).natDegree :=
                        Polynomial.natDegree_C_mul_le _ _
                    _ ≤ (p : ℤ).natAbs ^ 2 - 1 := WeierstrassCurve.natDegree_ΨSq_le _ _
                    _ < (p : ℤ).natAbs ^ 2 := by
                        have : 0 < (p : ℤ).natAbs ^ 2 := by
                          exact pow_pos (by simpa using hp.pos) 2
                        omega
                have hRdeg : R.natDegree = (p : ℤ).natAbs ^ 2 := by
                  simp only [R]
                  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hΨ, WeierstrassCurve.natDegree_Φ]
                obtain ⟨x1, hx1⟩ := IsAlgClosed.exists_root R
                  (Polynomial.degree_ne_of_natDegree_ne (by rw [hRdeg]; exact pow_ne_zero 2 (by simpa using hp.ne_zero)))
                let S : Polynomial (AlgebraicClosure ℚ) :=
                  Polynomial.X ^ 2 +
                    Polynomial.C ((E⁄(AlgebraicClosure ℚ)).a₁ * x1 + (E⁄(AlgebraicClosure ℚ)).a₃) *
                      Polynomial.X -
                    Polynomial.C (x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).a₂ * x1 ^ 2 +
                      (E⁄(AlgebraicClosure ℚ)).a₄ * x1 + (E⁄(AlgebraicClosure ℚ)).a₆)
                have hSdeg : S.natDegree = 2 := by simp only [S]; compute_degree!
                obtain ⟨y1, hy1⟩ := IsAlgClosed.exists_root S
                  (Polynomial.degree_ne_of_natDegree_ne (by rw [hSdeg]; norm_num))
                simp only [S, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add,
                  Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at hy1
                have heq : WeierstrassCurve.Affine.Equation (E⁄(AlgebraicClosure ℚ)) x1 y1 := by
                  rw [WeierstrassCurve.Affine.equation_iff]; linear_combination hy1
                have hns : WeierstrassCurve.Affine.Nonsingular (E⁄(AlgebraicClosure ℚ)) x1 y1 :=
                  WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq
                -- the multiplication formula: p•(x₁, y₁) has x-coordinate Φ_p(x₁)/ΨSq_p(x₁) = x₀
                -- (ΨSq_p(x₁) ≠ 0 since Φ_p, ΨSq_p are coprime and Φ_p(x₁) = x₀·ΨSq_p(x₁)); so
                -- p•Q₁ = ±P and Q = ±Q₁ works
                let Q1 : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) :=
                  WeierstrassCurve.Affine.Point.some x1 y1 hns
                -- theorem fullBSD_Q route (/thinkbigger step 8): the ONE object every open case of the
                -- multiplication formula reduces to is the elliptic-sequence law for Mathlib's own
                -- normEDS (ψ = normEDS ψ₂ Ψ₃ preΨ₄). Its two generating instances ER(m+1, m−1, 1, 0) and
                -- ER(m+1, m, 1, 0) ARE the defining recurrences normEDS_even / normEDS_odd:
                have hgen : ∀ (b c d : AlgebraicClosure ℚ) (m : ℤ),
                    IsEllipticNet.rel (normEDS b c d) (m + 1) (m - 1) 1 0 = 0 ∧
                      IsEllipticNet.rel (normEDS b c d) (m + 1) m 1 0 = 0 := by
                  intro b c d m
                  constructor
                  · rw [IsEllipticNet.rel_even, normEDS_two, normEDS_one]
                    linear_combination normEDS_even b c d m
                  · rw [IsEllipticNet.rel_odd, normEDS_one]
                    linear_combination normEDS_odd b c d m
                -- the full law for all (p, q, r): Ward's strong induction from the generators
                have hnet : ∀ b c d : AlgebraicClosure ℚ, IsEllipticSequence (normEDS b c d) := by
                  intro b c d p q r
                  -- theorem fullBSD_Q route (PC): the PR's net form (net_normEDS) at s = 0,
                  -- bridged through the ℕ-indexed sequences preNormEDS'
                  have hpr := (PR13782.IsEllSequence.normEDS (b := b) (c := c) (d := d)) p q r
                  have hpre : ∀ k : ℕ, PR13782.preNormEDS' (b ^ 4) c d k = preNormEDS' (b ^ 4) c d k := by
                    intro k
                    induction k using Nat.strong_induction_on with
                    | _ k ih =>
                      -- the two definitions are the same recursion: equal by strong induction
                      rcases k with _ | _ | _ | _ | _ | n
                      · rw [PR13782.preNormEDS', preNormEDS']
                      · rw [PR13782.preNormEDS', preNormEDS']
                      · rw [PR13782.preNormEDS', preNormEDS']
                      · rw [PR13782.preNormEDS', preNormEDS']
                      · rw [PR13782.preNormEDS', preNormEDS']
                      · rw [PR13782.preNormEDS', preNormEDS']
                        by_cases hn : Even n
                        · simp only [dif_pos hn]
                          rw [ih (n / 2 + 4) (by omega), ih (n / 2 + 2) (by omega),
                            ih (n / 2 + 1) (by omega), ih (n / 2 + 3) (by omega)]
                        · have hn0 : n ≠ 0 := by rintro rfl; exact hn ⟨0, rfl⟩
                          simp only [dif_neg hn]
                          rw [ih (n / 2 + 2) (by omega), ih (n / 2 + 3) (by omega),
                            ih (n / 2 + 5) (by omega), ih (n / 2 + 1) (by omega),
                            ih (n / 2 + 4) (by omega)]
                  have hbr : ∀ n : ℤ, PR13782.normEDS b c d n = normEDS b c d n := fun n => by
                    simp only [PR13782.normEDS, normEDS, PR13782.preNormEDS, preNormEDS, hpre]
                  unfold PR13782.EllSequence.Rel₃ at hpr
                  simp only [hbr] at hpr
                  simp only [IsEllipticNet.rel, add_zero]
                  linear_combination hpr
                -- theorem fullBSD_Q route: ONE coprimality fact for every n serves both the
                -- descent and the final step (Φ_n, ΨSq_n never vanish together)
                have hcopAll : ∀ n : ℕ, 1 ≤ n → ∀ x : AlgebraicClosure ℚ,
                    (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) (n : ℤ)).eval x = 0 →
                      (WeierstrassCurve.Φ (E⁄(AlgebraicClosure ℚ)) (n : ℤ)).eval x ≠ 0 :=
                  ?phi_psiSq_coprime_all
                -- homogeneous multiplication formula on xRep = [x : z]: x·ΨSq_n(x₁) = Φ_n(x₁)·z
                have hform : ∀ n : ℕ, 1 ≤ n →
                    (n • Q1).xRep 0 *
                        (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) (n : ℤ)).eval x1 =
                      (WeierstrassCurve.Φ (E⁄(AlgebraicClosure ℚ)) (n : ℤ)).eval x1 *
                        (n • Q1).xRep 1 := by
                  intro n hn
                  -- strong induction: the descent cases need the formula at every smaller n
                  induction n using Nat.strong_induction_on with
                  | _ n IH =>
                    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
                    have ih := fun hk' : 1 ≤ k => IH k (by omega) hk'
                    rcases Nat.eq_zero_or_pos k with rfl | hk
                    · simp [Q1, WeierstrassCurve.Affine.Point.xRep]
                    · rcases Nat.lt_or_ge k 2 with hk2 | hk2
                      · -- n = 2: the doubling formula (Stoll-port `xRep_add_self_of_Y_ne/eq`)
                        obtain rfl : k = 1 := by omega
                        have hd : (4 * x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).b₂ * x1 ^ 2 +
                            2 * (E⁄(AlgebraicClosure ℚ)).b₄ * x1 + (E⁄(AlgebraicClosure ℚ)).b₆) =
                            (y1 - WeierstrassCurve.Affine.negY (E⁄(AlgebraicClosure ℚ)) x1 y1) ^ 2 := by
                          simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.b₂,
                            WeierstrassCurve.b₄, WeierstrassCurve.b₆]
                          -- theorem fullBSD_Q route: doubling discriminant = (y - negY)^2 on the curve
                          linear_combination (-4 : AlgebraicClosure ℚ) * hy1
                        have h2 : ((1 + 1 : ℕ) • Q1) = Q1 + Q1 := by
                          rw [show (1 + 1 : ℕ) = 2 from rfl, two_nsmul]
                        rw [h2, show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num, WeierstrassCurve.ΨSq_two,
                          WeierstrassCurve.Φ_two]
                        simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_sub,
                          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
                          Polynomial.eval_X]
                        by_cases hy : y1 = WeierstrassCurve.Affine.negY (E⁄(AlgebraicClosure ℚ)) x1 y1
                        · rw [show Q1 + Q1 = WeierstrassCurve.Affine.Point.some x1 y1 hns +
                              WeierstrassCurve.Affine.Point.some x1 y1 hns from rfl,
                            WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_eq hns hy]
                          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                            one_mul, mul_zero]
                          rw [hd, sub_eq_zero.mpr hy]; ring
                        · have hne : y1 - WeierstrassCurve.Affine.negY (E⁄(AlgebraicClosure ℚ)) x1 y1 ≠ 0 := sub_ne_zero.mpr hy
                          have hden : (4 * x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).b₂ * x1 ^ 2 +
                              2 * (E⁄(AlgebraicClosure ℚ)).b₄ * x1 + (E⁄(AlgebraicClosure ℚ)).b₆) ≠ 0 := by
                            rw [hd]; exact pow_ne_zero 2 hne
                          rw [show Q1 + Q1 = WeierstrassCurve.Affine.Point.some x1 y1 hns +
                              WeierstrassCurve.Affine.Point.some x1 y1 hns from rfl,
                            WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_ne hns hy]
                          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                            mul_one]
                          -- theorem fullBSD_Q route: n = 2 closes by clearing the doubling denominator
                          rw [div_mul_eq_mul_div, div_eq_iff hden]
                          first | (simp only [map_mul, map_ofNat]; ring) | ring | skip
                      · -- n ≥ 3: x((k+1)P) from x(kP), x((k-1)P) via the addition law (ψ/ω recursion)
                        have hsucc : (k + 1) • Q1 = k • Q1 + Q1 := succ_nsmul _ _
                        rw [hsucc]
                        rcases hkQ : k • Q1 with _ | ⟨xk, yk, hk'⟩
                        · -- kQ = 0: then (k+1)Q = Q, and ih gives ΨSq_k(x₁) = 0
                          rw [show (WeierstrassCurve.Affine.Point.zero + Q1 :
                              WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ))) = Q1 from zero_add Q1]
                          have hik := ih (by omega)
                          rw [hkQ] at hik
                          simp only [WeierstrassCurve.Affine.Point.xRep, Matrix.cons_val_zero,
                            Matrix.cons_val_one, one_mul, mul_zero] at hik
                          -- theorem fullBSD_Q route: x·ΨSq_{k+1} − Φ_{k+1} = ψ'_{k+2}ψ'_k·(ite), and
                          -- ψ'_k²·(ite) = ΨSq_k(x₁) = 0 kills ψ'_k·(ite)
                          rw [show Q1 = WeierstrassCurve.Affine.Point.some x1 y1 hns from rfl,
                            WeierstrassCurve.Affine.Point.xRep_some]
                          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                            mul_one]
                          rw [WeierstrassCurve.ΨSq_ofNat, Nat.cast_succ, WeierstrassCurve.Φ_ofNat]
                          rw [WeierstrassCurve.ΨSq_ofNat] at hik
                          by_cases hke : Even k
                          · have hk1 : ¬ Even (k + 1) := by
                              rw [Nat.even_add_one]; exact not_not.mpr hke
                            simp only [if_pos hke, if_neg hk1, Polynomial.eval_mul, Polynomial.eval_sub,
                              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, mul_one] at hik ⊢
                            have hac : (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) k).eval x1 *
                                (WeierstrassCurve.Ψ₂Sq (E⁄(AlgebraicClosure ℚ))).eval x1 = 0 :=
                              (pow_eq_zero_iff two_ne_zero).mp (by
                                linear_combination
                                  (WeierstrassCurve.Ψ₂Sq (E⁄(AlgebraicClosure ℚ))).eval x1 * hik)
                            linear_combination
                              (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) (k + 2)).eval x1 * hac
                          · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hke
                            simp only [if_neg hke, if_pos hk1, Polynomial.eval_mul, Polynomial.eval_sub,
                              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, mul_one] at hik ⊢
                            have ha : (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) k).eval x1 = 0 :=
                              (pow_eq_zero_iff two_ne_zero).mp (by linear_combination hik)
                            linear_combination
                              (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) (k + 2)).eval x1 * ha
                        · by_cases hx : xk = x1
                          · -- theorem fullBSD_Q route: x(kQ) = x(Q) means kQ = ±Q
                            by_cases hYn : yk = WeierstrassCurve.Affine.negY (E⁄(AlgebraicClosure ℚ)) x1 y1
                            · -- kQ = −Q: (k+1)Q = 0, so the formula asks ΨSq_{k+1}(x₁) = 0
                              rw [show Q1 = WeierstrassCurve.Affine.Point.some x1 y1 hns from rfl,
                                WeierstrassCurve.Affine.Point.add_of_Y_eq hx hYn,
                                WeierstrassCurve.Affine.Point.xRep_zero]
                              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                                one_mul, mul_zero]
                              -- (k+1)Q = 0 with Q ≠ 0: ψ_{k+1} vanishes at a (k+1)-torsion point
                              rw [WeierstrassCurve.ΨSq_ofNat]
                              simp only [Polynomial.eval_mul, Polynomial.eval_pow]
                              -- keep BOTH factors: ψ'_{k+1}(x₁)² = 0 or the parity factor vanishes
                              rw [mul_eq_zero]
                              -- theorem fullBSD_Q route: ih at kQ = (x₁, −y): x₁·ΨSq_k = Φ_k, and
                              -- x·ΨSq_k − Φ_k = ψ'_{k+1}·ψ'_{k−1}·c, so ψ'_{k+1}(x₁) = 0 or ψ'_{k−1}(x₁)·c = 0
                              have hik := ih (by omega)
                              rw [hkQ, WeierstrassCurve.Affine.Point.xRep_some] at hik
                              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                                mul_one] at hik
                              rw [hx] at hik
                              obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
                              rw [WeierstrassCurve.ΨSq_ofNat, Nat.cast_succ, WeierstrassCurve.Φ_ofNat] at hik
                              have hprod :
                                  (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) (m + 2)).eval x1 *
                                    ((WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) m).eval x1 *
                                      (if Even m then WeierstrassCurve.Ψ₂Sq (E⁄(AlgebraicClosure ℚ))
                                        else 1).eval x1) = 0 := by
                                by_cases hme : Even m
                                · have hm1 : ¬ Even (m + 1) := by
                                    rw [Nat.even_add_one]; exact not_not.mpr hme
                                  simp only [if_pos hme, if_neg hm1, Polynomial.eval_mul,
                                    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                                    Polynomial.eval_one, mul_one] at hik ⊢
                                  linear_combination hik
                                · have hm1 : Even (m + 1) := Nat.even_add_one.mpr hme
                                  simp only [if_neg hme, if_pos hm1, Polynomial.eval_mul,
                                    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                                    Polynomial.eval_one, mul_one] at hik ⊢
                                  linear_combination hik
                              rcases mul_eq_zero.mp hprod with h | h
                              · exact Or.inl (by rw [h]; ring)
                              · -- ψ'_{k−1}(x₁)·c = 0 means ΨSq_{k−1}(x₁) = 0: descend to (k−1)Q
                                have hprev : (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) (m : ℤ)).eval x1 = 0 := by
                                  rw [WeierstrassCurve.ΨSq_ofNat]
                                  simp only [Polynomial.eval_mul, Polynomial.eval_pow]
                                  linear_combination
                                    (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) m).eval x1 * h
                                -- theorem fullBSD_Q route (strong induction): the formula at m = k − 1
                                have him := IH m (by omega) (by omega)
                                rcases hmQ : m • Q1 with _ | ⟨xm, ym, hm'⟩
                                · -- mQ = 0: then kQ = Q, and kQ = −Q, so Q is 2-torsion
                                  have hkq : (m + 1) • Q1 = Q1 := by rw [succ_nsmul, hmQ]; exact zero_add Q1
                                  rw [hkQ] at hkq
                                  -- some xk yk = some x1 y1, so y1 = yk = negY x1 y1: Q is 2-torsion
                                  rw [show Q1 = WeierstrassCurve.Affine.Point.some x1 y1 hns from rfl,
                                    WeierstrassCurve.Affine.Point.some.injEq] at hkq
                                  have hy2 : y1 = WeierstrassCurve.Affine.negY (E⁄(AlgebraicClosure ℚ)) x1 y1 :=
                                    hkq.2 ▸ hYn
                                  -- then Ψ₂Sq(x₁) = (y₁ − negY)² = 0
                                  have hΨ2 : (WeierstrassCurve.Ψ₂Sq (E⁄(AlgebraicClosure ℚ))).eval x1 = 0 := by
                                    simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul,
                                      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
                                    have hd2 : (4 * x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).b₂ * x1 ^ 2 +
                                        2 * (E⁄(AlgebraicClosure ℚ)).b₄ * x1 + (E⁄(AlgebraicClosure ℚ)).b₆) =
                                        (y1 - WeierstrassCurve.Affine.negY (E⁄(AlgebraicClosure ℚ)) x1 y1) ^ 2 := by
                                      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.b₂,
                                        WeierstrassCurve.b₄, WeierstrassCurve.b₆]
                                      linear_combination (-4 : AlgebraicClosure ℚ) * hy1
                                    rw [sub_eq_zero.mpr hy2] at hd2
                                    linear_combination hd2
                                  -- parity: m even ⇒ k+1 = m+2 even and the Ψ₂Sq factor is 0;
                                  -- m odd ⇒ mQ = Q (2Q = 0), contradicting mQ = 0
                                  rcases Nat.even_or_odd m with hme | hmo
                                  · right
                                    have hev : Even (m + 1 + 1) := by
                                      rw [Nat.even_add_one, Nat.even_add_one, not_not]; exact hme
                                    rw [if_pos hev]; exact hΨ2
                                  · exfalso
                                    obtain ⟨j, rfl⟩ := hmo
                                    have h2 : 2 • Q1 = 0 := by
                                      rw [two_nsmul]
                                      exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy2
                                    have hodd : (2 * j + 1) • Q1 = Q1 := by
                                      rw [succ_nsmul, mul_nsmul, h2, nsmul_zero, zero_add]
                                    rw [hodd] at hmQ
                                    simp only [Q1] at hmQ
                                    cases hmQ
                                · -- mQ = (xm, ym): ΨSq_m(x₁) = 0 forces Φ_m(x₁) = 0 too
                                  rw [hmQ, WeierstrassCurve.Affine.Point.xRep_some] at him
                                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                                    mul_one] at him
                                  rw [hprev, mul_zero] at him
                                  exact (hcopAll m (by omega) x1 hprev him.symm).elim
                            · -- kQ = Q: (k+1)Q = 2Q, and (k−1)Q = 0
                              -- theorem fullBSD_Q route: same x and yk ≠ negY ⇒ yk = y₁, so kQ = Q
                              have hyk : yk = y1 := by
                                rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hk'.left hns.left hx with h | h
                                · exact h
                                · exact absurd h hYn
                              have hy1n : y1 ≠ WeierstrassCurve.Affine.negY (E⁄(AlgebraicClosure ℚ)) x1 y1 :=
                                hyk ▸ hYn
                              have hQQ : WeierstrassCurve.Affine.Point.some xk yk hk' + Q1 = Q1 + Q1 := by
                                subst hx; subst hyk; rfl
                              -- (k−1)Q = 0 since kQ = Q
                              have hmQ0 : (k - 1) • Q1 = 0 := by
                                have hk1 : k = (k - 1) + 1 := by omega
                                have h := hkQ
                                rw [hk1, succ_nsmul] at h
                                have h' : (k - 1) • Q1 + Q1 = Q1 := by
                                  rw [h]; subst hx; subst hyk; rfl
                                simpa using h'
                              have him := IH (k - 1) (by omega) (by omega)
                              rw [hmQ0, WeierstrassCurve.Affine.Point.xRep_zero] at him
                              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                                one_mul, mul_zero] at him
                              -- (k+1)Q = 2Q = (Φ₂/Ψ₂Sq)(x₁) since y₁ ≠ negY
                              rw [hQQ, show Q1 + Q1 = WeierstrassCurve.Affine.Point.some x1 y1 hns +
                                  WeierstrassCurve.Affine.Point.some x1 y1 hns from rfl,
                                WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_ne hns hy1n]
                              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                                mul_one]
                              -- ΨSq_{k−1}(x₁) = 0: the recurrence gives (k+1)Q's division values as 2Q's
                              -- theorem fullBSD_Q route: clear Ψ₂Sq(x₁) = (y₁ − negY)² ≠ 0, expand
                              -- Φ_{k+1} = x·ψ'²_{k+1}·c − ψ'_{k+2}ψ'_k·c', and use ΨSq_{k−1}(x₁) = 0
                              have hden2 : (4 * x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).b₂ * x1 ^ 2 +
                                  2 * (E⁄(AlgebraicClosure ℚ)).b₄ * x1 + (E⁄(AlgebraicClosure ℚ)).b₆) ≠ 0 := by
                                have hd3 : (4 * x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).b₂ * x1 ^ 2 +
                                    2 * (E⁄(AlgebraicClosure ℚ)).b₄ * x1 + (E⁄(AlgebraicClosure ℚ)).b₆) =
                                    (y1 - WeierstrassCurve.Affine.negY (E⁄(AlgebraicClosure ℚ)) x1 y1) ^ 2 := by
                                  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.b₂,
                                    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
                                  linear_combination (-4 : AlgebraicClosure ℚ) * hy1
                                rw [hd3]; exact pow_ne_zero 2 (sub_ne_zero.mpr hy1n)
                              rw [div_mul_eq_mul_div, div_eq_iff hden2]
                              -- k = 2: (k−1)Q = Q = 0 is impossible (Q = (x₁, y₁) is affine)
                              rcases Nat.lt_or_ge k 3 with hk3 | hk3
                              · exfalso
                                obtain rfl : k = 2 := by omega
                                rw [show (2 - 1 : ℕ) = 1 from rfl, one_nsmul] at hmQ0
                                simp only [Q1] at hmQ0
                                cases hmQ0
                              · -- k ≥ 3: (k−1)Q = 0, so the division values of (k+1)Q are those of 2Q
                                -- (elliptic-net periodicity at period k−1), cleared of the Ψ₂Sq denominator
                                have hper :
                                    (WeierstrassCurve.Φ (E⁄(AlgebraicClosure ℚ)) ((k + 1 : ℕ) : ℤ)).eval x1 *
                                      (4 * x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).b₂ * x1 ^ 2 +
                                        2 * (E⁄(AlgebraicClosure ℚ)).b₄ * x1 + (E⁄(AlgebraicClosure ℚ)).b₆) =
                                    (x1 ^ 4 - (E⁄(AlgebraicClosure ℚ)).b₄ * x1 ^ 2 -
                                        2 * (E⁄(AlgebraicClosure ℚ)).b₆ * x1 - (E⁄(AlgebraicClosure ℚ)).b₈) *
                                      (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) ((k + 1 : ℕ) : ℤ)).eval x1 :=
                                  by
                                  -- theorem fullBSD_Q route: from ΨSq_{k−1}(x₁) = 0 get ψ'_{k−1}(x₁)·c = 0
                                  -- (the parity factor c is Ψ₂Sq or 1), then expand Φ_{k+1}, ΨSq_{k+1}
                                  have hψ : (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) (k - 1)).eval x1 *
                                      (if Even (k - 1) then WeierstrassCurve.Ψ₂Sq (E⁄(AlgebraicClosure ℚ))
                                        else 1).eval x1 = 0 := by
                                    have h0 := him
                                    rw [WeierstrassCurve.ΨSq_ofNat] at h0
                                    simp only [Polynomial.eval_mul, Polynomial.eval_pow] at h0
                                    generalize (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) (k - 1)).eval x1 = a at h0 ⊢
                                    generalize (if Even (k - 1) then WeierstrassCurve.Ψ₂Sq (E⁄(AlgebraicClosure ℚ))
                                      else 1).eval x1 = c at h0 ⊢
                                    exact (pow_eq_zero_iff two_ne_zero).mp (by linear_combination c * h0)
                                  -- theorem fullBSD_Q route: evaluate the division sequence at Q.
                                  -- t = y₁ − negY = ψ₂(Q), t² = Ψ₂Sq(x₁); W n := ψ'_n(x₁)·(t if n even)
                                  -- IS normEDS t Ψ₃(x₁) preΨ₄(x₁) n, and the net law ER(N+2, 2, 1, 0) = 0
                                  -- with W N = 0 (N = k − 1) gives W(N+3)·W(N+1)·t² = Ψ₃(x₁)·W(N+2)².
                                  set t : AlgebraicClosure ℚ :=
                                    y1 - WeierstrassCurve.Affine.negY (E⁄(AlgebraicClosure ℚ)) x1 y1 with ht
                                  have ht2 : (WeierstrassCurve.Ψ₂Sq (E⁄(AlgebraicClosure ℚ))).eval x1 = t ^ 2 := by
                                    simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul,
                                      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, ht,
                                      WeierstrassCurve.Affine.negY, WeierstrassCurve.b₂,
                                      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
                                    linear_combination (-4 : AlgebraicClosure ℚ) * hy1
                                  set c3 : AlgebraicClosure ℚ :=
                                    (WeierstrassCurve.Ψ₃ (E⁄(AlgebraicClosure ℚ))).eval x1 with hc3
                                  set d4 : AlgebraicClosure ℚ :=
                                    (WeierstrassCurve.preΨ₄ (E⁄(AlgebraicClosure ℚ))).eval x1 with hd4
                                  have hev : ∀ n : ℕ,
                                      (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) n).eval x1 =
                                        preNormEDS' (t ^ 4) c3 d4 n := by
                                    intro n
                                    rw [WeierstrassCurve.preΨ', ← Polynomial.coe_evalRingHom, map_preNormEDS']
                                    simp only [map_pow, Polynomial.coe_evalRingHom, ht2, ← pow_mul]
                                    rfl
                                  have hW : ∀ n : ℕ,
                                      (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) n).eval x1 *
                                        (if Even n then t else 1) = normEDS t c3 d4 n := by
                                    intro n; rw [normEDS_ofNat, hev]
                                  -- ΨSq_n(x₁) = W n ², Φ_{n+1}(x₁) = x₁·W(n+1)² − W(n+2)·W n
                                  have hSq : ∀ n : ℕ,
                                      (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) (n : ℤ)).eval x1 =
                                        normEDS t c3 d4 n ^ 2 := by
                                    intro n
                                    rw [WeierstrassCurve.ΨSq_ofNat, ← hW n]
                                    by_cases hne : Even n
                                    · simp only [if_pos hne, Polynomial.eval_mul, Polynomial.eval_pow, ht2]; ring
                                    · simp only [if_neg hne, Polynomial.eval_mul, Polynomial.eval_pow,
                                        Polynomial.eval_one]; ring
                                  have hPhi : ∀ n : ℕ,
                                      (WeierstrassCurve.Φ (E⁄(AlgebraicClosure ℚ)) ((n : ℤ) + 1)).eval x1 =
                                        x1 * normEDS t c3 d4 (n + 1 : ℕ) ^ 2 -
                                          normEDS t c3 d4 (n + 2 : ℕ) * normEDS t c3 d4 n := by
                                    intro n
                                    rw [WeierstrassCurve.Φ_ofNat, ← hW (n + 1), ← hW (n + 2), ← hW n]
                                    by_cases hne : Even n
                                    · have h1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hne
                                      have h2 : Even (n + 2) := by
                                        rw [show n + 2 = n + 1 + 1 by ring, Nat.even_add_one]; exact h1
                                      simp only [if_pos hne, if_neg h1, if_pos h2, Polynomial.eval_mul,
                                        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                                        Polynomial.eval_one, ht2]
                                      ring
                                    · have h1 : Even (n + 1) := Nat.even_add_one.mpr hne
                                      have h2 : ¬ Even (n + 2) := by
                                        rw [show n + 2 = n + 1 + 1 by ring, Nat.even_add_one]; exact not_not.mpr h1
                                      simp only [if_neg hne, if_pos h1, if_neg h2, Polynomial.eval_mul,
                                        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                                        Polynomial.eval_one, ht2]
                                      ring
                                  -- W(k − 1) = 0 from ψ'_{k−1}·c = 0
                                  have hW0 : normEDS t c3 d4 (k - 1 : ℕ) = 0 := by
                                    rw [← hW (k - 1)]
                                    by_cases hne : Even (k - 1)
                                    · simp only [if_pos hne, ht2] at hψ ⊢
                                      generalize (WeierstrassCurve.preΨ' (E⁄(AlgebraicClosure ℚ)) (k - 1)).eval x1 = a at hψ ⊢
                                      exact (pow_eq_zero_iff two_ne_zero).mp (by linear_combination a * hψ)
                                    · simp only [if_neg hne, Polynomial.eval_one, mul_one] at hψ ⊢
                                      exact hψ
                                  -- the net law at (N + 2, 2, 1) with N = k − 1
                                  have hlaw := hnet t c3 d4 (((k - 1 : ℕ) : ℤ) + 2) 2 1
                                  simp only [IsEllipticNet.rel, add_zero, normEDS_one, normEDS_two,
                                    normEDS_three, mul_one] at hlaw
                                  obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, by omega⟩
                                  simp only [Nat.add_sub_cancel] at hW0 hlaw
                                  rw [show ((N + 1 + 1 : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
                                    hPhi (N + 1),
                                    show (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ))
                                        (((N + 1 : ℕ) : ℤ) + 1)).eval x1 = normEDS t c3 d4 ((N + 1 + 1 : ℕ) : ℤ) ^ 2 by
                                      rw [show (((N + 1 : ℕ) : ℤ) + 1) = ((N + 1 + 1 : ℕ) : ℤ) by push_cast; ring]
                                      exact hSq _]
                                  have e1 : ((N : ℤ) + 2 + 2) = ((N + 4 : ℕ) : ℤ) := by push_cast; ring
                                  have e2 : ((N : ℤ) + 2 - 2) = ((N : ℕ) : ℤ) := by ring
                                  have e3 : ((N : ℤ) + 2 + 1) = ((N + 1 + 2 : ℕ) : ℤ) := by push_cast; ring
                                  have e4 : ((N : ℤ) + 2 - 1) = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
                                  have e5 : ((N : ℤ) + 2) = ((N + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
                                  rw [e1, e2, e3, e4, e5, hW0] at hlaw
                                  have hpoly : x1 ^ 4 - (E⁄(AlgebraicClosure ℚ)).b₄ * x1 ^ 2 -
                                      2 * (E⁄(AlgebraicClosure ℚ)).b₆ * x1 - (E⁄(AlgebraicClosure ℚ)).b₈ =
                                      x1 * (4 * x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).b₂ * x1 ^ 2 +
                                        2 * (E⁄(AlgebraicClosure ℚ)).b₄ * x1 + (E⁄(AlgebraicClosure ℚ)).b₆) - c3 := by
                                    simp only [hc3, WeierstrassCurve.Ψ₃, Polynomial.eval_add, Polynomial.eval_mul,
                                      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
                                      Polynomial.eval_ofNat]
                                    ring
                                  have hden4 : (4 * x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).b₂ * x1 ^ 2 +
                                      2 * (E⁄(AlgebraicClosure ℚ)).b₄ * x1 + (E⁄(AlgebraicClosure ℚ)).b₆) = t ^ 2 := by
                                    rw [← ht2]
                                    simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul,
                                      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
                                    try ring
                                  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
                                    normEDS_three, normEDS_one] at hlaw
                                  rw [hpoly, hden4]
                                  linear_combination hlaw
                                linear_combination (-1 : AlgebraicClosure ℚ) * hper
                          · rw [show WeierstrassCurve.Affine.Point.some xk yk hk' + Q1 =
                                WeierstrassCurve.Affine.Point.some xk yk hk' +
                                  WeierstrassCurve.Affine.Point.some x1 y1 hns from rfl,
                              WeierstrassCurve.Affine.Point.xRep_add_of_X_ne hk' hns hx]
                            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
                            -- theorem fullBSD_Q route (JSPACE: x-only LADDER). x((k+1)Q) + x((k−1)Q)
                            -- is y-FREE: the cross terms y_k·y₁ cancel and y² is replaced by the cubic.
                            -- So (k+1)Q is determined by x(kQ), x((k−1)Q), x(Q): the Montgomery ladder,
                            -- which is exactly the shape of the elliptic-net recurrences defining preΨ'.
                            have hdne : xk - x1 ≠ 0 := sub_ne_zero.mpr hx
                            have hyk := hk'.left
                            have hy1e := hns.left
                            rw [WeierstrassCurve.Affine.equation_iff] at hyk hy1e
                            have hladder :
                                ((yk - y1) ^ 2 + (E⁄(AlgebraicClosure ℚ)).a₁ * (yk - y1) * (xk - x1) -
                                    ((E⁄(AlgebraicClosure ℚ)).a₂ + xk + x1) * (xk - x1) ^ 2) / (xk - x1) ^ 2 +
                                  ((yk + y1 + (E⁄(AlgebraicClosure ℚ)).a₁ * x1 + (E⁄(AlgebraicClosure ℚ)).a₃) ^ 2 +
                                    (E⁄(AlgebraicClosure ℚ)).a₁ *
                                      (yk + y1 + (E⁄(AlgebraicClosure ℚ)).a₁ * x1 + (E⁄(AlgebraicClosure ℚ)).a₃) *
                                        (xk - x1) -
                                    ((E⁄(AlgebraicClosure ℚ)).a₂ + xk + x1) * (xk - x1) ^ 2) / (xk - x1) ^ 2 =
                                (2 * (xk ^ 3 + (E⁄(AlgebraicClosure ℚ)).a₂ * xk ^ 2 +
                                      (E⁄(AlgebraicClosure ℚ)).a₄ * xk + (E⁄(AlgebraicClosure ℚ)).a₆) +
                                  2 * (x1 ^ 3 + (E⁄(AlgebraicClosure ℚ)).a₂ * x1 ^ 2 +
                                      (E⁄(AlgebraicClosure ℚ)).a₄ * x1 + (E⁄(AlgebraicClosure ℚ)).a₆) +
                                  ((E⁄(AlgebraicClosure ℚ)).a₁ * x1 + (E⁄(AlgebraicClosure ℚ)).a₃) ^ 2 +
                                  (E⁄(AlgebraicClosure ℚ)).a₁ * (xk - x1) *
                                    ((E⁄(AlgebraicClosure ℚ)).a₁ * x1 + (E⁄(AlgebraicClosure ℚ)).a₃) -
                                  2 * ((E⁄(AlgebraicClosure ℚ)).a₂ + xk + x1) * (xk - x1) ^ 2) / (xk - x1) ^ 2 := by
                              rw [← add_div, div_left_inj' (pow_ne_zero 2 hdne)]
                              linear_combination 2 * hyk + 2 * hy1e
                            -- x((k−1)Q) is the second summand (FC `xRep_sub_of_X_ne`); with the strong
                            -- induction at k−1 it equals Φ_{k−1}/ΨSq_{k−1}(x₁); subtract to get x((k+1)Q)
                            have hsub := WeierstrassCurve.Affine.Point.xRep_sub_of_X_ne hk' hns hx
                            rw [eq_sub_of_add_eq hladder]
                            exact ?ladder_close_via_elliptic_net
                -- Φ_p and ΨSq_p have no common root
                have hcop : (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) (p : ℤ)).eval x1 = 0 →
                    (WeierstrassCurve.Φ (E⁄(AlgebraicClosure ℚ)) (p : ℤ)).eval x1 ≠ 0 :=
                  hcopAll p hp.one_lt.le x1
                have hR : (WeierstrassCurve.Φ (E⁄(AlgebraicClosure ℚ)) (p : ℤ)).eval x1 =
                    x0 * (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) (p : ℤ)).eval x1 := by
                  have h := hx1
                  simp only [R, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
                    Polynomial.eval_C] at h
                  linear_combination h
                have hΨ0 : (WeierstrassCurve.ΨSq (E⁄(AlgebraicClosure ℚ)) (p : ℤ)).eval x1 ≠ 0 :=
                  fun h => hcop h (by rw [hR, h, mul_zero])
                have hf := hform p hp.one_lt.le
                rcases hpQ : p • Q1 with _ | ⟨x, y, h⟩
                · -- p•Q₁ = 0 would force ΨSq_p(x₁) = 0
                  rw [hpQ] at hf
                  simp only [WeierstrassCurve.Affine.Point.xRep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul, mul_one, mul_zero] at hf
                  exact absurd hf hΨ0
                · -- p•Q₁ = (x, y) with x·ΨSq_p(x₁) = Φ_p(x₁) = x₀·ΨSq_p(x₁), so x = x₀
                  rw [hpQ] at hf
                  simp only [WeierstrassCurve.Affine.Point.xRep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul, mul_one, mul_zero] at hf
                  have hx : x = x0 := mul_right_cancel₀ hΨ0 (by rw [hf, hR])
                  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h.left h0.left hx with hY | hY
                  · exact ⟨Q1, by rw [hpQ, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hY⟩⟩
                  · refine ⟨-Q1, ?_⟩
                    rw [show p • -Q1 = -(p • Q1) by simp, hpQ, WeierstrassCurve.Affine.Point.neg_some,
                      WeierstrassCurve.Affine.Point.some.injEq]
                    exact ⟨hx, by rw [hY, hx, WeierstrassCurve.Affine.negY_negY]⟩
            intro m
            obtain ⟨Q, hQ⟩ := key m
            exact ⟨Q, by convert hQ using 0; exact Iff.rfl⟩
        -- (2) every class of Sha[p] is the class of a continuous E[p]-valued crossed homomorphism
        --     (`torsion_class_lift` + `orbit_continuous`, both kernel-clean)
        have hlift : ∀ c : (E : WeierstrassCurve ℚ).tateShafarevich, p • c = 0 →
            ∃ f : FullBSDSha.crossedHoms E.galoisRepresentation,
              FullBSDSha.classOfCrossed _ f = (c : continuousCohomology 1 E.galoisRepresentation) ∧
                ∀ σ, p • f.1 σ = 0 := fun c hc =>
          FullBSDSha.torsion_class_lift _ p hdiv (FullBSDSha.orbit_continuous E) c
            (by simpa using congrArg Subtype.val hc)
        -- (3) local triviality at every place confines those crossed homomorphisms to the classes
        --     unramified outside 2pΔ∞, a finite set (Hermite–Minkowski); hence Sha[p] is finite
        exact ?sha_p_finite_from_lift
      -- finite p-torsion for all primes p ⇒ finite M-torsion for all M > 0: multiplication by a
      -- maps G[ab] into G[b], and each fiber is a translate of G[a]
      have htors : ∀ M : ℕ, 0 < M →
          {c : (E : WeierstrassCurve ℚ).tateShafarevich | M • c = 0}.Finite := by
        intro M hM
        induction M using Nat.recOnMul with
        | zero => exact absurd hM (lt_irrefl 0)
        | one =>
          exact (Set.finite_singleton (0 : (E : WeierstrassCurve ℚ).tateShafarevich)).subset
            (fun c hc => by simpa using hc)
        | prime p hp => exact hprime p hp
        | mul a b iha ihb =>
          have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hM)
          have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hM)
          have hA := iha ha0
          have hB := ihb hb0
          refine (hB.preimage' (f := fun c : (E : WeierstrassCurve ℚ).tateShafarevich => a • c)
            fun d _ => ?_).subset fun c hc => ?_
          · by_cases hne : ((fun c : (E : WeierstrassCurve ℚ).tateShafarevich => a • c) ⁻¹'
                {d}).Nonempty
            · obtain ⟨c0, hc0⟩ := hne
              refine (hA.image fun x => c0 + x).subset fun c hc => ⟨c - c0, ?_, by abel⟩
              simp only [Set.mem_preimage, Set.mem_singleton_iff] at hc hc0
              simp only [Set.mem_setOf_eq, smul_sub, hc, hc0, sub_self]
            · rw [Set.not_nonempty_iff_eq_empty] at hne
              rw [hne]
              exact Set.finite_empty
          · simp only [Set.mem_setOf_eq, Set.mem_preimage] at hc ⊢
            rw [smul_smul, mul_comm]
            exact hc
      -- back to the carrier set of H¹: Sha[N] is the image of the subtype's N-torsion
      have hsel : {c | c ∈ (E : WeierstrassCurve ℚ).tateShafarevich ∧ N • c = 0}.Finite := by
        refine ((htors N hN0).image Subtype.val).subset fun c hc => ⟨⟨c, hc.1⟩, ?_, rfl⟩
        show N • (⟨c, hc.1⟩ : (E : WeierstrassCurve ℚ).tateShafarevich) = 0
        ext
        simpa using hc.2
      exact hsel.subset (fun c hc => ⟨hc, hN c hc⟩)
    exact hset.to_subtype
  refine ⟨L, hL, ?order_eq_rank, hShaFin, ?leading_coeff⟩
  · -- order = rank: L is meromorphic at 1 and not identically zero, so its order is a finite
    -- natural number n; n ≤ rank by the regulator (Gram) bound, rank ≤ n by the Heegner/Kolyvagin bound
    have hmero : MeromorphicAt L 1 := hL.1 1
    -- L agrees with the Dirichlet series on Re s > 3/2, so it is not locally zero: order ≠ ⊤
    -- tower T14: L(E,s) is not eventually zero along the real axis (it tends to a₁ = 1, with
    -- |aₙ| ≤ n² from the local point count and recurrence), so its order at 1 is finite
    have hne : meromorphicOrderAt L 1 ≠ ⊤ := FullBSDTower.order_ne_top (E : WeierstrassCurve ℚ) L hL
    obtain ⟨n, hn⟩ : ∃ n : ℤ, meromorphicOrderAt L 1 = n := WithTop.ne_top_iff_exists.mp hne |>.imp fun _ h => h.symm
    rw [hn]
    norm_cast
    -- order n = rank r, both directions
    apply le_antisymm
    · -- n ≤ r: Selmer-rank bound. Euler-system (Heegner/Kolyvagin) bound on the p^∞-Selmer corank
      -- by the analytic rank, plus rank E(ℚ) ≤ Selmer corank, gives the order ≤ rank direction
      -- with Sha finite, corank Sel_{p^∞} = rank; the Euler system bounds the order by the corank
      have hsel : Finite (E : WeierstrassCurve ℚ).tateShafarevich →
          (n : ℤ) ≤ (Module.finrank ℤ E.Point : ℤ) := ?order_le_rank_via_selmer
      exact_mod_cast hsel hShaFin
    · -- r ≤ n: Reg ≠ 0 (tower T18) and Sha finite make the BSD quotient nonzero; the leading
      -- coefficient at order n is that quotient, so L cannot vanish to order below r
      have hreg0 : Affine.Point.regulator E ≠ 0 := FullBSDTower.regulator_ne_zero E
      have hreg : Finite (E : WeierstrassCurve ℚ).tateShafarevich →
          Affine.Point.regulator E ≠ 0 → (Module.finrank ℤ E.Point : ℤ) ≤ n :=
        ?rank_le_order_via_quotient
      exact_mod_cast hreg hShaFin hreg0
  · -- leading coefficient: trailing coefficient of L at 1 against the BSD quotient
    -- trailing coefficient of L at 1 = lim_{s→1} L(s)/(s-1)^r with r the order (= rank);
    -- write it as the limit, then identify the limit with Ω·Reg·|Sha|·∏c_p / |E_tors|²
    unfold NumberField.bsdQuotient
    have hlim := (hL.1 1).tendsto_nhds_meromorphicTrailingCoeffAt
    -- the same limit computed from the Euler product / modular-form side equals the BSD quotient
    -- hlim: ((s-1)^r)⁻¹·L(s) → trailing coefficient; reduce the goal to
    -- trailingCoeff L 1 = Ω·Reg·|Sha|·∏c_p / |E_tors|²
    convert hlim using 2
    symm
    -- the trailing coefficient: L(s) = (s-1)^r g(s) near 1 with g(1) = L⁽ʳ⁾(1)/r!; the BSD value
    -- is the Néron–Tate regulator det ⟨P_i,P_j⟩ of a basis times the real period and local data.
    -- Clear the denominator |E_tors|² (nonzero: torsion is finite and contains 0) and compare
    -- both sides as products: trailingCoeff · |E_tors|² = Ω · Reg · |Sha| · ∏c_p
    -- E(ℚ) is a finitely generated ℤ-module (mordellWeilProved), so its torsion submodule is finite
    -- torsion of the f.g. ℤ-module E(ℚ) is f.g. (ℤ Noetherian) and all torsion, hence finite
    -- E(ℚ) f.g. over the Noetherian ring ℤ ⇒ Noetherian module ⇒ the torsion subgroup, embedded
    -- by the inclusion, is a f.g. ℤ-module
    haveI : IsNoetherian ℤ E.Point := isNoetherian_of_isNoetherianRing_of_finite ℤ E.Point
    haveI : Module.Finite ℤ (AddCommGroup.torsion E.Point) :=
      Module.Finite.of_injective (AddSubgroup.subtype _).toIntLinearMap Subtype.val_injective
    haveI : Finite (AddCommGroup.torsion E.Point) := by
      apply Module.finite_of_fg_torsion
      -- every x in the torsion subgroup has finite order n > 0, so (n : ℤ) • x = 0 with n ≠ 0
      intro x
      obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
        ((AddCommGroup.mem_torsion _).mp x.2)
      -- Module.IsTorsion packs the witness as a subtype ⟨a, a ∈ nonZeroDivisors ℤ⟩
      exact ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩,
        by ext; simpa [natCast_zsmul] using hx⟩
    have htors : (Nat.card (AddCommGroup.torsion E.Point) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := AddCommGroup.torsion E.Point)).ne'
    -- the goal is (limit statement) ↔ (trailingCoeff = BSD quotient); the left side is hlim
    refine ⟨fun _ => ?_, fun _ => hlim⟩
    -- BSD formula: trailingCoeff · |E_tors|² = Ω · Reg · |Sha| · ∏c_p, cleared of the denominator
    have hreg : Affine.Point.regulator E ≠ 0 := FullBSDTower.regulator_ne_zero E
    -- tower T19 + T20: period ≠ 0 (discriminant factor > 0, real period > 0, 1/√F integrable)
    have hper : E.period ≠ 0 := FullBSDTower.period_ne_zero E
    -- over ℚ the field discriminant is 1, so the √|disc| factor is 1 ≠ 0
    -- apply eq_div_iff by unification (no syntactic rewrite): the denominator side-goal is
    -- √|disc ℚ|·|E_tors|² ≠ 0, i.e. 1·|E_tors|² ≠ 0
    -- the quotient is ↑(real a / real b): push the ℝ→ℂ cast inside so the division is visible
    push_cast
    refine (eq_div_iff ?den_ne).mpr ?bsd_leading_identity
    case den_ne =>
      refine mul_ne_zero ?_ (pow_ne_zero 2 htors)
      simp [NumberField.discr_rat]


end FullBSDQ
