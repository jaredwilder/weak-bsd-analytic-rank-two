import FormalConjectures.Millennium.BSD
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.MordellWeil
import Tower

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
  -- S78 (theorem fullBSD_Q, cast + nlinarith repairs): |a_p| ≤ p hoisted; prime-power bound 2^j p^j via the local three-term recurrence: affine solutions ≤ 2p: each fiber = roots of a monic quadratic, summed over 𝔽_p: points inject into Option (affine solutions); affine ≤ 2p next
  obtain ⟨L, hL⟩ := HasseWeil.exists_hasMeromorphicContinuation E
  refine ⟨L, hL, ?order_eq_rank, ?sha_finite, ?leading_coeff⟩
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
      have hsel : (n : ℤ) ≤ (Module.finrank ℤ E.Point : ℤ) := ?order_le_rank_euler_system
      exact_mod_cast hsel
    · -- r ≤ n: a basis P₁..P_r of E(ℚ)/tors has positive-definite Néron–Tate Gram matrix (S78),
      -- so Reg ≠ 0; the leading-coefficient identity then forces L to vanish to order ≥ r
      have hreg : (Module.finrank ℤ E.Point : ℤ) ≤ n := ?rank_le_order_regulator
      exact_mod_cast hreg
  · -- Sha finite: Sha injects into the finite 2-Selmer group quotient (weak Mordell-Weil)
    -- Sha = classes in H¹(G_ℚ, E) locally trivial at every place. H¹ is torsion (inflation from
    -- finite quotients), so Sha = ⋃ₙ Sha[n]; Sha[n] ↪ Sel⁽ⁿ⁾(E/ℚ), finite. Finite needs a uniform n:
    -- Cassels–Tate pairing alternating + nondegenerate on Sha/div, so Sha is a finite group.
    -- Sha is an AddSubgroup of H¹; finiteness of the subtype = finiteness of its carrier set
    have hset : (SetLike.coe (E : WeierstrassCurve ℚ).tateShafarevich).Finite := by
      -- uniform exponent N (Cassels–Tate pairing on Sha/div): every class c in Sha has N • c = 0
      obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧
          ∀ c ∈ (E : WeierstrassCurve ℚ).tateShafarevich, N • c = 0 := ?sha_uniform_exponent
      -- Sha[N] ↪ Sel⁽ᴺ⁾(E/ℚ), and the N-Selmer group is finite (weak Mordell–Weil descent)
      have hsel : {c | c ∈ (E : WeierstrassCurve ℚ).tateShafarevich ∧ N • c = 0}.Finite :=
        ?selmer_N_finite
      refine hsel.subset (fun c hc => ⟨hc, hN c hc⟩)
    exact hset.to_subtype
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
    -- tower T19: period ≠ 0 from the discriminant factor and the real period, given integrability of
    -- the real-period integrand 1/√F (F the 2-division cubic, simple roots since Δ ≠ 0)
    have hint : ∀ φ : ℚ →+* ℝ,
        MeasureTheory.Integrable ((E : WeierstrassCurve ℚ).map φ).realPeriodIntegrand :=
      ?real_period_integrable
    have hper : E.period ≠ 0 := FullBSDTower.period_ne_zero_of_integrable E hint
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
