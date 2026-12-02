import GPTConsolidated05
import FearlessScale
import Mathlib
/-! Arithmetic and analytic dyadic growth, independent of Sha finiteness. -/
namespace FearlessDual
open Filter
open scoped Topology

noncomputable def count (A : Type) [AddCommGroup A] (n : ℕ) : ℕ :=
  Nat.card (A ⧸ (nsmulAddMonoidHom (2^n) : A →+ A).range)

theorem count_pos (A : Type) [AddCommGroup A] [Module.Finite ℤ A] (n : ℕ) :
    0 < count A n := by
  change 0 < (nsmulAddMonoidHom (2^n) : A →+ A).range.index
  rw [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.index_range_nsmul_eq]
  exact Nat.mul_pos (Nat.pos_of_ne_zero
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.relIndex_torsion_bound _).1) (by positivity)

theorem arithmetic_ratio (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ N, ∀ n ≥ N,
      (count A (n+1) : ℂ) / (count A n : ℂ) = (2:ℂ)^(Module.finrank ℤ A) := by
  obtain ⟨N,hN⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.card_quotient_range_nsmul_pow_succ (A := A)
  refine ⟨N,fun n hn => ?_⟩
  have he : count A (n+1) = 2^(Module.finrank ℤ A) * count A n := hN n hn
  rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.mpr (count_pos A n).ne'

theorem power_gap (a b : ℕ)
    (h1 : (2:ℕ)^a < 2 * 2^b)
    (h2 : (2:ℕ)^b < 2 * 2^a) : a = b := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hp : (2:ℕ)^(a+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ, mul_comm] at hp
    omega
  · have hp : (2:ℕ)^(b+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ, mul_comm] at hp
    omega

theorem whole_from_dual_scale
    (hfin : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point)
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧
        ∃ N, ∀ n ≥ N,
          Tendsto (fun z : ℂ => L z / L (1 + (z-1)/2))
            (𝓝[≠] (1:ℂ)) (𝓝 ((count E.Point (n+1):ℂ) / (count E.Point n:ℂ)))) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  letI : Module.Finite ℤ E.Point := hfin E
  obtain ⟨N,hN⟩ := arithmetic_ratio E.Point
  obtain ⟨L,hL,M,hM⟩ := h E
  have ht := hM (max M N) (le_max_left _ _)
  rw [hN (max M N) (le_max_right _ _)] at ht
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,
    FearlessScale.dyadic_certificate L _ (hL.1 1) ht]
  rfl

#print axioms count_pos
#print axioms arithmetic_ratio
#print axioms power_gap
#print axioms whole_from_dual_scale
end FearlessDual
