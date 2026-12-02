import FormalConjectures.Millennium.BSD
import Mathlib
/-! Safe reciprocal-Gamma completion preserves central order. -/
namespace GPT62GammaUnit
open Complex
noncomputable def U (N : ℂ) (s : ℂ) : ℂ :=
  (exp (log N * (s / 2)) * (Gammaℂ s / 2))⁻¹

theorem U_differentiable (N : ℂ) : Differentiable ℂ (U N) := by
  have he : U N = fun s : ℂ =>
      exp (-(log N * (s / 2))) * (2 * (Gammaℂ s)⁻¹) := by
    funext s
    simp [U, div_eq_mul_inv, exp_neg, mul_assoc, mul_comm, mul_left_comm]
  rw [he]
  have hg := differentiable_Gammaℂ_inv
  fun_prop

theorem U_nonzero_one (N : ℂ) : U N 1 ≠ 0 := by
  unfold U
  apply inv_ne_zero
  apply mul_ne_zero (exp_ne_zero _)
  have hg : Gammaℂ (1 : ℂ) ≠ 0 := by
    rw [Gammaℂ_one]
    exact div_ne_zero one_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact div_ne_zero hg (by norm_num)

theorem order_uncompletion (N : ℂ) (Λ : ℂ → ℂ)
    (hΛ : AnalyticAt ℂ Λ 1) :
    analyticOrderAt (fun s => U N s * Λ s) 1 =
      analyticOrderAt Λ 1 := by
  have hU : AnalyticAt ℂ (U N) 1 := (U_differentiable N).analyticAt 1
  have hzero : analyticOrderAt (U N) 1 = 0 :=
    hU.analyticOrderAt_eq_zero.mpr (U_nonzero_one N)
  change analyticOrderAt (U N * Λ) 1 = _
  rw [analyticOrderAt_mul hU hΛ, hzero, zero_add]

theorem whole_from_completed_rank
    (H : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (N : ℂ) (Λ : ℂ → ℂ),
        (∀ s : ℂ, AnalyticAt ℂ Λ s) ∧
        (∀ s : ℂ, 3 / 2 < s.re →
          U N s * Λ s = E.LSeries s) ∧
        analyticOrderAt Λ 1 = Module.finrank ℤ E.Point) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨N, Λ, hΛ, he, horder⟩ := H E
  let L : ℂ → ℂ := fun s => U N s * Λ s
  have hL : HasseWeil.HasAnalyticContinuation E L := by
    constructor
    · intro s
      exact ((U_differentiable N).analyticAt s).mul (hΛ s)
    · exact he
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, order_uncompletion N Λ (hΛ 1), horder]
  rfl

#print axioms U_differentiable
#print axioms U_nonzero_one
#print axioms order_uncompletion
#print axioms whole_from_completed_rank
end GPT62GammaUnit
/-! Transversal finite-dimensional determinant certificates for BSD. -/
namespace FearlessDet
open Matrix Filter
open scoped Topology

theorem block_det_order (r d : ℕ)
    (A : ℂ → Matrix (Fin r) (Fin r) ℂ)
    (B : ℂ → Matrix (Fin r) (Fin d) ℂ)
    (D : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hA : AnalyticAt ℂ (fun z => (A z).det) 1)
    (hD : AnalyticAt ℂ (fun z => (D z).det) 1)
    (hA0 : (A 1).det ≠ 0) (hD0 : (D 1).det ≠ 0) :
    analyticOrderAt (fun z : ℂ => (Matrix.fromBlocks ((z-1) • A z) (B z) 0 (D z)).det) 1 = r := by
  have he : (fun z : ℂ => (Matrix.fromBlocks ((z-1) • A z) (B z) 0 (D z)).det) =
      fun z => (z-1)^r * ((A z).det * (D z).det) := by
    funext z
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin, mul_assoc]
  rw [he]
  have hunit : AnalyticAt ℂ (fun z => (A z).det * (D z).det) 1 := hA.mul hD
  have hzero : analyticOrderAt (fun z => (A z).det * (D z).det) 1 = 0 :=
    hunit.analyticOrderAt_eq_zero.mpr (mul_ne_zero hA0 hD0)
  change analyticOrderAt (((· - (1:ℂ)) ^ r) * (fun z => (A z).det * (D z).det)) 1 = r
  rw [analyticOrderAt_mul (by fun_prop) hunit, analyticOrderAt_centeredMonomial, hzero, add_zero]

theorem whole_from_local_block
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      let r := Module.finrank ℤ E.Point
      ∃ (L : ℂ → ℂ) (d : ℕ)
        (A : ℂ → Matrix (Fin r) (Fin r) ℂ)
        (B : ℂ → Matrix (Fin r) (Fin d) ℂ)
        (D : ℂ → Matrix (Fin d) (Fin d) ℂ),
        HasseWeil.HasAnalyticContinuation E L ∧
        AnalyticAt ℂ (fun z => (A z).det) 1 ∧
        AnalyticAt ℂ (fun z => (D z).det) 1 ∧
        (A 1).det ≠ 0 ∧ (D 1).det ≠ 0 ∧
        L =ᶠ[𝓝 (1:ℂ)] (fun z => (Matrix.fromBlocks ((z-1) • A z) (B z) 0 (D z)).det)) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨L,d,A,B,D,hL,hA,hD,hA0,hD0,he⟩ := h E
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, analyticOrderAt_congr he,
    block_det_order _ d A B D hA hD hA0 hD0]
  rfl

#print axioms block_det_order
#print axioms whole_from_local_block
end FearlessDet

namespace GPT62Combined
open Matrix Filter
open scoped Topology
theorem whole_from_completed_block
    (H : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      let r := Module.finrank ℤ E.Point
      ∃ (N : ℂ) (Λ : ℂ → ℂ) (d : ℕ)
        (A : ℂ → Matrix (Fin r) (Fin r) ℂ)
        (B : ℂ → Matrix (Fin r) (Fin d) ℂ)
        (D : ℂ → Matrix (Fin d) (Fin d) ℂ),
        (∀ s : ℂ, AnalyticAt ℂ Λ s) ∧
        (∀ s : ℂ, 3 / 2 < s.re →
          GPT62GammaUnit.U N s * Λ s = E.LSeries s) ∧
        AnalyticAt ℂ (fun z => (A z).det) 1 ∧
        AnalyticAt ℂ (fun z => (D z).det) 1 ∧
        (A 1).det ≠ 0 ∧ (D 1).det ≠ 0 ∧
        Λ =ᶠ[𝓝 (1 : ℂ)]
          (fun z => (Matrix.fromBlocks ((z-1) • A z) (B z) 0 (D z)).det)) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPT62GammaUnit.whole_from_completed_rank
  intro E hE
  obtain ⟨N, Λ, d, A, B, D, han, hdir, hA, hD, hA0, hD0, he⟩ := H E
  refine ⟨N, Λ, han, hdir, ?_⟩
  rw [analyticOrderAt_congr he]
  exact FearlessDet.block_det_order _ d A B D hA hD hA0 hD0

#print axioms whole_from_completed_block
end GPT62Combined
