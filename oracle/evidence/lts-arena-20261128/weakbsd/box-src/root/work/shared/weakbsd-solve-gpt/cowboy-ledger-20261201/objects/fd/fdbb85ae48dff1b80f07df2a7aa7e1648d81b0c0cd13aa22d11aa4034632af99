import FormalConjectures.Millennium.BSD
import Mathlib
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
