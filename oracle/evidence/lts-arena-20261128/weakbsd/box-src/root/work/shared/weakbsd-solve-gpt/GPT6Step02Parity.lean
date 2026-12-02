import FormalConjectures.Millennium.BSD
import Mathlib
/-!
SOLVE step 2 — direct root-parity obstruction to the full weak BSD
from an analytic continuation and a nonvanishing analytic completion factor.
All lemmas are unconditional implications; the full target is not asserted.
-/
namespace GPT6Step02
open Complex

private theorem reflection_derivative_sign
    (F : ℂ → ℂ) (ε : ℂ) (n : ℕ)
    (hFE : ∀ s, F (2 - s) = ε * F s)
    (hNonzero : iteratedDeriv n F 1 ≠ 0) :
    ε = (-1 : ℂ)^n := by
  have he : (fun s : ℂ => F (2 - s)) = (fun s => ε * F s) := funext hFE
  have hd := congrArg (fun f : ℂ → ℂ => iteratedDeriv n f 1) he
  simp only [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field,
    smul_eq_mul, show (2 - 1 : ℂ) = 1 by norm_num] at hd
  have hm : ((-1 : ℂ)^n - ε) * iteratedDeriv n F 1 = 0 := by
    rw [sub_mul, hd, sub_self]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hNonzero)).symm

theorem weakBSD_forces_root_number_rank_parity
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L U : ℂ → ℂ) (ε : ℂ)
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hU : AnalyticAt ℂ U 1) (hU0 : U 1 ≠ 0)
    (hFE : ∀ s, (U * L) (2 - s) = ε * (U * L) s)
    (hBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E) :
    ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point := by
  rcases hBSD with ⟨L', hL', horder'⟩
  have hLmer := hL.hasMeromorphicContinuation
  have horder : meromorphicOrderAt L 1 = Module.finrank ℤ E.Point := by
    rwa [meromorphicOrderAt_congr (hLmer.unique hL' 1)]
  have hanalyticOrder : analyticOrderAt L 1 = Module.finrank ℤ E.Point := by
    rw [(hL.1 1).meromorphicOrderAt_eq] at horder
    change (analyticOrderAt L 1).map (Nat.cast : ℕ → ℤ) =
      ((Module.finrank ℤ E.Point : ℤ) : WithTop ℤ) at horder
    rw [← ENat.map_natCast (Nat.cast : ℕ → ℤ) (Module.finrank ℤ E.Point),
      ENat.map_natCast_inj] at horder
    exact horder
  have hA : AnalyticAt ℂ (U * L) 1 := hU.mul (hL.1 1)
  have hmult : analyticOrderAt (U * L) 1 = Module.finrank ℤ E.Point := by
    rw [analyticOrderAt_mul hU (hL.1 1),
      hU.analyticOrderAt_eq_zero.mpr hU0, zero_add, hanalyticOrder]
  have hne := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hA).mp hmult |>.2
  exact reflection_derivative_sign (U * L) ε _ hFE hne

theorem root_parity_mismatch_precludes_weakBSD
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L U : ℂ → ℂ) (ε : ℂ)
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hU : AnalyticAt ℂ U 1) (hU0 : U 1 ≠ 0)
    (hFE : ∀ s, (U * L) (2 - s) = ε * (U * L) s)
    (hMismatch : ε ≠ (-1 : ℂ) ^ Module.finrank ℤ E.Point) :
    ¬ WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  intro hBSD
  exact hMismatch (weakBSD_forces_root_number_rank_parity E L U ε
    hL hU hU0 hFE hBSD)

#print axioms weakBSD_forces_root_number_rank_parity
#print axioms root_parity_mismatch_precludes_weakBSD
end GPT6Step02
