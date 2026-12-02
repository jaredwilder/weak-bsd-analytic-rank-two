import EllipticDescent
import K5000FirstMomentOnly
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
/-! Genuine rank-three E2605 contradiction with the full two-prime
descent mechanism, now with actual H¹ and actual Kummer injection.
The analytic-to-Heegner seed and local arithmetic are not proved. -/
namespace CrossCloseE2605
open WeierstrassCurve WeierstrassCurve.Affine FearlessSquarefreeAnalytic
open CrossCloseElliptic CrossCloseKummerFp CrossCloseDescent
noncomputable section
local instance (priority := 2000) : Algebra ℚ (AlgebraicClosure ℚ) :=
  AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq (AlgebraicClosure ℚ) := Classical.decEq _
local instance : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois _ _
abbrev E := (FearlessSquarefreeAnalytic.W 2605).toAffine
abbrev K := AlgebraicClosure ℚ
abbrev G := K ≃ₐ[ℚ] K
abbrev Geo := (E.baseChange K).Point

private theorem base_eq : E.baseChange ℚ = E := by ext <;> simp
private instance : (FearlessSquarefreeAnalytic.W 2605).IsElliptic := by
  have he : FearlessSquarefreeAnalytic.W 2605 =
      (⟨0,0,0,-6786025,0⟩ : WeierstrassCurve ℚ) := by
    ext <;> norm_num [FearlessSquarefreeCoeff.EnQ]
  rw [he]
  infer_instance

theorem rank3_mod_lower (p : ℕ) :
    p^3 ≤ Nat.card (quotientMod (E.baseChange ℚ).Point p) := by
  haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
  rw [base_eq]
  have h := quotient_card_lower E.Point p
  rw [FearlessClose2605Final.rank_exact] at h
  exact h

theorem no_actual_descent {p : ℕ} [Fact p.Prime] {U P : Type}
    [AddCommGroup U] [Module (ZMod p) U]
    (hdiv : ∀ P : fixed G Geo, ∃ Q : Geo, p • Q = P.val)
    (D : DescentData (ZMod p) (H G Geo p) U P)
    (hlocal : ∀ x, rationalKummer E p hdiv x ∈ D.S) : False := by
  haveI : Module.Finite ℤ (E.baseChange ℚ).Point := by
    rw [base_eq]
    exact mordell_weil_Q E
  have h := elliptic_rank_le_one_of_descent E hdiv D hlocal
  rw [base_eq,FearlessClose2605Final.rank_exact] at h
  omega

/-- This now needs actual seed and local data under nonzero H1, not a
postulated rank bound. No claim that these arithmetic hypotheses hold. -/
theorem first_moment_zero_of_actual_descent
    (p : ℕ) [Fact p.Prime] (U P : Type)
    [AddCommGroup U] [Module (ZMod p) U]
    (hdiv : ∀ P : fixed G Geo, ∃ Q : Geo, p • Q = P.val)
    (hsystem : FearlessExplicitClose.H 1 ≠ 0 →
      ∃ D : DescentData (ZMod p) (H G Geo p) U P,
        ∀ x, rationalKummer E p hdiv x ∈ D.S) :
    FearlessExplicitClose.H 1 = 0 := by
  by_contra hn
  obtain ⟨D,hlocal⟩ := hsystem hn
  exact no_actual_descent hdiv D hlocal

theorem weakBSD_of_actual_descent
    (p : ℕ) [Fact p.Prime] (U P : Type)
    [AddCommGroup U] [Module (ZMod p) U]
    (hdiv : ∀ P : fixed G Geo, ∃ Q : Geo, p • Q = P.val)
    (hsystem : FearlessExplicitClose.H 1 ≠ 0 →
      ∃ D : DescentData (ZMod p) (H G Geo p) U P,
        ∀ x, rationalKummer E p hdiv x ∈ D.S) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.mpr
    (first_moment_zero_of_actual_descent p U P hdiv hsystem)

#print axioms rank3_mod_lower
#print axioms no_actual_descent
#print axioms first_moment_zero_of_actual_descent
#print axioms weakBSD_of_actual_descent
end
end CrossCloseE2605
