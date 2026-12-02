import FearlessMoment
import FearlessMomentClose
import Mathlib
/-! Full-target attempt through a Mellin sign-separator, not a proof if any
goal remains. The remaining lower-vanishing and separator are explicit. -/
namespace FearlessMomentShot
open MeasureTheory Filter
open scoped BigOperators

def SignSeparator (L : ℂ → ℂ) (r : ℕ) : Prop :=
  ∃ (w t : ℝ → ℝ) (p k : ℕ) (c : ℕ → ℝ),
    p+2*k ≤ r ∧
    (∀ j ∈ Finset.range (k+1), Integrable (fun x => w x * t x^(p+2*j))) ∧
    (0 ≤ᵐ[volume] (fun x => ∑ j ∈ Finset.range (k+1), c j * (w x * t x^(p+2*j)))) ∧
    0 < volume (Function.support (fun x => ∑ j ∈ Finset.range (k+1), c j * (w x * t x^(p+2*j)))) ∧
    (∀ j ≤ k, iteratedDeriv (p+2*j) L 1 = 0 →
      (∫ x, w x * t x^(p+2*j)) = 0)

theorem separator_nonzero (L : ℂ → ℂ) (r : ℕ) (h : SignSeparator L r) :
    ∃ j ≤ r, iteratedDeriv j L 1 ≠ 0 := by
  obtain ⟨w,t,p,k,c,hk,hi,hn,hs,hm⟩ := h
  obtain ⟨j,hj,hne⟩ := FearlessMoment.separator_forces_moment volume w t p k c hi hn hs
  exact ⟨p+2*j,by omega,fun hz => hne (hm j hj hz)⟩

theorem whole_from_separator
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧
        (∀ j < Module.finrank ℤ E.Point, iteratedDeriv j L 1 = 0) ∧
        SignSeparator L (Module.finrank ℤ E.Point)) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨L,hL,hlo,hs⟩ := h E
  exact FearlessMomentClose.close_from_moment E L hL hlo (separator_nonzero L _ hs)

#print axioms separator_nonzero
#print axioms whole_from_separator
end FearlessMomentShot
