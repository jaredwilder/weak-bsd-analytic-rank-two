import FearlessRecurrence
import Mathlib
/-! Genuine recurrence controls: the quadratic parameter is observable
at the second coefficient; identical first coefficients do not hide it. -/
namespace FearlessRecurrenceControls
open PowerSeries

theorem coefficient_two (F : PowerSeries ℤ) (a b : ℤ)
    (h : F * (1 - C a*X + C b*X^2) = 1) :
    F.coeff 2 = a^2-b := by
  obtain ⟨h0,h1,hr⟩ := FearlessRecurrence.reciprocal_coefficients F a b h
  have he := hr 0
  norm_num at he
  have h0' : F.constantCoeff = 1 := by simpa using h0
  rw [h1,h0',mul_one] at he
  simpa [pow_two] using he

theorem same_trace_wrong_quadratic_rejected (F G : PowerSeries ℤ) (a b c : ℤ)
    (hf : F * (1 - C a*X + C b*X^2) = 1)
    (hg : G * (1 - C a*X + C c*X^2) = 1)
    (hne : b ≠ c) :
    F.coeff 1 = G.coeff 1 ∧ F.coeff 2 ≠ G.coeff 2 := by
  have h1 := (FearlessRecurrence.reciprocal_coefficients F a b hf).2.1
  have h2 := (FearlessRecurrence.reciprocal_coefficients G a c hg).2.1
  refine ⟨h1.trans h2.symm,?_⟩
  rw [coefficient_two F a b hf,coefficient_two G a c hg]
  intro h; apply hne; linarith

theorem positive_unit_reciprocal :
    (1:PowerSeries ℤ) * (1-C 0*X+C 0*X^2) = 1 := by simp

theorem positive_unit_second : (1:PowerSeries ℤ).coeff 2 = 0 := by
  simpa using coefficient_two 1 0 0 positive_unit_reciprocal

theorem negative_zero_reciprocal (a b : ℤ) :
    ¬ ((0:PowerSeries ℤ) * (1-C a*X+C b*X^2) = 1) := by simp

#print axioms coefficient_two
#print axioms same_trace_wrong_quadratic_rejected
#print axioms positive_unit_reciprocal
#print axioms positive_unit_second
#print axioms negative_zero_reciprocal
end FearlessRecurrenceControls
