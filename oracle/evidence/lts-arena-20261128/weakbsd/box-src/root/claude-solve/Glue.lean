import Mathlib

/-!
# (c) the twist glue, core: the completed value at s = 1 IS a modular symbol (/solve step 17, Claude Opus 5.5)

If the kernel is a q-series on the imaginary axis, Fr(x) = κ·f(i·b·x) (the bridge's Fr is E41's own
q-series f41 at scaled height), then mellin Fr at s = 1 = κ·b⁻¹·φ_f(0), where φ_f(0) = ∫_{t>0} f(i t) dt.
Pure change of variables - no modularity, no integrability hypothesis. With
weakBSD_rank_two_of_manin_drinfeld (CLEAN) this ties the E41 close to Manin-Drinfeld data for f41 itself.
-/

open Complex Real MeasureTheory

namespace Glue

noncomputable def φ (f : ℂ → ℂ) (r : ℝ) : ℂ := ∫ t : ℝ in Set.Ioi 0, f (r + I * t)

theorem mellin_one_symbol (Fr : ℝ → ℝ) (f : ℂ → ℂ) (κ b : ℝ) (hb : 0 < b)
    (hF : ∀ x : ℝ, 0 < x → (Fr x : ℂ) = κ * f (I * (b * x))) :
    mellin (fun x => (Fr x : ℂ)) 1 = κ * b⁻¹ * φ f 0 := by
  unfold mellin
  have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), ((x : ℂ) ^ ((1 : ℂ) - 1)) • (Fr x : ℂ) = κ * f (I * (b * x)) := by
    intro x hx
    rw [sub_self, Complex.cpow_zero, one_smul]
    exact hF x hx
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul]
  have := integral_comp_mul_left_Ioi (fun u : ℝ => f (I * u)) (0 : ℝ) hb
  simp only [mul_zero] at this
  have e : ∀ x : ℝ, f (I * (b * x)) = (fun u : ℝ => f (I * u)) (b * x) := by
    intro x; simp only; push_cast; ring_nf
  simp_rw [e]
  rw [this, φ]
  simp only [Complex.ofReal_zero, zero_add, real_smul]
  push_cast
  ring

end Glue

#print axioms Glue.mellin_one_symbol
