import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral

open UpperHalfPlane ModularForm
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

theorem symbol_mul_upper {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (γ δ : SL(2, ℤ)) (hδ : δ 1 0 = 0) :
    symbol (γ * δ) f = symbol γ f := by
  rw [← eConst_symbol, ← eConst_symbol, map_mul, hf.eConst_mul (pos_qsl γ)]
  rw [(hf.slash (qsl γ)).eConst_upper (pos_qsl δ) (by simp [qsl_apply, hδ])]
  simp

/-- Case B, left side: an upper-triangular tau that fixes f (tau = T^k with f 1-periodic, or -1 in
weight 2) leaves the cusp symbol unchanged. -/
theorem symbol_upper_mul {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (τ γ : SL(2, ℤ)) (hτ : τ 1 0 = 0)
    (hfix : f ∣[(2 : ℤ)] qsl τ = f) :
    symbol (τ * γ) f = symbol γ f := by
  rw [← eConst_symbol, ← eConst_symbol, map_mul, hf.eConst_mul (pos_qsl τ), hfix,
    hf.eConst_upper (pos_qsl τ) (by simp [qsl_apply, hτ]), add_zero]

/-- Case B in full: gamma2 = tau * gamma1 * delta with tau, delta upper-triangular and tau fixing f
(the shape of any two SL2(Z) matrices reaching the same cusp mod 1) gives the same symbol. -/
theorem symbol_cusp_well_defined {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (τ γ δ : SL(2, ℤ))
    (hτ : τ 1 0 = 0) (hδ : δ 1 0 = 0) (hfix : f ∣[(2 : ℤ)] qsl τ = f) :
    symbol (τ * γ * δ) f = symbol γ f := by
  rw [symbol_mul_upper hf _ δ hδ, symbol_upper_mul hf τ γ hτ hfix]

end OAI.NumberTheory.Transcendence.MixedTate.Modular

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol_upper_mul
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol_cusp_well_defined
