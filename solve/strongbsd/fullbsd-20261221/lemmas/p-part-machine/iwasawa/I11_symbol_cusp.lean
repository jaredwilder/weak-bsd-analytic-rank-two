import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral

open UpperHalfPlane ModularForm
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

/-- Mazur-Tate rung 1: the modular symbol at a cusp does not depend on the matrix that reaches it -
right multiplication by an upper-triangular delta (gamma and gamma*T^n have the same first column) leaves
symbol gamma f unchanged, for every weight-2 Global form f. -/
theorem symbol_mul_upper {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (γ δ : SL(2, ℤ)) (hδ : δ 1 0 = 0) :
    symbol (γ * δ) f = symbol γ f := by
  rw [← eConst_symbol, ← eConst_symbol, map_mul, hf.eConst_mul (pos_qsl γ)]
  rw [(hf.slash (qsl γ)).eConst_upper (pos_qsl δ) (by simp [qsl_apply, hδ])]
  simp

theorem symbol_mul_upper' {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (γ δ : SL(2, ℤ)) (hδ : δ 1 0 = 0) :
    symbol (γ * δ) f = symbol γ f := by
  have h0 : eConst (qsl δ) (f ∣[(2 : ℤ)] qsl γ) = 0 :=
    (hf.slash (qsl γ)).eConst_upper (pos_qsl δ) (by rw [qsl_apply, hδ]; simp)
  rw [← eConst_symbol, ← eConst_symbol, map_mul, hf.eConst_mul (pos_qsl γ), h0, zero_add]

theorem symbol_mul_upper'' {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (γ δ : SL(2, ℤ)) (hδ : δ 1 0 = 0) :
    symbol (γ * δ) f = symbol γ f := by
  have h0 : eConst (qsl δ) (f ∣[(2 : ℤ)] qsl γ) = 0 :=
    (hf.slash (qsl γ)).eConst_upper (pos_qsl δ) (by
      show ((qsl δ).val 1 0) = 0
      rw [qsl_apply, hδ]; simp)
  rw [← eConst_symbol, ← eConst_symbol, map_mul, hf.eConst_mul (pos_qsl γ), h0, zero_add]

end OAI.NumberTheory.Transcendence.MixedTate.Modular

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol_mul_upper
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol_mul_upper'
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol_mul_upper''
