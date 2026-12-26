-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Hecke
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral

open UpperHalfPlane ModularForm
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Weight

/-- Mazur-Tate rung 3 core, the Hecke trick on modular symbols: for a weight-2 Global form,
symbol gamma (T_t f) = sum over the determinant-t upper-triangular representatives i of
eps(a_i) * eConst (M_i * gamma) f.  No q-expansion: the cocycle law plus eConst = 0 on upper-triangular M_i. -/
theorem symbol_hecke {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {N : ℕ} (ε : DirichletCharacter ℂ N) (t : ℕ)
    (γ : SL(2, ℤ)) :
    symbol γ (op 0 ε t f) = ∑ i : Index t, ε i.a * eConst (i.mat * qsl γ) f := by
  rw [op_eq_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, smul_eq_mul]
  congr 1
  have hw : wt 0 = (2 : ℤ) := by simp [wt]
  rw [hw, ← eConst_symbol, hf.eConst_mul i.det_pos, show eConst i.mat f = 0 from hf.eConst_B i.pos_q _,
    add_zero]

theorem symbol_hecke' {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {N : ℕ} (ε : DirichletCharacter ℂ N) (t : ℕ)
    (γ : SL(2, ℤ)) :
    symbol γ (op 0 ε t f) = ∑ i : Index t, ε i.a * eConst (i.mat * qsl γ) f := by
  rw [op_eq_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.map_smul, smul_eq_mul]
  have hw : wt 0 = (2 : ℤ) := rfl
  have h0 : eConst i.mat f = 0 := by
    unfold Index.mat
    exact hf.eConst_B i.pos_q _
  rw [hw, ← eConst_symbol, hf.eConst_mul i.det_pos, h0, add_zero]

end OAI.NumberTheory.Transcendence.MixedTate.Modular

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol_hecke
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol_hecke'
