-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Hecke
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral

open UpperHalfPlane ModularForm Matrix
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Weight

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

/-- a cocycle term qsl delta * (upper-triangular B) is the plain cusp symbol of delta. -/
theorem eConst_qsl_mul_index {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (δ : SL(2, ℤ)) {t : ℕ} (j : Index t) :
    eConst (qsl δ * j.mat) f = symbol δ f := by
  rw [hf.eConst_mul (pos_qsl δ)]
  have h0 : eConst j.mat (f ∣[(2 : ℤ)] qsl δ) = 0 := by
    unfold Index.mat
    exact (hf.slash (qsl δ)).eConst_B j.pos_q _
  rw [h0, zero_add, eConst_symbol]

/-- Mazur-Tate rung 3, cusp form: symbol gamma (T_t f) = sum_i eps(a_i) symbol(delta_i) f, where
M_i * gamma = delta_i * M_j re-sorts each determinant-t representative times gamma. -/
theorem symbol_hecke_cusps {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {N : ℕ} (ε : DirichletCharacter ℂ N)
    {t : ℕ} (ht : 0 < t) (γ : SL(2, ℤ)) :
    ∃ δ : Index t → SL(2, ℤ), (∀ i, ∃ j : Index t, i.intMat * γ.val = (δ i).val * j.intMat) ∧
      symbol γ (op 0 ε t f) = ∑ i : Index t, ε i.a * symbol (δ i) f := by
  choose δ j hdec using fun i : Index t =>
    Index.reps ht (i.intMat * γ.val) (by rw [det_mul, i.det, γ.property, mul_one])
  refine ⟨δ, fun i => ⟨j i, hdec i⟩, ?_⟩
  rw [symbol_hecke hf]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  have g := congrArg Index.toQ (hdec i)
  rw [map_mul, map_mul, i.cast_mat, (j i).cast_mat] at g
  have hM : i.mat * qsl γ = qsl (δ i) * (j i).mat := Units.ext g
  rw [hM, eConst_qsl_mul_index hf]


/-- Mazur-Tate rung 3, the distribution relation: for a T_t-eigenform (T_t f = a_t f),
a_t * symbol gamma f = sum_i eps(a_i) * symbol(delta_i) f, with delta_i(inf) = (a_i gamma(inf) + b_i)/d_i
(cusp_ratio_of_reps). For gamma reaching a/m and t = p: a_p [a/m] = sum_k [(a+km)/(pm)] + eps(p) [pa/m]. -/
theorem distribution_relation {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {N : ℕ} (ε : DirichletCharacter ℂ N)
    {t : ℕ} (ht : 0 < t) (at_ : ℂ) (heig : op 0 ε t f = at_ • f) (γ : SL(2, ℤ)) :
    ∃ δ : Index t → SL(2, ℤ), (∀ i, ∃ j : Index t, i.intMat * γ.val = (δ i).val * j.intMat) ∧
      at_ * symbol γ f = ∑ i : Index t, ε i.a * symbol (δ i) f := by
  obtain ⟨δ, hδ, hsum⟩ := symbol_hecke_cusps hf ε ht γ
  refine ⟨δ, hδ, ?_⟩
  rw [← hsum, heig, map_smul, smul_eq_mul]

theorem distribution_relation' {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {N : ℕ} (ε : DirichletCharacter ℂ N)
    {t : ℕ} (ht : 0 < t) (at_ : ℂ) (heig : op 0 ε t f = at_ • f) (γ : SL(2, ℤ)) :
    ∃ δ : Index t → SL(2, ℤ), (∀ i, ∃ j : Index t, i.intMat * γ.val = (δ i).val * j.intMat) ∧
      at_ * symbol γ f = ∑ i : Index t, ε i.a * symbol (δ i) f := by
  obtain ⟨δ, hδ, hsum⟩ := symbol_hecke_cusps hf ε ht γ
  exact ⟨δ, hδ, by rw [← hsum, heig, LinearMap.map_smul, smul_eq_mul]⟩

end OAI.NumberTheory.Transcendence.MixedTate.Modular

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.eConst_qsl_mul_index
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol_hecke_cusps
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.distribution_relation
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.distribution_relation'
