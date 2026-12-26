-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Hecke

open UpperHalfPlane ModularForm Matrix
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym

open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight

/-- the cusp q reached inside G: Bmat 1 q 1 * S sends i-infinity to q. -/
noncomputable def cuspMat (q : ℚ) : G := Bmat 1 q 1 * qsl ModularGroup.S

noncomputable def cuspSym (q : ℚ) (f : ℍ → ℂ) : ℂ := eConst (cuspMat q) f

theorem pos_one (q : ℚ) : 0 < (Bmat (1 : ℚ) q 1).det.val := pos_B (by norm_num) q

theorem Bmat_one_zero : Bmat (1 : ℚ) 0 1 = 1 := by
  apply Units.ext
  rw [val_B (by norm_num : (0 : ℚ) < 1 * 1)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem cuspSym_zero (f : ℍ → ℂ) : cuspSym 0 f = symbol ModularGroup.S f := by
  rw [cuspSym, cuspMat, Bmat_one_zero, one_mul, eConst_symbol]

theorem cuspSym_eq_symbol_S_slash {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (q : ℚ) :
    cuspSym q f = symbol ModularGroup.S (f ∣[(2 : ℤ)] Bmat 1 q 1) := by
  rw [cuspSym, cuspMat, hf.eConst_mul (pos_one q), hf.eConst_B (by norm_num : (0 : ℚ) < 1 * 1) q,
    add_zero, eConst_symbol]

theorem Bmat_add (q n : ℚ) : Bmat (1 : ℚ) (q + n) 1 = Bmat 1 n 1 * Bmat 1 q 1 := by
  apply Units.ext
  rw [Units.val_mul, val_B (by norm_num : (0 : ℚ) < 1 * 1), val_B (by norm_num : (0 : ℚ) < 1 * 1),
    val_B (by norm_num : (0 : ℚ) < 1 * 1)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- period-1 invariance: the cusp symbol only sees q mod 1. -/
theorem cuspSym_add_int {f : ℍ → ℂ} (hf : Global (2 : ℤ) f)
    (hper : ∀ n : ℤ, f ∣[(2 : ℤ)] Bmat 1 (n : ℚ) 1 = f) (q : ℚ) (n : ℤ) :
    cuspSym (q + n) f = cuspSym q f := by
  rw [cuspSym, cuspMat, Bmat_add, mul_assoc, hf.eConst_mul (pos_one _), hper n,
    hf.eConst_B (by norm_num : (0 : ℚ) < 1 * 1) _, add_zero]
  rfl

/-- the general Hecke-term lemma: if U * cuspMat q = cuspMat q' * V with U, V upper-triangular in G,
then the U-slashed symbol at q is the plain symbol at q'. -/
theorem cuspSym_slash_of_identity {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {a b d a' b' d' : ℚ}
    (hU : 0 < a * d) (hV : 0 < a' * d') (q q' : ℚ)
    (hid : Bmat a b d * cuspMat q = cuspMat q' * Bmat a' b' d') :
    eConst (cuspMat q) (f ∣[(2 : ℤ)] Bmat a b d) = cuspSym q' f := by
  have e1 := hf.eConst_mul (pos_B hU b) (cuspMat q)
  rw [hid, hf.eConst_B hU b, add_zero] at e1
  have hq' : 0 < (cuspMat q').det.val := by
    rw [cuspMat, map_mul]; exact mul_pos (pos_one q') (pos_qsl _)
  rw [← e1, hf.eConst_mul hq', (hf.slash (cuspMat q')).eConst_B hV b', zero_add]
  rfl


theorem qsl_S_val : (qsl ModularGroup.S).val = !![(0 : ℚ), -1; 1, 0] := by
  ext i j
  rw [qsl_apply]
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

/-- the one matrix identity behind both Hecke terms:
Bmat a b d * cuspMat q = cuspMat ((a q + b)/d) * Bmat d 0 a. -/
theorem hecke_identity {a b d : ℚ} (h : 0 < a * d) (q : ℚ) :
    Bmat a b d * cuspMat q = cuspMat ((a * q + b) / d) * Bmat d 0 a := by
  have hd : d ≠ 0 := by rintro rfl; simp at h
  have h' : 0 < d * a := by linarith [mul_comm a d]
  apply Units.ext
  rw [cuspMat, cuspMat, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, val_B h, val_B h',
    val_B (by norm_num : (0 : ℚ) < 1 * 1), val_B (by norm_num : (0 : ℚ) < 1 * 1), qsl_S_val,
    Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

theorem hecke_identity' {a b d : ℚ} (h : 0 < a * d) (q : ℚ) :
    Bmat a b d * cuspMat q = cuspMat ((a * q + b) / d) * Bmat d 0 a := by
  have hd : d ≠ 0 := by rintro rfl; simp at h
  have h' : 0 < d * a := by linarith [mul_comm a d]
  apply Units.ext
  simp only [cuspMat, Units.val_mul, val_B h, val_B h', val_B (by norm_num : (0 : ℚ) < 1 * 1), qsl_S_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp <;> ring

/-- Rung 3 on cuspSym, all of T_t at once: the cusp symbol of T_t f at q is the eps-weighted sum of
cusp symbols at the Hecke images (a_i q + b_i)/d_i. -/
theorem cuspSym_hecke {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {N : ℕ} (ε : DirichletCharacter ℂ N)
    (t : ℕ) (q : ℚ) :
    eConst (cuspMat q) (op 0 ε t f) =
      ∑ i : Index t, ε i.a * cuspSym (((i.a : ℚ) * q + i.b) / i.d) f := by
  have hw : wt 0 = (2 : ℤ) := by simp [wt]
  have hlin : ∀ g h : ℍ → ℂ, eConst (cuspMat q) (g + h) = eConst (cuspMat q) g + eConst (cuspMat q) h := by
    intro g h; simp [eConst, SlashAction.add_slash]; ring
  rw [op_eq_sum]
  rw [show eConst (cuspMat q) (∑ i : Index t, ε i.a • f ∣[wt 0] i.mat) =
      ∑ i : Index t, eConst (cuspMat q) (ε i.a • f ∣[wt 0] i.mat) from by
    simp only [eConst, SlashAction.sum_slash, Finset.sum_apply, map_sum]
    rw [← Finset.sum_sub_distrib]]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hq : 0 < (cuspMat q).det.val := by rw [cuspMat, map_mul]; exact mul_pos (pos_one q) (pos_qsl _)
  rw [hw]
  have hs : eConst (cuspMat q) (ε i.a • f ∣[(2 : ℤ)] i.mat) = ε i.a * eConst (cuspMat q) (f ∣[(2 : ℤ)] i.mat) := by
    simp [eConst, rat_smul_slash hq, mul_sub]
  rw [hs]
  congr 1
  unfold Index.mat
  exact cuspSym_slash_of_identity hf i.pos_q (by nlinarith [i.pos_q]) q _ (hecke_identity i.pos_q q)

/-- the pointwise distribution law for an eigenform T_t f = a_t f:
a_t * cuspSym q f = sum_i eps(a_i) cuspSym((a_i q + b_i)/d_i) f. -/
theorem cuspSym_distribution {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {N : ℕ} (ε : DirichletCharacter ℂ N)
    (t : ℕ) (at_ : ℂ) (heig : op 0 ε t f = at_ • f) (q : ℚ) :
    at_ * cuspSym q f = ∑ i : Index t, ε i.a * cuspSym (((i.a : ℚ) * q + i.b) / i.d) f := by
  have hq : 0 < (cuspMat q).det.val := by rw [cuspMat, map_mul]; exact mul_pos (pos_one q) (pos_qsl _)
  rw [← cuspSym_hecke hf ε t q, heig, cuspSym]
  simp [eConst, rat_smul_slash hq, mul_sub]


/-- Index p for a prime p: the representatives are (1, k, p) for k < p and (p, 0, 1). -/
theorem sum_index_prime {p : ℕ} (hp : p.Prime) (g : ℕ → ℕ → ℕ → ℂ) :
    ∑ i : Index p, g i.a i.b i.d = ∑ k ∈ Finset.range p, g 1 k p + g p 0 1 := by
  change ∑ i : (Σ a : p.divisors, Fin (p / a.val)), g i.1.val i.2.val (p / i.1.val) = _
  rw [Fintype.sum_sigma]
  rw [Finset.sum_coe_sort p.divisors (fun a => ∑ b : Fin (p / a), g a b.val (p / a))]
  rw [hp.divisors, Finset.sum_pair (Nat.Prime.one_lt hp).ne]
  rw [Nat.div_one, Nat.div_self hp.pos, Fin.sum_univ_eq_sum_range (fun b => g 1 b p)]
  simp

/-- the wired rung-3 relation on cuspSym at q = a/p^n (n >= 1), trivial character value at p. -/
theorem cuspSym_rel_prime {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {N : ℕ} (ε : DirichletCharacter ℂ N)
    {p : ℕ} (hp : p.Prime) (hε : ε (p : ZMod N) = 1) (ap : ℂ) (heig : op 0 ε p f = ap • f)
    (n : ℕ) (hn : 1 ≤ n) (a : ℤ) :
    ∑ k ∈ Finset.range p, cuspSym (((a : ℚ) + k * (p : ℚ) ^ n) / (p : ℚ) ^ (n + 1)) f =
      ap * cuspSym ((a : ℚ) / (p : ℚ) ^ n) f - cuspSym ((a : ℚ) / (p : ℚ) ^ (n - 1)) f := by
  have hd := cuspSym_distribution hf ε p ap heig ((a : ℚ) / (p : ℚ) ^ n)
  rw [sum_index_prime hp (fun A B D => ε (A : ZMod N) * cuspSym (((A : ℚ) * ((a : ℚ) / (p : ℚ) ^ n) + B) / D) f)] at hd
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e2 : (((p : ℕ) : ℚ) * ((a : ℚ) / (p : ℚ) ^ n) + ((0 : ℕ) : ℚ)) / ((1 : ℕ) : ℚ) =
      (a : ℚ) / (p : ℚ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.cast_one, Nat.cast_zero, add_zero, div_one, pow_succ]
    field_simp
  rw [e2] at hd
  simp only [Nat.cast_one, map_one, one_mul, hε] at hd
  rw [hd]
  have e3 : ∀ k ∈ Finset.range p, cuspSym (((a : ℚ) / (p : ℚ) ^ n + (k : ℚ)) / (p : ℚ)) f =
      cuspSym (((a : ℚ) + k * (p : ℚ) ^ n) / (p : ℚ) ^ (n + 1)) f := by
    intro k _
    congr 1
    rw [pow_succ]
    field_simp
  rw [Finset.sum_congr rfl e3]
  ring

end OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_zero
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_eq_symbol_S_slash
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_add_int
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_slash_of_identity
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.qsl_S_val
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.hecke_identity
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.hecke_identity'
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_hecke
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_distribution
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.sum_index_prime
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_rel_prime
