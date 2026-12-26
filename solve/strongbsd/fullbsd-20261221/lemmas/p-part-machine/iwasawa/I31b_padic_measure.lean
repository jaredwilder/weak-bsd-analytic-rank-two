-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Hecke
import Mathlib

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


noncomputable def muAlpha (φ : ℕ → ℤ → ℂ) (α : ℂ) (n : ℕ) (a : ℤ) : ℂ :=
  α⁻¹ ^ n * (φ n a - α⁻¹ * φ (n - 1) a)

theorem key_of_root {α ap : ℂ} {p : ℕ} (hα0 : α ≠ 0) (hα : α ^ 2 - ap * α + p = 0) :
    ap * α⁻¹ - p * α⁻¹ ^ 2 = 1 := by
  have hinv : α⁻¹ * α = 1 := inv_mul_cancel₀ hα0
  linear_combination (-(α⁻¹) ^ 2) * hα + (-(ap * α⁻¹ - 1 - α⁻¹ * α)) * hinv

/-- rung 4 for n >= 1 (the level where the rung-3 relation holds). -/
theorem muAlpha_distribution_ge_one (φ : ℕ → ℤ → ℂ) {α ap : ℂ} {p : ℕ} (hα0 : α ≠ 0)
    (hα : α ^ 2 - ap * α + p = 0)
    (hper : ∀ n (a : ℤ) (k : ℕ), φ n (a + k * (p : ℤ) ^ n) = φ n a)
    (n : ℕ) (hn : 1 ≤ n) (a : ℤ)
    (hrel : ∑ k ∈ Finset.range p, φ (n + 1) (a + k * (p : ℤ) ^ n) = ap * φ n a - φ (n - 1) a) :
    ∑ k ∈ Finset.range p, muAlpha φ α (n + 1) (a + k * (p : ℤ) ^ n) = muAlpha φ α n a := by
  have key := key_of_root hα0 hα
  have hs : ∑ k ∈ Finset.range p, (φ (n + 1) (a + k * (p : ℤ) ^ n) - α⁻¹ * φ (n + 1 - 1) (a + k * (p : ℤ) ^ n)) =
      ap * φ n a - φ (n - 1) a - p * α⁻¹ * φ n a := by
    rw [Finset.sum_sub_distrib, hrel]
    simp only [Nat.add_sub_cancel, hper]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  simp only [muAlpha]
  rw [← Finset.mul_sum, hs, pow_succ]
  linear_combination (α⁻¹ ^ n * φ n a) * key

/-- the modular-symbol values at level p^n. -/
noncomputable def phiCusp (f : ℍ → ℂ) (p : ℕ) (n : ℕ) (a : ℤ) : ℂ := cuspSym ((a : ℚ) / (p : ℚ) ^ n) f

/-- Rung 4 on the library's own modular symbols: mu_{f,alpha} built from cuspSym is a p-adic
distribution (compatible under a + p^n Z_p = union of a + k p^n + p^(n+1) Z_p) at every level n >= 1. -/
theorem muCusp_distribution {f : ℍ → ℂ} (hf : Global (2 : ℤ) f)
    (hperf : ∀ n : ℤ, f ∣[(2 : ℤ)] Bmat 1 (n : ℚ) 1 = f)
    {N : ℕ} (ε : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) (hε : ε (p : ZMod N) = 1)
    (ap : ℂ) (heig : op 0 ε p f = ap • f) {α : ℂ} (hα0 : α ≠ 0) (hα : α ^ 2 - ap * α + p = 0)
    (n : ℕ) (hn : 1 ≤ n) (a : ℤ) :
    ∑ k ∈ Finset.range p, muAlpha (phiCusp f p) α (n + 1) (a + k * (p : ℤ) ^ n) =
      muAlpha (phiCusp f p) α n a := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hper : ∀ m (b : ℤ) (k : ℕ), phiCusp f p m (b + k * (p : ℤ) ^ m) = phiCusp f p m b := by
    intro m b k
    unfold phiCusp
    have : (((b + k * (p : ℤ) ^ m : ℤ) : ℚ) / (p : ℚ) ^ m) = (b : ℚ) / (p : ℚ) ^ m + ((k : ℤ) : ℚ) := by
      push_cast; field_simp
    rw [this, cuspSym_add_int hf hperf]
  refine muAlpha_distribution_ge_one (phiCusp f p) hα0 hα hper n hn a ?_
  unfold phiCusp
  have hr := cuspSym_rel_prime hf ε hp hε ap heig n hn a
  rw [← hr]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 2
  push_cast
  ring


section PadicMeasure
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
noncomputable def muAlphaM (φ : ℕ → ℤ → V) (α : K) (n : ℕ) (a : ℤ) : V :=
  α⁻¹ ^ n • (φ n a - α⁻¹ • φ (n - 1) a)

theorem key_of_rootK' {α ap : K} {p : ℕ} (hα0 : α ≠ 0) (hα : α ^ 2 - ap * α + p = 0) :
    ap * α⁻¹ - p * α⁻¹ ^ 2 = 1 := by
  have hinv : α⁻¹ * α = 1 := inv_mul_cancel₀ hα0
  linear_combination (-(α⁻¹) ^ 2) * hα + (-(ap * α⁻¹ - 1 - α⁻¹ * α)) * hinv

/-- Rung 4 in any K-module: periodicity + the Hecke relation (with a_p in K) + alpha a root of
X^2 - a_p X + p give the distribution law for mu at every level n >= 1. -/
theorem muAlphaM_distribution (φ : ℕ → ℤ → V) {α ap : K} {p : ℕ} (hα0 : α ≠ 0)
    (hα : α ^ 2 - ap * α + p = 0)
    (hper : ∀ n (a : ℤ) (k : ℕ), φ n (a + k * (p : ℤ) ^ n) = φ n a)
    (n : ℕ) (a : ℤ)
    (hrel : ∑ k ∈ Finset.range p, φ (n + 1) (a + k * (p : ℤ) ^ n) = ap • φ n a - φ (n - 1) a) :
    ∑ k ∈ Finset.range p, muAlphaM φ α (n + 1) (a + k * (p : ℤ) ^ n) = muAlphaM φ α n a := by
  have key := key_of_rootK' hα0 hα
  simp only [muAlphaM, Nat.add_sub_cancel]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, hrel]
  simp only [hper, Finset.sum_const, Finset.card_range]
  have hX : α⁻¹ ^ (n + 1) • (ap • φ n a - φ (n - 1) a - α⁻¹ • (p • φ n a)) =
      α⁻¹ ^ n • ((α⁻¹ * ap - p * α⁻¹ ^ 2) • φ n a - α⁻¹ • φ (n - 1) a) := by
    rw [← Nat.cast_smul_eq_nsmul K]
    module
  rw [hX, show α⁻¹ * ap - p * α⁻¹ ^ 2 = 1 by linear_combination key, one_smul]

end PadicMeasure

/-- the p-adic coordinates of the plus-part modular symbols: 1 ⊗ Re cuspSym(a/p^n) f in Q_p ⊗_Z R. -/
noncomputable def phiP (f : ℍ → ℂ) (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ℤ) : TensorProduct ℤ ℚ_[p] ℝ :=
  (1 : ℚ_[p]) ⊗ₜ (cuspSym ((a : ℚ) / (p : ℚ) ^ n) f).re

/-- The p-adic Mazur-Swinnerton-Dyer distribution of a weight-2 eigenform: with alpha in Q_p a root of
X^2 - a_p X + p, mu_n(a) = alpha^-n (phiP_n(a) - alpha^-1 phiP_(n-1)(a)) satisfies the distribution law
at every level n >= 1, in the Q_p-module Q_p ⊗_Z R. -/
theorem padic_msd_distribution {f : ℍ → ℂ} (hf : Global (2 : ℤ) f)
    (hperf : ∀ n : ℤ, f ∣[(2 : ℤ)] Bmat 1 (n : ℚ) 1 = f)
    {N : ℕ} (ε : DirichletCharacter ℂ N) {p : ℕ} [hpF : Fact p.Prime] (hε : ε (p : ZMod N) = 1)
    (ap : ℤ) (heig : op 0 ε p f = (ap : ℂ) • f) {α : ℚ_[p]} (hα0 : α ≠ 0)
    (hα : α ^ 2 - (ap : ℚ_[p]) * α + p = 0) (n : ℕ) (hn : 1 ≤ n) (a : ℤ) :
    ∑ k ∈ Finset.range p, muAlphaM (phiP f p) α (n + 1) (a + k * (p : ℤ) ^ n) =
      muAlphaM (phiP f p) α n a := by
  have hp := hpF.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hper : ∀ m (b : ℤ) (k : ℕ), phiP f p m (b + k * (p : ℤ) ^ m) = phiP f p m b := by
    intro m b k
    unfold phiP
    have : (((b + k * (p : ℤ) ^ m : ℤ) : ℚ) / (p : ℚ) ^ m) = (b : ℚ) / (p : ℚ) ^ m + ((k : ℤ) : ℚ) := by
      push_cast; field_simp
    rw [this, cuspSym_add_int hf hperf]
  refine muAlphaM_distribution (phiP f p) hα0 hα hper n a ?_
  have hr := cuspSym_rel_prime hf ε hp hε (ap : ℂ) heig n hn a
  have hre := congrArg Complex.re hr
  simp only [Complex.re_sum, Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero] at hre
  unfold phiP
  rw [← TensorProduct.tmul_sum]
  have e1 : ∑ k ∈ Finset.range p, (cuspSym (((a + k * (p : ℤ) ^ n : ℤ) : ℚ) / (p : ℚ) ^ (n + 1)) f).re =
      ∑ k ∈ Finset.range p, (cuspSym (((a : ℚ) + k * (p : ℚ) ^ n) / (p : ℚ) ^ (n + 1)) f).re := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    push_cast; rfl
  rw [e1, hre, TensorProduct.tmul_sub]
  congr 1
  rw [show (ap : ℝ) * (cuspSym ((a : ℚ) / (p : ℚ) ^ n) f).re =
      ap • (cuspSym ((a : ℚ) / (p : ℚ) ^ n) f).re from (zsmul_eq_mul _ _).symm,
    TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ_[p]]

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
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.muAlpha_distribution_ge_one
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.muCusp_distribution
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.padic_msd_distribution
