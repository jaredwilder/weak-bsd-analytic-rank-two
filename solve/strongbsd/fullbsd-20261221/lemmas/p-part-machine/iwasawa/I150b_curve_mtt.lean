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


/-- the factorisation qsl gamma = cuspMat (a/c) * Bmat c d (1/c) for gamma = (a b; c d) in SL2(Z), c != 0. -/
theorem qsl_eq_cuspMat_mul (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) :
    qsl γ = cuspMat ((γ 0 0 : ℚ) / γ 1 0) * Bmat (γ 1 0 : ℚ) (γ 1 1) (1 / (γ 1 0 : ℚ)) := by
  have hcq : (γ 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
  have hpos : (0 : ℚ) < (γ 1 0 : ℚ) * (1 / (γ 1 0 : ℚ)) := by rw [mul_one_div_cancel hcq]; norm_num
  have hdet : (γ 0 0 : ℚ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.property
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  apply Units.ext
  rw [cuspMat, Units.val_mul, Units.val_mul, val_B hpos, val_B (by norm_num : (0 : ℚ) < 1 * 1), qsl_S_val,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  rw [qsl_apply]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> first | linear_combination -hdet | linear_combination hdet | ring

/-- **the cusp symbol of a matrix is the cusp symbol at its cusp**: symbol gamma f = cuspSym (a/c) f. -/
theorem symbol_eq_cuspSym {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) (γ : SL(2, ℤ)) (hc : γ 1 0 ≠ 0) :
    symbol γ f = cuspSym ((γ 0 0 : ℚ) / γ 1 0) f := by
  have hcq : (γ 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
  have hpos : (0 : ℚ) < (γ 1 0 : ℚ) * (1 / (γ 1 0 : ℚ)) := by rw [mul_one_div_cancel hcq]; norm_num
  have hq : 0 < (cuspMat ((γ 0 0 : ℚ) / γ 1 0)).det.val := by
    rw [cuspMat, map_mul]; exact mul_pos (pos_one _) (pos_qsl _)
  rw [← eConst_symbol, qsl_eq_cuspMat_mul γ hc, hf.eConst_mul hq,
    (hf.slash _).eConst_B hpos _, zero_add]
  rfl


/-- **the Hecke index set at a prime**: Index p = {a = 1, d = p, b < p} + {a = p, d = 1, b = 0}. -/
theorem index_prime_sum {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : p.Prime) (G : ℕ → ℕ → ℕ → M) :
    ∑ i : Index p, G i.a i.b i.d = ∑ j ∈ Finset.range p, G 1 j p + G p 0 1 := by
  change ∑ i : (Σ a : p.divisors, Fin (p / a.val)), G i.1.val i.2.val (p / i.1.val) = _
  rw [Fintype.sum_sigma, show (Finset.univ : Finset ↥p.divisors) = p.divisors.attach from rfl,
    Finset.sum_attach p.divisors (fun a => ∑ b : Fin (p / a), G a b.val (p / a)), hp.divisors,
    Finset.sum_pair hp.ne_one.symm]
  rw [Fin.sum_univ_eq_sum_range (fun b => G 1 b (p / 1)) (p / 1),
    Fin.sum_univ_eq_sum_range (fun b => G p b (p / p)) (p / p)]
  simp [Nat.div_self hp.pos]

/-- **the T_p Hecke relation on cusp symbols at a prime**: a_p lam(q) = sum_{j<p} lam((q+j)/p) + lam(p q). -/
theorem cuspSym_hecke_prime {f : ℍ → ℂ} (hf : Global (2 : ℤ) f) {N : ℕ} (ε : DirichletCharacter ℂ N)
    {p : ℕ} (hp : p.Prime) (ap : ℂ) (heig : op 0 ε p f = ap • f) (hεp : ε (p : ZMod N) = 1) (q : ℚ) :
    ap * cuspSym q f = ∑ j ∈ Finset.range p, cuspSym ((q + j) / p) f + cuspSym ((p : ℚ) * q) f := by
  rw [cuspSym_distribution hf ε p ap heig q,
    index_prime_sum hp (fun a b d => ε a * cuspSym (((a : ℚ) * q + b) / d) f)]
  simp [hεp]

end OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym

section MTT
variable {K : Type*} [Field K] (p : ℕ) (lam : ℚ → K) (α : K)

/-- the p-stabilized measure of the ball x + p^n Z_p (x = a/p^n). -/
def mtt (x : ℚ) (n : ℕ) : K := (α⁻¹) ^ n * lam x - (α⁻¹) ^ (n + 1) * lam ((p : ℚ) * x)

theorem key_inv (ap : K) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p) :
    α⁻¹ * ap - (α⁻¹) ^ 2 * p = 1 := by
  have hinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0
  linear_combination (-((α⁻¹) ^ 2)) * hα + (α⁻¹ * α + 1 - α⁻¹ * ap) * hinv

/-- **the MTT distribution relation**: the p balls of level n+1 inside x + p^n Z_p have total mass mu(x, n). -/
theorem mtt_distribution [Fact p.Prime] (ap : K) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p)
    (hper : ∀ x : ℚ, lam (x + 1) = lam x)
    (hT : ∀ x : ℚ, ∑ j ∈ Finset.range p, lam ((x + j) / p) = ap * lam x - lam ((p : ℚ) * x))
    (x : ℚ) (n : ℕ) :
    ∑ j ∈ Finset.range p, mtt p lam α ((x + j) / p) (n + 1) = mtt p lam α x n := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpx : ∀ j : ℕ, (p : ℚ) * ((x + j) / p) = x + j := fun j => by field_simp
  have hj : ∀ j : ℕ, lam (x + j) = lam x := by
    intro j
    induction j with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, hper, ih]
  have hsum : ∑ j ∈ Finset.range p, lam (x + j) = (p : K) * lam x := by
    simp [hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [mtt, hpx]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hT, hsum]
  have key := key_inv p α ap hα0 hα
  linear_combination ((α⁻¹) ^ n * lam x) * key

/-- **the interpolation at the trivial character**: the mass of Z_p^x = Z_p minus pZ_p is (1 - 1/alpha)^2 lam(0). -/
theorem mtt_units_mass : mtt p lam α 0 0 - mtt p lam α 0 1 = (1 - α⁻¹) ^ 2 * lam 0 := by
  simp only [mtt, mul_zero]
  ring

/-- the same mass as the sum over the p-1 unit balls a/p + pZ_p, a = 1..p-1. -/
theorem mtt_units_sum [Fact p.Prime] (ap : K) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p)
    (hper : ∀ x : ℚ, lam (x + 1) = lam x)
    (hT : ∀ x : ℚ, ∑ j ∈ Finset.range p, lam ((x + j) / p) = ap * lam x - lam ((p : ℚ) * x)) :
    ∑ j ∈ Finset.Ico 1 p, mtt p lam α ((j : ℚ) / p) 1 = (1 - α⁻¹) ^ 2 * lam 0 := by
  have hd := mtt_distribution p lam α ap hα0 hα hper hT 0 0
  have hp1 : 0 < p := (Fact.out : p.Prime).pos
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp1] at hd
  simp only [zero_add, Nat.cast_zero, zero_div] at hd
  rw [← mtt_units_mass p lam α, ← hd]
  ring


theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m k : ℕ) :
    ∑ a ∈ Finset.range (m * k), f a = ∑ j ∈ Finset.range k, ∑ b ∈ Finset.range m, f (b + j * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by congr 1; ring

/-- **total mass at every level**: sum_{a < p^n} mu(a/p^n, n+m) = mu(0, m). -/
theorem mtt_total_mass [Fact p.Prime] (ap : K) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p)
    (hper : ∀ x : ℚ, lam (x + 1) = lam x)
    (hT : ∀ x : ℚ, ∑ j ∈ Finset.range p, lam ((x + j) / p) = ap * lam x - lam ((p : ℚ) * x))
    (n m : ℕ) :
    ∑ a ∈ Finset.range (p ^ n), mtt p lam α ((a : ℚ) / (p : ℚ) ^ n) (n + m) = mtt p lam α 0 m := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show p ^ (n + 1) = p ^ n * p from pow_succ p n, sum_range_mul_eq, Finset.sum_comm,
      show n + 1 + m = (n + m) + 1 by omega]
    rw [← ih]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mtt_distribution p lam α ap hα0 hα hper hT ((b : ℚ) / (p : ℚ) ^ n) (n + m)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast
    field_simp
    ring

/-- **the trivial-character value of the level-n Mazur-Tate element**: the mass of the unit balls
a/p^(n+1) + p^(n+1) Z_p (p not dividing a) is (1 - 1/alpha)^2 lam(0) at every level. -/
theorem mtt_theta_trivial [Fact p.Prime] (ap : K) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p)
    (hper : ∀ x : ℚ, lam (x + 1) = lam x)
    (hT : ∀ x : ℚ, ∑ j ∈ Finset.range p, lam ((x + j) / p) = ap * lam x - lam ((p : ℚ) * x))
    (n : ℕ) :
    ∑ a ∈ (Finset.range (p ^ (n + 1))).filter (fun a => ¬ p ∣ a),
      mtt p lam α ((a : ℚ) / (p : ℚ) ^ (n + 1)) (n + 1) = (1 - α⁻¹) ^ 2 * lam 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hall := mtt_total_mass p lam α ap hα0 hα hper hT (n + 1) 0
  rw [add_zero] at hall
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ (n + 1))) (fun a => p ∣ a)
    (fun a => mtt p lam α ((a : ℚ) / (p : ℚ) ^ (n + 1)) (n + 1))
  have himg : (Finset.range (p ^ (n + 1))).filter (fun a => p ∣ a) =
      (Finset.range (p ^ n)).image (fun b => p * b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha, b, rfl⟩
      rw [pow_succ'] at ha
      exact ⟨b, (Nat.mul_lt_mul_left hp).mp ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨by rw [pow_succ']; exact (Nat.mul_lt_mul_left hp).mpr hb, dvd_mul_right p b⟩
  have hdiv : ∑ a ∈ (Finset.range (p ^ (n + 1))).filter (fun a => p ∣ a),
      mtt p lam α ((a : ℚ) / (p : ℚ) ^ (n + 1)) (n + 1) = mtt p lam α 0 1 := by
    rw [himg, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp h),
      ← mtt_total_mass p lam α ap hα0 hα hper hT n 1]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    push_cast
    field_simp
    ring
  rw [hdiv, hall] at hsplit
  rw [← mtt_units_mass p lam α]
  linear_combination hsplit

end MTT

section CurveMTT
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym

/-- **the interpolation for the curve's own modular symbol**: with lam = cuspSym( . ) f for a weight-2 T_p
eigenform f (period 1, eigenvalue a_p, eps(p) = 1) and alpha a unit root of X^2 - a_p X + p, the
Mazur-Tate-Teitelbaum mass of Z_p^x is (1 - 1/alpha)^2 * symbol S f - the quantity of LC38a. -/
theorem curve_mtt_units_mass {f : ℍ → ℂ} (hf : Global (2 : ℤ) f)
    (hper : ∀ n : ℤ, f ∣[(2 : ℤ)] Bmat 1 (n : ℚ) 1 = f) {N : ℕ} (ε : DirichletCharacter ℂ N)
    {p : ℕ} [Fact p.Prime] (ap : ℂ) (heig : op 0 ε p f = ap • f) (hεp : ε (p : ZMod N) = 1)
    (α : ℂ) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p) :
    ∑ j ∈ Finset.Ico 1 p, mtt p (fun q => cuspSym q f) α ((j : ℚ) / p) 1 =
      (1 - α⁻¹) ^ 2 * symbol ModularGroup.S f := by
  rw [← cuspSym_zero]
  refine mtt_units_sum p (fun q => cuspSym q f) α ap hα0 hα (fun x => ?_) (fun x => ?_)
  · simpa using cuspSym_add_int hf hper x 1
  · have h := cuspSym_hecke_prime hf ε (Fact.out : p.Prime) ap heig hεp x
    rw [h]
    ring

/-- the same at every finite level n (trivial-character value of every Mazur-Tate element). -/
theorem curve_mtt_theta_trivial {f : ℍ → ℂ} (hf : Global (2 : ℤ) f)
    (hper : ∀ n : ℤ, f ∣[(2 : ℤ)] Bmat 1 (n : ℚ) 1 = f) {N : ℕ} (ε : DirichletCharacter ℂ N)
    {p : ℕ} [Fact p.Prime] (ap : ℂ) (heig : op 0 ε p f = ap • f) (hεp : ε (p : ZMod N) = 1)
    (α : ℂ) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p) (n : ℕ) :
    ∑ a ∈ (Finset.range (p ^ (n + 1))).filter (fun a => ¬ p ∣ a),
      mtt p (fun q => cuspSym q f) α ((a : ℚ) / (p : ℚ) ^ (n + 1)) (n + 1) =
      (1 - α⁻¹) ^ 2 * symbol ModularGroup.S f := by
  rw [← cuspSym_zero]
  refine mtt_theta_trivial p (fun q => cuspSym q f) α ap hα0 hα (fun x => ?_) (fun x => ?_) n
  · simpa using cuspSym_add_int hf hper x 1
  · have h := cuspSym_hecke_prime hf ε (Fact.out : p.Prime) ap heig hεp x
    rw [h]
    ring

end CurveMTT

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.index_prime_sum
#print axioms OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspSym.cuspSym_hecke_prime
#print axioms curve_mtt_units_mass
#print axioms curve_mtt_theta_trivial
