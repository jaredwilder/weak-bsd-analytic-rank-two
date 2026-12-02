import SpectralEnergy
/-! Full positive Gram theorem for every finite polynomial basis.
The square-coefficient spectrum has no finite rank collapse. -/
namespace FearlessSpectral
open Polynomial
open scoped BigOperators
set_option maxHeartbeats 10000000

noncomputable def poly {d:ℕ} (x:Fin d→ℝ) : ℝ[X] :=
  ∑ i:Fin d, monomial i.val (x i)

theorem poly_coeff {d:ℕ} (x:Fin d→ℝ) (i:Fin d) :
    (poly x).coeff i.val=x i := by
  unfold poly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg (fun h=>hj (Fin.ext h))]
  · simp

theorem poly_nonzero {d:ℕ} (x:Fin d→ℝ) (h:x≠0) : poly x≠0 := by
  intro hz
  apply h
  funext i
  have hh := poly_coeff x i
  rw [hz,coeff_zero] at hh
  exact hh.symm

theorem poly_eval {d:ℕ} (x:Fin d→ℝ) (t:ℝ) :
    (poly x).eval t=∑ i:Fin d,x i*t^i.val := by
  simp [poly,Polynomial.eval_finsetSum,Polynomial.eval_monomial]

noncomputable def moment (E:WeierstrassCurve ℚ) (q:ℝ) (k:ℕ) : ℝ :=
  ∑' n:ℕ,(E.LFunction n:ℝ)^2*q^n*(n:ℝ)^k

theorem moment_summable (E:WeierstrassCurve ℚ) (q:ℝ) (hq:0≤q) (hq1:q<1) (k:ℕ) :
    Summable (fun n:ℕ=>(E.LFunction n:ℝ)^2*q^n*(n:ℝ)^k) := by
  have hnorm : ‖q‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (2+k) hnorm).mul_left (4:ℝ)
  apply Summable.of_norm_bounded hs
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (FearlessLinearHasse.all_curves_linear_coefficient E n) 2
  rw [sq_abs,mul_pow] at h
  calc
    _ ≤ (2*(n:ℝ))^2*q^n*(n:ℝ)^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simpa [mul_pow] using h) (by positivity)) (by positivity)
    _ = _ := by rw [pow_add]; ring

noncomputable def gram (E:WeierstrassCurve ℚ) (q:ℝ) (d:ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j=>moment E q (i.val+j.val)

theorem energy_gram (E:WeierstrassCurve ℚ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (d:ℕ) (x:Fin d→ℝ) :
    energy E q (poly x)= ∑ i:Fin d,∑ j:Fin d,x i*x j*gram E q d i j := by
  unfold energy energyTerm gram moment
  simp_rw [poly_eval]
  rw [show (fun n:ℕ => (E.LFunction n:ℝ)^2*q^n*(∑ i:Fin d,x i*(n:ℝ)^i.val)^2) =
    (fun n:ℕ => (E.LFunction n:ℝ)^2*q^n*((∑ i:Fin d,x i*(n:ℝ)^i.val)*(∑ j:Fin d,x j*(n:ℝ)^j.val))) by funext n; simp only [pow_two]]
  have hterm (n:ℕ) :
      (E.LFunction n:ℝ)^2*q^n*((∑ i:Fin d, x i*(n:ℝ)^i.val)*
        (∑ j:Fin d, x j*(n:ℝ)^j.val)) =
      ∑ i:Fin d,∑ j:Fin d,x i*x j*((E.LFunction n:ℝ)^2*q^n*(n:ℝ)^(i.val+j.val)) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  -- Apply pointwise identity before exchanging finite and infinite sums.
  change (∑' n:ℕ,(E.LFunction n:ℝ)^2*q^n*((∑ i:Fin d,x i*(n:ℝ)^i.val)*
    (∑ j:Fin d,x j*(n:ℝ)^j.val))) = _
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Summable.tsum_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      exact (moment_summable E q hq hq1 (i.val+j.val)).tsum_mul_left _
    · intro j _
      exact (moment_summable E q hq hq1 (i.val+j.val)).mul_left _
  · intro i _
    exact summable_sum (fun j _=>(moment_summable E q hq hq1 (i.val+j.val)).mul_left _)

theorem gram_quadratic_positive (E:WeierstrassCurve ℚ) (p:ℕ) (hp:p.Prime)
    (hg:FearlessGlobalRecurrence.good E p hp) (q:ℝ) (hq:0<q) (hq1:q<1)
    (d:ℕ) (x:Fin d→ℝ) (hx:x≠0) :
    0<∑ i:Fin d,∑ j:Fin d,x i*x j*gram E q d i j := by
  rw [←energy_gram E q hq.le hq1]
  exact energy_positive E p hp hg q hq hq1 _ (poly_nonzero x hx)

theorem gram_posDef (E:WeierstrassCurve ℚ) (p:ℕ) (hp:p.Prime)
    (hg:FearlessGlobalRecurrence.good E p hp) (q:ℝ) (hq:0<q) (hq1:q<1)
    (d:ℕ) : (gram E q d).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose,gram,Nat.add_comm]
  · intro x hx
    have h := gram_quadratic_positive E p hp hg q hq hq1 d x hx
    change 0 < (star x) ⬝ᵥ (gram E q d).mulVec x
    have heq : (star x) ⬝ᵥ (gram E q d).mulVec x = ∑ i:Fin d,∑ j:Fin d,x i*x j*gram E q d i j := by
      unfold dotProduct Matrix.mulVec
      simp only [Pi.star_apply,star_trivial,dotProduct]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    exact h

#print axioms poly_coeff
#print axioms moment_summable
#print axioms energy_gram
#print axioms gram_quadratic_positive
#print axioms gram_posDef
end FearlessSpectral
