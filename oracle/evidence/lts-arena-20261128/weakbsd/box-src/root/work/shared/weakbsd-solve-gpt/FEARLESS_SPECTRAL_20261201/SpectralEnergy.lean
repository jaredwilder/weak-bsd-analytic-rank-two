import SpectralSupport
/-! Positive squared-coefficient spectral functional. This determines
whether the proposed finite-rank Gram mechanism can possibly work. -/
namespace FearlessSpectral
open Polynomial
open scoped BigOperators
set_option maxHeartbeats 10000000

noncomputable def energyTerm (E:WeierstrassCurve ℚ) (q:ℝ) (P:ℝ[X]) (n:ℕ) : ℝ :=
  (E.LFunction n:ℝ)^2 * q^n * (P.eval (n:ℝ))^2

noncomputable def energy (E:WeierstrassCurve ℚ) (q:ℝ) (P:ℝ[X]) : ℝ :=
  ∑' n:ℕ, energyTerm E q P n

theorem poly_bound (P:ℝ[X]) (n:ℕ) :
    |P.eval (n:ℝ)| ≤ (∑ j∈Finset.range (P.natDegree+1), |P.coeff j|) *
      ((n:ℝ)+1)^P.natDegree := by
  rw [Polynomial.eval_eq_sum_range,Finset.sum_mul]
  calc
    _ ≤ ∑ j∈Finset.range (P.natDegree+1), |P.coeff j*(n:ℝ)^j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_pow,abs_of_nonneg (by positivity : 0≤(n:ℝ))]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ((n:ℝ)+1)^j := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := pow_le_pow_right₀ (by linarith : 1≤(n:ℝ)+1) (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

theorem energy_summable (E:WeierstrassCurve ℚ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (P:ℝ[X]) : Summable (energyTerm E q P) := by
  let C : ℝ := ∑ j∈Finset.range (P.natDegree+1), |P.coeff j|
  have hC : 0≤C := Finset.sum_nonneg fun _ _=>abs_nonneg _
  let m := 2+2*P.natDegree
  have hn : ‖q‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1
  have hs := summable_pow_mul_geometric_of_norm_lt_one m hn
  by_cases hq0:q=0
  · subst q
    apply summable_of_ne_finset_zero (s:={0})
    intro n hn
    simp [energyTerm,show n≠0 by simpa using hn]
  have hqpos : 0<q := lt_of_le_of_ne hq (Ne.symm hq0)
  have hs' := ((summable_nat_add_iff 1).mpr hs).mul_left (4*C^2/q)
  apply Summable.of_norm_bounded hs'
  intro n
  have ha := FearlessLinearHasse.all_curves_linear_coefficient E n
  have hap : |(E.LFunction n:ℝ)|≤2*((n:ℝ)+1) := by linarith
  have hp := poly_bound P n
  change |P.eval (n:ℝ)|≤C*((n:ℝ)+1)^P.natDegree at hp
  have ha2 := pow_le_pow_left₀ (abs_nonneg _) hap 2
  have hp2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs,mul_pow] at ha2 hp2
  have hb : 0≤energyTerm E q P n := by unfold energyTerm; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hb]
  unfold energyTerm
  calc
    _ ≤ (2*((n:ℝ)+1))^2*q^n*(C*((n:ℝ)+1)^P.natDegree)^2 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (by simpa [mul_pow] using ha2) (by positivity)
      · simpa [mul_pow] using hp2
      · positivity
      · positivity
    _ = _ := by
      push_cast
      dsimp [m]
      rw [pow_succ,pow_add,Nat.mul_comm 2 P.natDegree,pow_mul]
      field_simp [hq0]
      ring

theorem energy_positive (E:WeierstrassCurve ℚ) (p:ℕ) (hp:p.Prime)
    (hg:FearlessGlobalRecurrence.good E p hp) (q:ℝ) (hq:0<q) (hq1:q<1)
    (P:ℝ[X]) (hP:P≠0) : 0<energy E q P := by
  obtain ⟨n,hn,hv⟩ := polynomial_witness E p hp hg P hP
  apply (energy_summable E q hq.le hq1 P).tsum_pos (fun i=>by unfold energyTerm; positivity) n
  unfold energyTerm
  have hn' : (E.LFunction n:ℝ)≠0 := by exact_mod_cast hn
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hn') (pow_pos hq n)) (sq_pos_of_ne_zero hv)

theorem energy_eq_zero_iff (E:WeierstrassCurve ℚ) (p:ℕ) (hp:p.Prime)
    (hg:FearlessGlobalRecurrence.good E p hp) (q:ℝ) (hq:0<q) (hq1:q<1)
    (P:ℝ[X]) : energy E q P=0 ↔ P=0 := by
  constructor
  · intro h
    by_contra hn
    exact (ne_of_gt (energy_positive E p hp hg q hq hq1 P hn)) h
  · rintro rfl
    simp [energy,energyTerm]

#print axioms poly_bound
#print axioms energy_summable
#print axioms energy_positive
#print axioms energy_eq_zero_iff
end FearlessSpectral
