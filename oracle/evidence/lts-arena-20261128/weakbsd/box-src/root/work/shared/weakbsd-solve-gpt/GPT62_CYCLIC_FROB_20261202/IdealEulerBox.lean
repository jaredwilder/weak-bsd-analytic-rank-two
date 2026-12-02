import IdealBoxFinite
/-! Exact finite Euler products for Dedekind zeta, with all boxes
identified with actual finite sets of nonzero integral ideals. -/
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 600000
variable (K:Type*) [Field K] [NumberField K]
theorem pw_nonneg (s:ℝ) (p:P K) : 0 ≤ pw K s p := by unfold pw; positivity
theorem pw_le_half {s:ℝ} (hs:1 ≤ s) (p:P K) : pw K s p ≤ 1/2 := by
  have hp : (2:ℝ) ≤ absNorm p.asIdeal := by exact_mod_cast prime_norm_ge_two K p
  unfold pw
  calc
    _  ≤  (absNorm p.asIdeal:ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _  ≤  (2:ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp (by norm_num)
    _ = _ := by rw [Real.rpow_neg_one]; norm_num
theorem pw_lt_one {s:ℝ} (hs:1 ≤ s) (p:P K) : pw K s p < 1 :=
  (pw_le_half K hs p).trans_lt (by norm_num)
def eulerBox (s:ℝ) (S:Finset (P K)) (N:ℕ) : ℝ :=
  ∏ p:S, ∑ i∈Finset.range N, pw K s p.val ^ i
def eulerFinite (s:ℝ) (S:Finset (P K)) : ℝ :=
  ∏ p:S, (1-pw K s p.val)⁻¹
theorem eulerBox_eq (s:ℝ) (S:Finset (P K)) (N:ℕ) :
    eulerBox K s S N =
      ∑ I∈(Finset.univ : Finset (S→Fin N)).image (truncBox K S N),iw K s I := by
  classical
  unfold eulerBox
  simp_rw [←Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum,Finset.sum_image (truncBox_injective K S N).injOn]
  apply Finset.sum_congr rfl
  intro a ha
  exact (box_weight K S (fun p => (a p).val) s).symm

theorem eulerBox_le_zeta {s:ℝ} (hs:1 < s) (S:Finset (P K)) (N:ℕ) :
    eulerBox K s S N  ≤  iz K s := by
  rw [eulerBox_eq]
  exact (iw_summable K hs).sum_le_tsum _ (fun I _ => iw_nonneg K s I)

theorem eulerBox_le_finite {s:ℝ} (hs:1 ≤ s) (S:Finset (P K)) (N:ℕ) :
    eulerBox K s S N ≤ eulerFinite K s S := by
  unfold eulerBox eulerFinite
  apply Finset.prod_le_prod
  · intro p hp; exact Finset.sum_nonneg (fun _ _ => pow_nonneg (pw_nonneg K s _) _)
  · intro p hp
    rw [←tsum_geometric_of_lt_one (pw_nonneg K s p.val) (pw_lt_one K hs p.val)]
    exact (summable_geometric_of_lt_one (pw_nonneg K s p.val)
      (pw_lt_one K hs p.val)).sum_le_tsum _ (fun _ _ => pow_nonneg (pw_nonneg K s _) _)

theorem eulerBox_tendsto {s:ℝ} (hs:1 ≤ s) (S:Finset (P K)) :
    Tendsto (eulerBox K s S) atTop (𝓝 (eulerFinite K s S)) := by
  unfold eulerBox eulerFinite
  apply tendsto_finsetProd
  intro p hp
  rw [←tsum_geometric_of_lt_one (pw_nonneg K s p.val) (pw_lt_one K hs p.val)]
  exact (summable_geometric_of_lt_one (pw_nonneg K s p.val)
    (pw_lt_one K hs p.val)).hasSum.tendsto_sum_nat

theorem finite_euler_le_zeta {s:ℝ} (hs:1 < s) (S:Finset (P K)) :
    eulerFinite K s S ≤ iz K s :=
  le_of_tendsto (eulerBox_tendsto K hs.le S) (Eventually.of_forall (eulerBox_le_zeta K hs S))

theorem zeta_le_of_euler_bound {s:ℝ} (hs:1 < s) {B:ℝ}
    (hB:∀ S:Finset (P K),eulerFinite K s S ≤ B) : iz K s ≤ B := by
  apply (iw_summable K hs).tsum_le_of_sum_le
  intro A
  obtain ⟨S,N,hS⟩ := finite_box_covers K A
  calc
    _  ≤  ∑ I∈(Finset.univ : Finset (S→Fin N)).image (truncBox K S N),iw K s I :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun I _ _ => iw_nonneg K s I)
    _ = eulerBox K s S N := (eulerBox_eq K s S N).symm
    _  ≤  eulerFinite K s S := eulerBox_le_finite K hs.le S N
    _  ≤  B := hB S
end
#print axioms eulerBox_eq
#print axioms finite_euler_le_zeta
#print axioms zeta_le_of_euler_bound
end GPT62Cyclic
