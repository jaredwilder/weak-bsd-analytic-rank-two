import MeshProof
import Mathlib
/-! Honest adversarial finite-sampling control. For any number of dyadic
sample pairs and any positive target order r, an *entire* order-zero
polynomial agrees at BOTH sampled points with the order-r polynomial.
Hence finite mesh observations alone cannot prove BSD, however accurate.
The eventual infinite mesh condition remains an exact certificate. -/
namespace GPT6CampaignFiniteMesh
open GPT6CampaignMesh

noncomputable def middle (k : ℕ) : ℂ := 1 + (mesh k - 1) / 2

noncomputable def vanishing (N : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range (N+1), (z - mesh j) * (z - middle j)

noncomputable def fake (N r : ℕ) (z : ℂ) : ℂ :=
  (z-1)^r + vanishing N z

theorem mesh_ne_one (k : ℕ) : mesh k ≠ 1 := by
  unfold mesh
  have hn : ((k:ℂ)+1) ≠ 0 := by
    have h : ((k+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_add] using h
  have hdiv : (1:ℂ)/((k:ℂ)+1) ≠ 0 := div_ne_zero (by norm_num) hn
  exact add_ne_left.mpr hdiv

theorem middle_ne_one (k : ℕ) : middle k ≠ 1 := by
  unfold middle
  have hh : mesh k - 1 ≠ 0 := sub_ne_zero.mpr (mesh_ne_one k)
  have hdiv : (mesh k - 1) / (2:ℂ) ≠ 0 := div_ne_zero hh (by norm_num)
  exact add_ne_left.mpr hdiv

theorem vanishing_at_sample (N k : ℕ) (hk : k ≤ N) :
    vanishing N (mesh k) = 0 := by
  unfold vanishing
  apply Finset.prod_eq_zero (i := k) (Finset.mem_range.mpr (by omega))
  simp

theorem vanishing_at_midpoint (N k : ℕ) (hk : k ≤ N) :
    vanishing N (middle k) = 0 := by
  unfold vanishing
  apply Finset.prod_eq_zero (i := k) (Finset.mem_range.mpr (by omega))
  simp

theorem vanishing_center_ne_zero (N : ℕ) :
    vanishing N 1 ≠ 0 := by
  unfold vanishing
  apply (Finset.prod_ne_zero_iff).mpr
  intro j hj
  apply mul_ne_zero
  · exact sub_ne_zero.mpr (mesh_ne_one j).symm
  · exact sub_ne_zero.mpr (middle_ne_one j).symm

theorem fake_center_nonzero (N r : ℕ) (hr : 0 < r) :
    fake N r 1 ≠ 0 := by
  change ((1:ℂ)-1)^r + vanishing N 1 ≠ 0
  simpa [hr.ne'] using vanishing_center_ne_zero N

theorem fake_order_zero (N r : ℕ) (hr : 0 < r) :
    analyticOrderAt (fake N r) 1 = 0 := by
  have hf : AnalyticAt ℂ (fake N r) 1 := by
    unfold fake vanishing
    fun_prop
  exact hf.analyticOrderAt_eq_zero.mpr (fake_center_nonzero N r hr)

theorem fake_at_sample (N r k : ℕ) (hk : k ≤ N) :
    fake N r (mesh k) = (mesh k - 1)^r := by
  simp [fake, vanishing_at_sample N k hk]

theorem fake_at_midpoint (N r k : ℕ) (hk : k ≤ N) :
    fake N r (middle k) = (middle k - 1)^r := by
  simp [fake, vanishing_at_midpoint N k hk]

theorem finite_samples_do_not_determine_order (N r : ℕ) (hr : 0 < r) :
    (analyticOrderAt (fake N r) 1 = 0) ∧
    (analyticOrderAt (fun z : ℂ => (z-1)^r) 1 = r) ∧
    (∀ k ≤ N,
      fake N r (mesh k) = (mesh k - 1)^r ∧
      fake N r (middle k) = (middle k - 1)^r) := by
  constructor
  · exact fake_order_zero N r hr
  constructor
  · change analyticOrderAt ((· - (1:ℂ))^r) 1 = r
    exact analyticOrderAt_centeredMonomial
  · intro k hk
    exact ⟨fake_at_sample N r k hk, fake_at_midpoint N r k hk⟩

#print axioms mesh_ne_one
#print axioms middle_ne_one
#print axioms vanishing_at_sample
#print axioms vanishing_at_midpoint
#print axioms vanishing_center_ne_zero
#print axioms fake_center_nonzero
#print axioms fake_order_zero
#print axioms finite_samples_do_not_determine_order
end GPT6CampaignFiniteMesh
