import FearlessMomentGrid
namespace FearlessGeometricMoments
open Filter Set MeasureTheory Real Finset
set_option maxHeartbeats 10000000

theorem geom1 (r:ℝ) (hr:0≤r) (hr1:r<1) :
    ∑' k:ℕ, (k:ℝ)*r^k = r/(1-r)^2 := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h0 := summable_geometric_of_lt_one hr hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at h1
  let S := ∑' k:ℕ, (k:ℝ)*r^k
  have he : S = r*(S+(1-r)⁻¹) := by
    change (∑' k:ℕ,(k:ℝ)*r^k) = _
    rw [h1.tsum_eq_zero_add]
    simp only [Nat.cast_zero,zero_mul,zero_add]
    have hterm (k:ℕ) : ((k+1:ℕ):ℝ)*r^(k+1) = r*((k:ℝ)*r^k+r^k) := by
      push_cast; rw [pow_succ]; ring
    simp_rw [hterm]
    rw [tsum_mul_left,h1.tsum_add h0,tsum_geometric_of_lt_one hr hr1]
  have hne : 1-r≠0 := by linarith
  apply (eq_div_iff (pow_ne_zero _ hne)).2
  have hh : S*(1-r)=r*(1-r)⁻¹ := by linear_combination he
  have hhi : S*(1-r)*(1-r)=r := by rw [hh,mul_assoc,inv_mul_cancel₀ hne,mul_one]
  linear_combination hhi

theorem geom2 (r:ℝ) (hr:0≤r) (hr1:r<1) :
    ∑' k:ℕ, (k:ℝ)^2*r^k = r*(1+r)/(1-r)^3 := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h0 := summable_geometric_of_lt_one hr hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at h1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  let S := ∑' k:ℕ, (k:ℝ)^2*r^k
  have he : S = r*(S+2*(r/(1-r)^2)+(1-r)⁻¹) := by
    change (∑' k:ℕ,(k:ℝ)^2*r^k) = _
    rw [h2.tsum_eq_zero_add]
    simp only [Nat.cast_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add]
    have hterm (k:ℕ) : ((k+1:ℕ):ℝ)^2*r^(k+1) = r*((k:ℝ)^2*r^k+2*((k:ℝ)*r^k)+r^k) := by
      push_cast; rw [pow_succ]; ring
    simp_rw [hterm]
    rw [tsum_mul_left,(h2.add (h1.mul_left 2)).tsum_add h0,h2.tsum_add (h1.mul_left 2),
      tsum_mul_left,geom1 r hr hr1,tsum_geometric_of_lt_one hr hr1]
  have hne : 1-r≠0 := by linarith
  apply (eq_div_iff (pow_ne_zero _ hne)).2
  field_simp [hne] at he
  linear_combination he

theorem shifted_geom2 (r:ℝ) (hr:0≤r) (hr1:r<1) (N:ℕ) :
    ∑' k:ℕ, ((N+k:ℕ):ℝ)^2*r^(N+k) =
      r^N*((N:ℝ)^2/(1-r)+2*N*r/(1-r)^2+r*(1+r)/(1-r)^3) := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h0 := summable_geometric_of_lt_one hr hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at h1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have hterm (k:ℕ) : ((N+k:ℕ):ℝ)^2*r^(N+k) =
      r^N*((N:ℝ)^2*r^k+2*N*((k:ℝ)*r^k)+(k:ℝ)^2*r^k) := by
    push_cast;rw [pow_add];ring
  simp_rw [hterm]
  rw [tsum_mul_left,((h0.mul_left ((N:ℝ)^2)).add (h1.mul_left (2*N:ℝ))).tsum_add h2,
    (h0.mul_left ((N:ℝ)^2)).tsum_add (h1.mul_left (2*N:ℝ)),tsum_mul_left,tsum_mul_left,
    tsum_geometric_of_lt_one hr hr1,geom1 r hr hr1,geom2 r hr hr1]
  ring

#print axioms geom1
#print axioms geom2
#print axioms shifted_geom2
end FearlessGeometricMoments
