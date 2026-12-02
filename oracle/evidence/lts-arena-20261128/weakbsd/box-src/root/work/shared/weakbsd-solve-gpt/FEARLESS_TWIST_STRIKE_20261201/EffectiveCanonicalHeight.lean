import PointDuplicationHeight
/-! Effective comparison with canonical height from the actual duplication law. -/
namespace FearlessHeight
open Height Filter Topology FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000

theorem effective_canonical_comparison (n:ℕ) (hn:0<n) [(W n).IsElliptic]
    (P:(W n).toAffine.Point) :
    |canonicalHeight (W n).toAffine P-P.mwHeight|≤Real.log (K n)/3 := by
  let E := (W n).toAffine
  let g := canonicalHeight E
  let a : ℕ→ℝ := fun j=>(2^j • P).mwHeight/4^j
  let d := Real.log (K n)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hd0 : 0≤d := (mul_nonneg (by norm_num) (Real.log_nonneg hn1)).trans (K_log_bound n hn)
  obtain ⟨D,hD0,hD⟩ := (canonical_properties E).2.2
  have hscale (j:ℕ) : g (2^j • P)=(4:ℝ)^j*g P := by
    unfold g
    rw [canonical_height_nsmul]
    push_cast
    rw [←pow_mul,Nat.mul_comm j 2,pow_mul]
    norm_num
  have hnear (j:ℕ) : ‖a j-g P‖≤D*(1/4:ℝ)^j := by
    have hh := hD (2^j • P)
    change |g (2^j • P)-(2^j • P).mwHeight|≤D at hh
    rw [hscale] at hh
    have hp : (0:ℝ)<4^j := by positivity
    rw [Real.norm_eq_abs,show a j-g P=-((4:ℝ)^j*g P-(2^j • P).mwHeight)/4^j by
      unfold a; field_simp; ring,abs_div,abs_neg,abs_of_pos hp]
    calc
      _ ≤ D/4^j := div_le_div_of_nonneg_right hh hp.le
      _ = _ := by rw [div_pow,one_pow,div_eq_mul_inv,one_div]
  have ht0 : Tendsto (fun j:ℕ=>a j-g P) atTop (𝓝 0) :=
    squeeze_zero_norm hnear (by
      have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/4)
        (by norm_num : (1:ℝ)/4<1)).const_mul D
      simpa using hh)
  have ht : Tendsto a atTop (𝓝 (g P)) := by
    have hh := ht0.add (tendsto_const_nhds (x:=g P))
    simpa only [zero_add,sub_add_cancel] using hh
  have step (j:ℕ) : dist (a j) (a (j+1))≤d/4*(1/4:ℝ)^j := by
    have hh := point_duplication_height n hn (2^j • P)
    rw [smul_smul,←pow_succ'] at hh
    have hp : (0:ℝ)<4^(j+1) := by positivity
    have he : a j-a (j+1)=
      -((2^(j+1) • P).mwHeight-4*(2^j • P).mwHeight)/4^(j+1) := by
      unfold a
      rw [pow_succ]
      field_simp
      ring
    rw [Real.dist_eq,he,abs_div,abs_neg,abs_of_pos hp]
    calc
      _ ≤ d/4^(j+1) := div_le_div_of_nonneg_right hh hp.le
      _ = _ := by rw [pow_succ,div_pow,one_pow]; ring
  have hh := dist_le_of_le_geometric_of_tendsto₀ (1/4) (d/4) (by norm_num) step ht
  have ha0 : a 0=P.mwHeight := by simp [a]
  rw [ha0,Real.dist_eq,abs_sub_comm] at hh
  calc
    _ ≤ d/4/(1-1/4) := hh
    _ = _ := by unfold d; ring

#print axioms effective_canonical_comparison
end FearlessHeight
