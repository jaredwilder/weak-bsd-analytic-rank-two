import TableData
import GenericHeatPositive
import RationalLogCore
import ExpCertificateCore
open MeasureTheory Set Real Finset
namespace E34Cert
open E34Moment FearlessSeriesBracket GPT6WitnessBridge
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem Cpos : 0 < C := by unfold C; positivity
theorem a_bound (k : ℕ) : |a k| ≤ ((k:ℝ)+1)^2 := by
  unfold a
  simpa only [Nat.cast_add,Nat.cast_one] using FearlessGlobal.elliptic_coefficient_bound (FearlessSquarefreeCoeff.EnQ 34) (k+1)
theorem a0 : a 0 = 1 := by
  unfold a
  rw [show 0+1=1 by rfl,(WeierstrassCurve.LFunction_isMultiplicative _).map_one]
  norm_num
theorem f_eq_series (t : ℝ) : f t = series a C t := by
  unfold f series q
  apply tsum_congr
  intro k
  congr 1
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf
theorem qbase : (954850/1000000:ℝ) ≤ q C 1 ∧ q C 1 ≤ (954852/1000000:ℝ) := by
  have hp := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  have hC : (4619989/100000000:ℝ) ≤ C ∧ C ≤ (4619990/100000000:ℝ) := by
    unfold C
    constructor <;> linarith
  have hL := GPT6Strike.exp_neg_taylor34_enclosure (-(4619990/100000000:ℝ)) (by norm_num)
  have hU := GPT6Strike.exp_neg_taylor34_enclosure (-(4619989/100000000:ℝ)) (by norm_num)
  have h1 : (954850/1000000:ℝ) ≤ GPT6Strike.expTaylor34 (-(4619990/100000000:ℝ)) - 1/10^37 := by
    norm_num [GPT6Strike.expTaylor34,Finset.sum_range_succ,Nat.factorial]
  have h2 : GPT6Strike.expTaylor34 (-(4619989/100000000:ℝ)) + 1/10^37 ≤ (954852/1000000:ℝ) := by
    norm_num [GPT6Strike.expTaylor34,Finset.sum_range_succ,Nat.factorial]
  unfold q
  rw [mul_one]
  exact ⟨h1.trans (hL.1.le.trans (Real.exp_le_exp.mpr (by linarith [hC.2]))),
    (Real.exp_le_exp.mpr (by linarith [hC.1])).trans (hU.2.le.trans h2)⟩
theorem qnode (t : ℕ) (lo hi : ℚ)
    (hlo : lo ≤ (954850/1000000:ℚ)^t)
    (hhi : (954852/1000000:ℚ)^t ≤ hi) :
    (lo:ℝ) ≤ q C t ∧ q C t ≤ (hi:ℝ) := by
  have h : q C t = (q C 1)^t := by
    unfold q
    rw [mul_one,← Real.exp_nat_mul]
    congr 1
    ring
  rw [h]
  have hl : (lo:ℝ) ≤ (954850/1000000:ℝ)^t := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hlo
    push_cast at hh
    exact hh
  have hu : (954852/1000000:ℝ)^t ≤ (hi:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hhi
    push_cast at hh
    exact hh
  exact ⟨hl.trans (pow_le_pow_left₀ (by norm_num) qbase.1 _),
    (pow_le_pow_left₀ (Real.exp_pos _).le qbase.2 _).trans hu⟩
theorem lognode (t k : ℕ) (lo hi : ℚ)
    (ht1 : (2:ℕ)^k ≤ t) (ht2 : t ≤ 2*(2:ℕ)^k)
    (hlo : lo ≤ lowerLogQ t k) (hhi : upperLogQ t k ≤ hi) :
    (lo:ℝ) ≤ Real.log t ∧ Real.log t ≤ (hi:ℝ) := by
  have h := GPT6Strike.log_dyadic_24term_interval_sharp (t:ℝ) k
    (by exact_mod_cast ht1) (by exact_mod_cast ht2)
  have hl : (lo:ℝ) ≤ (lowerLogQ t k:ℝ) := Rat.cast_le.mpr hlo
  have hu : (upperLogQ t k:ℝ) ≤ (hi:ℝ) := Rat.cast_le.mpr hhi
  rw [lowerLogQ_cast] at hl
  rw [upperLogQ_cast] at hu
  push_cast at hl hu
  exact ⟨hl.trans h.1,h.2.trans hu⟩

def posQ (r : ℚ) : ℚ := ∑ k ∈ Finset.range 300, ((max (tab k) 0 : ℤ):ℚ)*r^(k+1)
def negQ (r : ℚ) : ℚ := ∑ k ∈ Finset.range 300, ((max (-tab k) 0 : ℤ):ℚ)*r^(k+1)
def tailQ (r : ℚ) : ℚ :=
  r^301*((301:ℚ)^2/(1-r)+2*301*r/(1-r)^2+r*(1+r)/(1-r)^3)
theorem cast_posQ (r : ℚ) : (posQ r:ℝ) =
    ∑ k ∈ Finset.range 300, max ((tab k:ℤ):ℝ) 0 * (r:ℝ)^(k+1) := by
  unfold posQ
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  rfl
theorem cast_negQ (r : ℚ) : (negQ r:ℝ) =
    ∑ k ∈ Finset.range 300, max (-(tab k:ℤ):ℝ) 0 * (r:ℝ)^(k+1) := by
  unfold negQ
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  rfl
theorem cast_tailQ (r : ℚ) : (tailQ r:ℝ) = tail (r:ℝ) 301 := by
  unfold tailQ tail
  push_cast
  rfl
theorem point_lower (hTab : ∀ k < 300, a k = (tab k:ℝ))
    (l u : ℕ) (t : ℝ) (hl : 1 ≤ l) (hlt : (l:ℝ) ≤ t) (htu : t ≤ (u:ℝ))
    (rlo rhi m : ℚ) (hrlo : 0 ≤ rlo) (hrhi : rhi < 1)
    (hql : (rlo:ℝ) ≤ q C u) (hqh : q C l ≤ (rhi:ℝ))
    (hm : m ≤ posQ rlo - negQ rhi - tailQ rhi) :
    (m:ℝ) ≤ f t := by
  have ht : 0 < t := by exact (show (0:ℝ)<l by exact_mod_cast (show 0<l by omega)).trans_le hlt
  have hq0 : 0 ≤ q C t := (Real.exp_pos _).le
  have hqt1 : q C t < 1 := by unfold q; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos Cpos ht))
  have hrt : (rlo:ℝ) ≤ q C t := hql.trans (GPT6CloseActualEuler.q_antitone C _ _ Cpos.le htu)
  have htr : q C t ≤ (rhi:ℝ) := (GPT6CloseActualEuler.q_antitone C _ _ Cpos.le hlt).trans hqh
  have hB := GPT6CloseActualEuler.quadratic_geometric_tail_mono _ _ 301 hq0 htr (by exact_mod_cast hrhi)
  have htbound := (series_tail a a_bound hq0 hqt1 300).trans hB
  have hp : (posQ rlo:ℝ) ≤ pos a C 300 t := by
    rw [cast_posQ]
    unfold pos
    apply Finset.sum_le_sum
    intro k hk
    rw [hTab k (Finset.mem_range.mp hk)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact_mod_cast hrlo) hrt _) (le_max_right _ _)
  have hn : neg a C 300 t ≤ (negQ rhi:ℝ) := by
    rw [cast_negQ]
    unfold neg
    apply Finset.sum_le_sum
    intro k hk
    rw [hTab k (Finset.mem_range.mp hk)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 htr _) (le_max_right _ _)
  rw [prefix_split,← cast_tailQ] at htbound
  have h := (abs_le.mp htbound).1
  have hm' : (m:ℝ) ≤ (posQ rlo:ℝ)-(negQ rhi:ℝ)-(tailQ rhi:ℝ) := by exact_mod_cast hm
  rw [f_eq_series]
  change - (tailQ rhi : ℝ) ≤ series a C t - (pos a C 300 t - neg a C 300 t) at h
  linarith
theorem cell (hTab : ∀ k < 300, a k = (tab k:ℝ))
    (l u : ℕ) (hl : 1 ≤ l) (hlu : l ≤ u)
    (rlo rhi m wlo whi d : ℚ) (hrlo : 0 ≤ rlo) (hrhi : rhi < 1)
    (hql : (rlo:ℝ) ≤ q C u) (hqh : q C l ≤ (rhi:ℝ))
    (hm : m ≤ posQ rlo - negQ rhi - tailQ rhi)
    (hwlo : 0 ≤ wlo) (hloglo : (wlo:ℝ) ≤ Real.log l) (hloghi : Real.log u ≤ (whi:ℝ))
    (hd : d ≤ ((u:ℚ)-l) * (if 0 ≤ m then m*wlo^2 else m*whi^2)) :
    (d:ℝ) ≤ ∫ t in Ioc (l:ℝ) u, Real.log t^2 * f t := by
  have hlr : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlur : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have hf := (moment_integrable 2).mono_set (show Ioc (l:ℝ) u ⊆ Ioi 0 from fun t ht => (by linarith [ht.1] : 0 < t))
  let L : ℝ := if 0 ≤ (m:ℝ) then (m:ℝ)*(wlo:ℝ)^2 else (m:ℝ)*(whi:ℝ)^2
  have hcell := GPT6CloseGrid.lower_integral_cell (fun t => Real.log t^2*f t) (l:ℝ) u L hlur hf (by
    intro t ht
    have hml := point_lower hTab l u t hl ht.1.le ht.2 rlo rhi m hrlo hrhi hql hqh hm
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (hlr.trans ht.1.le)
    have hwl : (wlo:ℝ) ≤ Real.log t := hloglo.trans (Real.log_le_log (by linarith) ht.1.le)
    have hwu : Real.log t ≤ (whi:ℝ) := (Real.log_le_log (by linarith [ht.1]) ht.2).trans hloghi
    have hsl := pow_le_pow_left₀ (show (0:ℝ) ≤ wlo by exact_mod_cast hwlo) hwl 2
    have hsu := pow_le_pow_left₀ hlog0 hwu 2
    have hh := mul_le_mul_of_nonneg_right hml (sq_nonneg (Real.log t))
    unfold L
    split_ifs with h
    · exact (mul_le_mul_of_nonneg_left hsl h).trans (by simpa only [mul_comm] using hh)
    · exact (mul_le_mul_of_nonpos_left hsu (le_of_not_ge h)).trans (by simpa only [mul_comm] using hh))
  have hd' : (d:ℝ) ≤ ((u:ℝ)-l)*L := by
    unfold L
    by_cases h : 0 ≤ m
    · rw [if_pos (show (0:ℝ) ≤ m by exact_mod_cast h)]
      rw [if_pos h] at hd
      exact_mod_cast hd
    · rw [if_neg (show ¬ (0:ℝ) ≤ m by exact_mod_cast h)]
      rw [if_neg h] at hd
      exact_mod_cast hd
  exact hd'.trans hcell
#print axioms qbase
#print axioms qnode
#print axioms lognode
#print axioms point_lower
#print axioms cell
end E34Cert
