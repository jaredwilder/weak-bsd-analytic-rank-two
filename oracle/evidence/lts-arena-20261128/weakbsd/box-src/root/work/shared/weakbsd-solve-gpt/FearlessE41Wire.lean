import FearlessClaudeJet
import FearlessE41Rank
import FearlessE41Analytic
import FearlessEvenFE
namespace FearlessE41Wire
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
open Filter Set MeasureTheory Asymptotics
open scoped Topology
open FearlessE41Analytic FearlessE41Analytic.E41L E41T
theorem chi_int (z : ℤ) : chi41Z z = jacobiSym z 41 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  change chi41Z z = quadraticChar (ZMod 41) (z : ZMod 41)
  rw [← ZMod.intCast_mod z 41]
  generalize hz : z % 41 = k
  have hk0 : 0 ≤ k := by omega
  have hk1 : k < 41 := by omega
  unfold chi41Z
  rw [hz]
  interval_cases k <;> decide

theorem block_match (x : ℝ) :
    (Fr41 x : ℂ) = FearlessEvenFE.blockF (FearlessEvenFE.famS 41) (FearlessEvenFE.famW 41) 164 x := by
  unfold Fr41 FearlessEvenFE.blockF
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  change (∑ i ∈ S41, (W41 i.1 i.2 : ℂ) * _) = ∑ i ∈ S41, (FearlessEvenFE.famW 41 i : ℂ) * _
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn : Normd i.1 i.2 := (mem_S41.mp hi).2.2
  have hn' : FearlessEvenFE.normdN i.1 i.2 := hn
  rw [W41, if_pos hn, FearlessEvenFE.famW, if_pos hn', chi_int]
  norm_num

theorem Fr41_even (x : ℝ) (hx : 0 < x) :
    Fr41 (1/x) = (53792 * x^2) * Fr41 (53792*x) := by
  have h := FearlessEvenFE.fam_kernel_FE_v8 41 (by norm_num) hx
  norm_num at h
  rw [← block_match, ← block_match] at h
  have hh := congrArg Complex.re h
  simpa [one_div, pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hh

noncomputable def F (t : ℝ) : ℝ := 164 * Fr41 (Real.sqrt 53792 * t)
theorem F_cont : ContinuousOn F (Ioi 0) := by
  unfold F
  refine continuousOn_const.mul (Fr41_cont.comp (continuous_const.mul continuous_id).continuousOn ?_)
  intro x hx
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hx

theorem F_even (x : ℝ) (hx : 0 < x) : F (1/x) = x^2 * F x := by
  set u := Real.sqrt 53792
  have hu : 0 < u := Real.sqrt_pos.mpr (by norm_num)
  have huu : u*u = 53792 := Real.mul_self_sqrt (by norm_num)
  have h := Fr41_even (x/u) (by positivity)
  have e1 : 1/(x/u) = u*(1/x) := by field_simp
  have e2 : 53792*(x/u) = u*x := by rw [← huu]; field_simp
  have e3 : 53792*(x/u)^2 = x^2 := by rw [← huu]; field_simp
  rw [e1,e2,e3] at h
  unfold F
  change 164 * Fr41 (u*(1/x)) = x^2 * (164*Fr41 (u*x))
  rw [h]; ring

theorem F_decay : ∃ c > 0, (fun x => F x) =O[atTop] (fun x => Real.exp (-c*x)) := by
  obtain ⟨d,hd,hdec⟩ := Fr41_decay
  have hu : 0 < Real.sqrt 53792 := Real.sqrt_pos.mpr (by norm_num)
  have h := (hdec.comp_tendsto (tendsto_id.const_mul_atTop hu)).const_mul_left (164:ℝ)
  refine ⟨d*Real.sqrt 53792,by positivity,?_⟩
  refine h.congr_left (fun x => rfl) |>.congr_right (fun x => ?_)
  simp only [Function.comp,id_eq]; ring_nf

noncomputable def evenPair (c : ℝ) (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c*x))) : WeakFEPair ℂ where
  f x := (F x : ℂ)
  g x := (F x : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn F_cont).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn F_cont).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    rw [F_even x hx', smul_eq_mul, show (x ^ (2 : ℝ)) = x ^ (2 : ℕ) by norm_cast]
    push_cast; ring
  hf_top r := kernel_top_bigO F hc hdec r
  hg_top r := kernel_top_bigO F hc hdec r

#print axioms Fr41_even
#print axioms F_even
#print axioms evenPair
end FearlessE41Wire
