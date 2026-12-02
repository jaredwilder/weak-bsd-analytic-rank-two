import FearlessExplicitClose
namespace FearlessMomentGrid
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 10000000

theorem scale_interval :
    (4263803/10000000000:ℝ) ≤ FearlessExplicit2605.C ∧
      FearlessExplicit2605.C ≤ (4263804/10000000000:ℝ) := by
  let N : ℝ := 2*((4*2605:ℕ):ℝ)^2
  have hn : 0<N := by positivity
  have hs : 0<Real.sqrt N := Real.sqrt_pos.mpr hn
  have hsq := Real.sq_sqrt hn.le
  have hpl : (31415926/10000000:ℝ)<Real.pi := by
    have := Real.pi_gt_d20; linarith
  have hpu : Real.pi<(31415927/10000000:ℝ) := by
    have := Real.pi_lt_d20; linarith
  change _ ≤ 2*Real.pi/Real.sqrt N ∧ _ 
  constructor
  · rw [le_div_iff₀ hs]
    have h : ((4263803/10000000000:ℝ)*Real.sqrt N)^2 < (2*(31415926/10000000:ℝ))^2 := by
      simp only [mul_pow,hsq]
      norm_num [N]
    have h' : (4263803/10000000000:ℝ)*Real.sqrt N < 2*(31415926/10000000:ℝ) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤4263803/10000000000 by norm_num) hs.le]
    linarith
  · change 2*Real.pi/Real.sqrt N ≤ _
    rw [div_le_iff₀ hs]
    have h : (2*(31415927/10000000:ℝ))^2 < ((4263804/10000000000:ℝ)*Real.sqrt N)^2 := by
      simp only [mul_pow,hsq]
      norm_num [N]
    have h' : 2*(31415927/10000000:ℝ) < (4263804/10000000000:ℝ)*Real.sqrt N := by
      nlinarith [mul_nonneg (show (0:ℝ)≤4263804/10000000000 by norm_num) hs.le]
    linarith

theorem cell_lower (f : ℝ→ℝ) (a b m l u : ℝ)
    (ha : 1≤a) (hab : a≤b) (hl : 0≤l) (hlo : l≤Real.log a^3) (hhi : Real.log b^3≤u)
    (hf : ∀ t∈Ioc a b, m≤f t)
    (hi : IntegrableOn (fun t => Real.log t^3*f t) (Ioc a b)) :
    (b-a)*(if 0 ≤ m then m*l else m*u) ≤ ∫ t in Ioc a b, Real.log t^3*f t := by
  let z := if 0 ≤ m then m*l else m*u
  have hmono : ∀ t∈Ioc a b, z≤Real.log t^3*f t := by
    intro t ht
    have ht1 : 1≤t := ha.trans ht.1.le
    have h0 := Real.log_nonneg ht1
    have hloglo : Real.log a^3 ≤ Real.log t^3 :=
      pow_le_pow_left₀ (Real.log_nonneg ha) (Real.log_le_log (by linarith) ht.1.le) _
    have hloghi : Real.log t^3 ≤ Real.log b^3 :=
      pow_le_pow_left₀ h0 (Real.log_le_log (by linarith) ht.2) _
    have hmul := mul_le_mul_of_nonneg_right (hf t ht) (pow_nonneg h0 3)
    have hstep : z ≤ m*Real.log t^3 := by
      unfold z
      split_ifs with hm
      · exact mul_le_mul_of_nonneg_left (hlo.trans hloglo) hm
      · exact mul_le_mul_of_nonpos_left (hloghi.trans hhi) (le_of_not_ge hm)
    simpa [mul_comm] using hstep.trans hmul
  have hc : IntegrableOn (fun _ : ℝ => z) (Ioc a b) := integrableOn_const (by rw [Real.volume_Ioc]; simp)
  have h := setIntegral_mono_on hc hi measurableSet_Ioc hmono
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul] at h
  exact h

theorem grid_lower (f : ℝ→ℝ) (x : ℕ→ℝ) (d : ℕ→ℝ) (K:ℕ)
    (hx : Monotone x) (h0 : x 0=1)
    (hf : IntegrableOn f (Ioi 1))
    (hcell : ∀ i<K, d i ≤ ∫ t in Ioc (x i) (x (i+1)), f t) :
    (∑ i∈range K,d i) ≤ ∫ t in Ioc 1 (x K), f t := by
  induction K with
  | zero => simp [h0]
  | succ k ih =>
    rw [sum_range_succ]
    have hk : 1≤x k := h0 ▸ hx (Nat.zero_le k)
    have hkk : x k≤x (k+1) := hx (Nat.le_succ k)
    have h1 : IntegrableOn f (Ioc 1 (x k)) := hf.mono_set Ioc_subset_Ioi_self
    have h2 : IntegrableOn f (Ioc (x k) (x (k+1))) :=
      hf.mono_set (fun _ ht => hk.trans_lt ht.1)
    have hu : Ioc 1 (x k) ∪ Ioc (x k) (x (k+1)) = Ioc 1 (x (k+1)) := Ioc_union_Ioc_eq_Ioc hk hkk
    have hd : Disjoint (Ioc 1 (x k)) (Ioc (x k) (x (k+1))) := by
      rw [Set.disjoint_left]
      exact fun _ ha hb => not_lt_of_ge ha.2 hb.1
    rw [← hu,setIntegral_union hd measurableSet_Ioc h1 h2]
    exact add_le_add (ih (fun i hi => hcell i (by omega))) (hcell k (by omega))

theorem full_lower (f : ℝ→ℝ) (x : ℕ→ℝ) (d : ℕ→ℝ) (K:ℕ) (T:ℝ)
    (hx : Monotone x) (h0 : x 0=1) (hf : IntegrableOn f (Ioi 1))
    (hcell : ∀ i<K, d i ≤ ∫ t in Ioc (x i) (x (i+1)), f t)
    (htail : -T≤∫ t in Ioi (x K), f t) :
    (∑ i∈range K,d i)-T ≤ ∫ t in Ioi (1:ℝ), f t := by
  have hk : 1≤x K := h0 ▸ hx (Nat.zero_le K)
  rw [← Ioc_union_Ioi_eq_Ioi hk,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hk))]
  rw [sub_eq_add_neg]
  exact add_le_add (grid_lower f x d K hx h0 hf hcell) htail

#print axioms scale_interval
#print axioms cell_lower
#print axioms grid_lower
#print axioms full_lower
end FearlessMomentGrid
