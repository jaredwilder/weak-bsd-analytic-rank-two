import ParityJets
/-! All derivatives of the genuine real elliptic heat function, with
termwise differentiation justified by uniform summable bounds. -/
namespace FearlessWeightedHeat
open FearlessUniversalMomentBound FearlessExplicitUniversalBound
open FearlessSeriesBracket Set Filter
open scoped Topology BigOperators
set_option maxHeartbeats 10000000

noncomputable def term (E:WeierstrassCurve ℚ) (c:ℝ) (m k:ℕ) (t:ℝ) : ℝ :=
  a E k * (-(c*((k:ℝ)+1)))^m * Real.exp (-(c*((k:ℝ)+1)*t))

noncomputable def J (E:WeierstrassCurve ℚ) (c:ℝ) (m:ℕ) (t:ℝ) :=
  ∑' k:ℕ, term E c m k t

theorem term_deriv (E:WeierstrassCurve ℚ) (c:ℝ) (m k:ℕ) (t:ℝ) :
    HasDerivAt (term E c m k) (term E c (m+1) k t) t := by
  have h := (hasDerivAt_id t).const_mul (-(c*((k:ℝ)+1)))
  have he := h.exp
  have hh := he.const_mul (a E k * (-(c*((k:ℝ)+1)))^m)
  convert! hh using 1
  · funext x
    unfold term
    simp only [id_eq]
    congr 2
    ring
  · unfold term
    simp only [id_eq,pow_succ]
    ring_nf

theorem term_bound (E:WeierstrassCurve ℚ) (c b t:ℝ) (hc:0<c)
    (hb:0<b) (ht:b≤t) (m k:ℕ) :
    ‖term E c m k t‖ ≤ c^m*((k:ℝ)+1)^(m+2) *
      (Real.exp (-(c*b)))^(k+1) := by
  have hn : 0≤(k:ℝ)+1 := by positivity
  have ht0 : 0<t := hb.trans_le ht
  unfold term
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_neg,
    abs_of_nonneg (mul_nonneg hc.le hn),abs_of_pos (Real.exp_pos _),mul_pow]
  have h1 := mul_le_mul_of_nonneg_right (a_bound E k)
    (show 0≤c^m*((k:ℝ)+1)^m by positivity)
  have he : Real.exp (-(c*((k:ℝ)+1)*t))≤(Real.exp (-(c*b)))^(k+1) := by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_nonneg (mul_nonneg hc.le hn) (sub_nonneg.mpr ht)]
  calc
    _ ≤ (((k:ℝ)+1)^2*(c^m*((k:ℝ)+1)^m))*((Real.exp (-(c*b)))^(k+1)) :=
      mul_le_mul h1 he (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem majorant_summable (c b:ℝ) (hc:0<c) (hb:0<b) (m:ℕ) :
    Summable (fun k:ℕ=>c^m*((k:ℝ)+1)^(m+2)*(Real.exp (-(c*b)))^(k+1)) := by
  let r := Real.exp (-(c*b))
  have hr : ‖r‖<1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc hb))
  have h := summable_pow_mul_geometric_of_norm_lt_one (m+2) hr
  have hs := (summable_nat_add_iff 1).mpr h
  have hh := hs.mul_left (c^m)
  simpa only [Nat.cast_add,Nat.cast_one,mul_assoc,r] using hh

theorem summable_term (E:WeierstrassCurve ℚ) (c t:ℝ) (hc:0<c) (ht:0<t) (m:ℕ) :
    Summable (fun k:ℕ=>term E c m k t) :=
  Summable.of_norm_bounded (majorant_summable c t hc ht m)
    (fun k=>term_bound E c t t hc ht le_rfl m k)

theorem J_deriv (E:WeierstrassCurve ℚ) (c t:ℝ) (hc:0<c) (ht:0<t) (m:ℕ) :
    HasDerivAt (J E c m) (J E c (m+1) t) t := by
  let b := t/2
  have hb : 0<b := by dsimp [b]; positivity
  have htb : t∈Ioi b := by change t/2<t; linarith
  exact hasDerivAt_tsum_of_isPreconnected
    (majorant_summable c b hc hb (m+1)) isOpen_Ioi (convex_Ioi b).isPreconnected
    (fun k x _=>term_deriv E c m k x)
    (fun k x hx=>term_bound E c b x hc hb hx.le (m+1) k)
    htb (summable_term E c t hc ht m) htb

theorem J_zero (E:WeierstrassCurve ℚ) (c t:ℝ) (hc:0<c) (ht:0<t) :
    J E c 0 t=F E c t := by
  rw [F_eq E c t hc ht]
  unfold J series term q
  apply tsum_congr
  intro k
  rw [pow_zero,mul_one,←Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem all_heat_derivs (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) (m:ℕ) :
    ∀ t>0, iteratedDeriv m (F E c) t=J E c m t := by
  induction m with
  | zero =>
    intro t ht
    simpa using (J_zero E c t hc ht).symm
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv m (F E c) =ᶠ[𝓝 t] J E c m := by
      filter_upwards [eventually_gt_nhds ht] with x hx using ih x hx
    rw [he.deriv_eq]
    exact (J_deriv E c t hc ht m).deriv

#print axioms term_deriv
#print axioms term_bound
#print axioms majorant_summable
#print axioms summable_term
#print axioms J_deriv
#print axioms J_zero
#print axioms all_heat_derivs
end FearlessWeightedHeat
