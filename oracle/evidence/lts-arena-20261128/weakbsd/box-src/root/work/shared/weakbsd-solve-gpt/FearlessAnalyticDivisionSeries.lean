import FearlessDivisionZeta
/-! An actual analytic sampling Dirichlet series, with its convergence
threshold proved by the local analytic factorization, not guessed from data. -/
namespace FearlessAnalyticDivisionSeries
open Complex Filter Set Asymptotics
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def sample (n:ℕ) : ℂ := 1+(n:ℂ)⁻¹
noncomputable def weight (L:ℂ→ℂ) (n:ℕ) : ℂ := (L (sample n))⁻¹

theorem sample_limit : Tendsto sample atTop (𝓝 1) := by
  have hr : Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have h := hc.const_add 1
  change Tendsto (fun n:ℕ => 1+(n:ℂ)⁻¹) atTop (𝓝 1)
  simpa [Function.comp_def] using h

theorem term_ratio_limit (L:ℂ→ℂ) (r:ℕ) (hL:AnalyticAt ℂ L 1)
    (hr:analyticOrderAt L 1=r) (s:ℂ) :
    ∃ c:ℂ, c≠0 ∧ Tendsto
      (fun n:ℕ => LSeries.term (1:ℕ→ℂ) (s-(r:ℂ)) n /
        LSeries.term (weight L) s n) atTop (𝓝 c) := by
  obtain ⟨g,hg,hg0,he⟩ := hL.analyticOrderAt_eq_natCast.mp hr
  refine ⟨g 1,hg0,?_⟩
  have ht := hg.continuousAt.tendsto.comp sample_limit
  apply ht.congr'
  filter_upwards [sample_limit.eventually he, eventually_gt_atTop (0:ℕ),
    ht.eventually_ne hg0] with n hn hn0 hgn
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn0.ne'
  have hnP : (n:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
  have hh : sample n-1=(n:ℂ)⁻¹ := by unfold sample; ring
  change L (sample n)= (sample n-1)^r • g (sample n) at hn
  rw [LSeries.term_of_ne_zero hn0.ne',LSeries.term_of_ne_zero hn0.ne']
  change g (sample n) = (1/(n:ℂ)^(s-(r:ℂ)))/((L (sample n))⁻¹/(n:ℂ)^s)
  rw [hn,hh,smul_eq_mul,inv_pow,Complex.cpow_sub _ _ hnC,Complex.cpow_natCast]
  change g (sample n) = _
  field_simp [hnC,hnP,hgn]

theorem summable_iff (L:ℂ→ℂ) (r:ℕ) (hL:AnalyticAt ℂ L 1)
    (hr:analyticOrderAt L 1=r) (s:ℂ) :
    LSeriesSummable (weight L) s ↔ 1+(r:ℝ)<s.re := by
  obtain ⟨c,hc,ht⟩ := term_ratio_limit L r hL hr s
  have hθ := isTheta_of_div_tendsto_nhds_ne_zero ht hc
  have hiff : LSeriesSummable (weight L) s ↔ LSeriesSummable (1:ℕ→ℂ) (s-(r:ℂ)) := by
    constructor
    · intro h
      exact summable_of_isBigO_nat h.norm hθ.2.norm_right
    · intro h
      exact summable_of_isBigO_nat h.norm hθ.1.norm_right
  rw [hiff,LSeriesSummable_one_iff]
  simp
  constructor <;> intro h <;> linarith

theorem order_iff_same_abscissa (E:WeierstrassCurve ℚ) [E.IsElliptic]
    (L:ℂ→ℂ) (r:ℕ) (hL:HasseWeil.HasAnalyticContinuation E.toAffine L)
    (hr:analyticOrderAt L 1=r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E.toAffine ↔
      ∀ s:ℂ, LSeriesSummable (weight L) s ↔
        LSeriesSummable (FearlessDivisionZeta.coeff E.toAffine.Point) s := by
  have hm : meromorphicOrderAt L 1=r := by
    rw [(hL.1 1).meromorphicOrderAt_eq,hr]
    rfl
  rw [FearlessPrimeOrder.order_unique E L r hL hm]
  constructor
  · intro h s
    rw [summable_iff L r (hL.1 1) hr s,FearlessDivisionZeta.elliptic_arithmetic_series E s,h]
  · intro h
    let a := Module.finrank ℤ E.toAffine.Point
    have hh (t:ℝ) : 1+(r:ℝ)<t ↔ 1+(a:ℝ)<t := by
      have hh := h (t:ℂ)
      rw [summable_iff L r (hL.1 1) hr _,FearlessDivisionZeta.elliptic_arithmetic_series E] at hh
      simpa [a] using hh
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have hlt' : (r:ℝ)<(a:ℝ) := by exact_mod_cast hlt
      exact (lt_irrefl (1+(a:ℝ))) ((hh (1+(a:ℝ))).mp (by linarith))
    · have hgt' : (a:ℝ)<(r:ℝ) := by exact_mod_cast hgt
      exact (lt_irrefl (1+(r:ℝ))) ((hh (1+(r:ℝ))).mpr (by linarith))

#print axioms sample_limit
#print axioms term_ratio_limit
#print axioms summable_iff
#print axioms order_iff_same_abscissa
end FearlessAnalyticDivisionSeries
