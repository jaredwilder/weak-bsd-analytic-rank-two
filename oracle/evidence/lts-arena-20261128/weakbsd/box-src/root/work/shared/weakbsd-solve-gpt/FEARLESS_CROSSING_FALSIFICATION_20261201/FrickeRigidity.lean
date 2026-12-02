import Negative29
/-! Uniqueness of the actual Fricke scale and sign, independently of BSD.
Uses the certified first Fourier coefficient and rigorous heat tails. -/
namespace FearlessFrickeRigidity
open FearlessUniversalFricke FearlessUniversalMomentBound FearlessExplicitUniversalBound
open FearlessSeriesBracket Complex
set_option maxHeartbeats 10000000

theorem upper_heat (E:WeierstrassCurve ℚ) (c t:ℝ) (hc:0<c) (ht:0<t)
    (hct:64≤c*t) : F E c t ≤ 2*Real.exp (-(c*t)) := by
  let r := q c t
  have hr : 0<r := Real.exp_pos _
  have hs : r≤1/1000 := q_small c t hct
  have hr1 : r<1 := hs.trans_lt (by norm_num)
  rw [F_eq E c t hc ht]
  have h := series_tail (a E) (a_bound E) hr.le hr1 1
  simp only [Finset.sum_range_one,a_zero,zero_add,pow_one,one_mul] at h
  have htail := GPT6SignedBridge.quadratic_tail_lt_q_of_small_q r hr hs
  have hh := (abs_le.mp h).2
  change series (a E) c t - r ≤ tail r 2 at hh
  change series (a E) c t ≤ 2*r
  linarith

theorem scale_eq (E:WeierstrassCurve ℚ) (c d x y:ℝ) (h:c*x=d*y) :
    heat E c x=heat E d y := by
  change FearlessUniversalMellin.heat E c x = FearlessUniversalMellin.heat E d y
  unfold FearlessUniversalMellin.heat
  apply tsum_congr
  intro k
  congr 2
  apply congrArg Real.exp
  calc
    -(c * ((k:ℝ)+1) * x) = -(c*x*((k:ℝ)+1)) := by ring
    _ = -(d*y*((k:ℝ)+1)) := by rw [h]
    _ = _ := by ring

theorem abs_fricke (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (h:FrickeLaw E c ε) (x:ℝ) (hx:0<x) :
    |F E c (1/x)|=x^2*|F E c x| := by
  have hs := GPT6UniversalHeatTail.actual_fricke_scalar_is_plus_or_minus_one E c hc ε h
  have hh := congrArg Complex.re (h x hx)
  change F E c (1/x) = (ε*(x:ℂ)^2*heat E c x).re at hh
  rcases hs with he|he
  · rw [he,one_mul,←Complex.ofReal_pow,Complex.mul_re] at hh
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
    rw [hh,abs_mul,abs_of_nonneg (sq_nonneg x)]
    rfl
  · rw [he,neg_one_mul,neg_mul,Complex.neg_re,←Complex.ofReal_pow,Complex.mul_re] at hh
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
    rw [hh,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg x)]
    rfl

theorem no_scale_lt (E:WeierstrassCurve ℚ) (c d:ℝ) (hc:0<c) (hd:0<d)
    (ε η:ℂ) (h:FrickeLaw E c ε) (h':FrickeLaw E d η) : ¬ c<d := by
  intro hcd
  let k := d/c
  have hk : 1<k := (lt_div_iff₀ hc).mpr (by simpa using hcd)
  have hk0 : 0<k := by linarith
  have hk_eq : c*k=d := by dsimp [k]; field_simp
  have hgap : 0<d*k-c := by
    have hh := mul_lt_mul_of_pos_left hk hd
    linarith
  let t := max (max (64/c) (64/(d*k))) ((4*k^2+1)/(d*k-c))+1
  have ht64 : 64/c<t := by dsimp [t]; linarith [le_max_left (64/c) (64/(d*k)),le_max_left (max (64/c) (64/(d*k))) ((4*k^2+1)/(d*k-c))]
  have ht64' : 64/(d*k)<t := by dsimp [t]; linarith [le_max_right (64/c) (64/(d*k)),le_max_left (max (64/c) (64/(d*k))) ((4*k^2+1)/(d*k-c))]
  have ht : 0<t := (div_pos (by norm_num) hc).trans ht64
  have hkt : 0<k*t := mul_pos hk0 ht
  have hct : 64≤c*t := by
    have hh := (div_lt_iff₀ hc).mp ht64
    linarith
  have hdt : 64≤d*(k*t) := by
    have hh := (div_lt_iff₀ (mul_pos hd hk0)).mp ht64'
    linarith only [show t*(d*k)=d*(k*t) by ring,hh]
  have hsmall : heat E c (1/t)=heat E d (1/(k*t)) := by
    apply scale_eq
    rw [← hk_eq]
    field_simp [ht.ne',hk0.ne']
  have hsmallR := congrArg Complex.re hsmall
  change F E c (1/t)=F E d (1/(k*t)) at hsmallR
  have hp := FearlessExplicitUniversalBound.F_lower E c t hc ht hct
  have hp' := FearlessExplicitUniversalBound.F_lower E d (k*t) hd hkt hdt
  have hcpos : 0<F E c t := (half_pos (Real.exp_pos _)).trans_le hp
  have hdpos : 0<F E d (k*t) := (half_pos (Real.exp_pos _)).trans_le hp'
  have ha := abs_fricke E c hc ε h t ht
  have hb := abs_fricke E d hd η h' (k*t) hkt
  rw [hsmallR,abs_of_pos hcpos] at ha
  rw [abs_of_pos hdpos] at hb
  have heq : F E c t=k^2*F E d (k*t) := by
    have he : t^2*F E c t=t^2*(k^2*F E d (k*t)) := by
      rw [← ha,hb]
      ring
    exact mul_left_cancel₀ (pow_ne_zero _ ht.ne') he
  have hbound := upper_heat E d (k*t) hd hkt hdt
  have hineq : Real.exp (-(c*t))/2 ≤ k^2*(2*Real.exp (-(d*(k*t)))) :=
    hp.trans (heq ▸ mul_le_mul_of_nonneg_left hbound (sq_nonneg k))
  have hratio : Real.exp ((d*k-c)*t) ≤ 4*k^2 := by
    rw [← show -(c*t) - -(d*(k*t)) = (d*k-c)*t by ring,Real.exp_sub]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hineq]
  have htgap : (4*k^2+1)/(d*k-c)<t := by
    dsimp [t]
    linarith [le_max_right (max (64/c) (64/(d*k))) ((4*k^2+1)/(d*k-c))]
  have hbig := (div_lt_iff₀ hgap).mp htgap
  have hex := Real.add_one_le_exp ((d*k-c)*t)
  nlinarith only [hbig,hex,hratio]

theorem scale_unique (E:WeierstrassCurve ℚ) (c d:ℝ) (hc:0<c) (hd:0<d)
    (ε η:ℂ) (h:FrickeLaw E c ε) (h':FrickeLaw E d η) : c=d :=
  le_antisymm (le_of_not_gt (no_scale_lt E d c hd hc η ε h' h))
    (le_of_not_gt (no_scale_lt E c d hc hd ε η h h'))

theorem sign_unique (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε η:ℂ) (h:FrickeLaw E c ε) (h':FrickeLaw E c η) : ε=η := by
  let t := max 1 (Real.log 1000/c)
  have ht : 0<t := zero_lt_one.trans_le (le_max_left _ _)
  have hn := GPT6UniversalHeatTail.universal_complex_heat_nonzero E c t hc (le_max_right _ _)
  have he := (h t ht).symm.trans (h' t ht)
  have htC : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  exact mul_right_cancel₀ (pow_ne_zero 2 htC) (mul_right_cancel₀ hn he)

#print axioms upper_heat
#print axioms scale_eq
#print axioms abs_fricke
#print axioms no_scale_lt
#print axioms scale_unique
#print axioms sign_unique
end FearlessFrickeRigidity
