import TailAcceleration
/-! Necessary coefficient identities for a genuine Fricke equation. -/
namespace FearlessLocalFricke
open FearlessUniversalFricke FearlessUniversalMomentBound FearlessWeightedHeat
open FearlessExplicitUniversalBound Filter Set
open scoped Topology
set_option maxHeartbeats 10000000

theorem G_zero (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) :
    G E c 0=J E c 0 1 := by
  unfold G
  rw [Real.exp_zero,one_mul,J_zero E c 1 hc zero_lt_one]

theorem G_deriv (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) (u:ℝ) :
    HasDerivAt (G E c)
      (Real.exp u * F E c (Real.exp u) +
        Real.exp u ^ 2 * J E c 1 (Real.exp u)) u := by
  have he := Real.hasDerivAt_exp u
  have hj := J_deriv E c (Real.exp u) hc (Real.exp_pos _) 0
  have h := he.mul (hj.comp u he)
  have heq : (fun x:ℝ=>Real.exp x * J E c 0 (Real.exp x))=G E c := by
    funext x
    unfold G
    rw [J_zero E c (Real.exp x) hc (Real.exp_pos _)]
  rw [←heq]
  convert! h using 1
  · simp only [Function.comp_apply,zero_add]
    rw [J_zero E c (Real.exp u) hc (Real.exp_pos _)]
    ring

theorem G_first (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) :
    iteratedDeriv 1 (G E c) 0=J E c 0 1+J E c 1 1 := by
  rw [iteratedDeriv_one,(G_deriv E c hc 0).deriv,Real.exp_zero]
  rw [J_zero E c 1 hc zero_lt_one]
  ring

theorem negative_sign_center (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (h:FrickeLaw E c (-1)) : J E c 0 1=0 := by
  rw [←G_zero E c hc]
  have hh := (parity_jet_iff_fricke E c (-1) hc).mp (by simpa using h) 0 (by norm_num)
  simpa using hh

theorem positive_sign_center (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (h:FrickeLaw E c 1) : J E c 0 1+J E c 1 1=0 := by
  rw [←G_first E c hc]
  apply (parity_jet_iff_fricke E c 1 hc).mp (by simpa using h) 1
  norm_num

theorem E29_false_center :
    ¬FrickeLaw (FearlessPrimeFamily.W 29) (-Real.log (9/10)) (-1) := by
  let d := -Real.log (9/10:ℝ)
  have hd : 0<d := by dsimp [d]; have := Real.log_neg (by norm_num : (0:ℝ)<9/10) (by norm_num : (9/10:ℝ)<1); linarith
  intro hf
  have hz := negative_sign_center (FearlessPrimeFamily.W 29) d hd hf
  rw [J_zero _ _ _ hd zero_lt_one,
    F_eq _ _ _ hd zero_lt_one,FearlessSeriesBracket.series] at hz
  have hq : FearlessSeriesBracket.q d 1=9/10 := by
    unfold FearlessSeriesBracket.q d
    rw [mul_one,neg_neg,Real.exp_log (by norm_num)]
  rw [hq] at hz
  have hneg := FearlessNegative29.neg_q
  change (∑' k:ℕ, ((FearlessPrimeFamily.W 29).LFunction (k+1):ℝ)*(9/10:ℝ)^(k+1))=0 at hz
  linarith

#print axioms G_zero
#print axioms G_deriv
#print axioms G_first
#print axioms negative_sign_center
#print axioms positive_sign_center
#print axioms E29_false_center
end FearlessLocalFricke
