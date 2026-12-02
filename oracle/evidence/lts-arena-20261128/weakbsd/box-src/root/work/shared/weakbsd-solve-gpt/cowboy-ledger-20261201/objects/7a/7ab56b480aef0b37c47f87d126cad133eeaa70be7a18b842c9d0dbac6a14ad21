import FormalConjectures.Millennium.BSD
/-! /solve step 4 (/thinkbigger): WeakFEPair decay field for the CM twist-family kernel (any shifts a, b). -/
open HurwitzZeta Filter Asymptotics

#check @isLittleO_exp_neg_mul_rpow_atTop

lemma exp_neg_isBigO_one {p : ℝ} (hp : 0 < p) :
    (fun x : ℝ => Real.exp (-p * x)) =O[atTop] (fun _ => (1 : ℝ)) := by
  have : Tendsto (fun x : ℝ => Real.exp (-p * x)) atTop (nhds 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
    exact h
  exact this.isBigO_one ℝ

lemma evenKernel_isBigO_one (a : UnitAddCircle) :
    (fun x : ℝ => evenKernel a x) =O[atTop] (fun _ => (1 : ℝ)) := by
  obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub a
  have h := (hE.trans (exp_neg_isBigO_one hp)).add
    (isBigO_const_const (if a = 0 then (1 : ℝ) else 0) one_ne_zero atTop)
  simpa using h

theorem cmKernel_hf_top (a b : UnitAddCircle) (r : ℝ) :
    (fun x : ℝ => evenKernel a x * oddKernel b x - 0) =O[atTop] fun x => x ^ r := by
  obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel b
  have h := (evenKernel_isBigO_one a).mul hO
  simp only [sub_zero, one_mul] at h ⊢
  exact h.trans (isLittleO_exp_neg_mul_rpow_atTop hq r).isBigO
