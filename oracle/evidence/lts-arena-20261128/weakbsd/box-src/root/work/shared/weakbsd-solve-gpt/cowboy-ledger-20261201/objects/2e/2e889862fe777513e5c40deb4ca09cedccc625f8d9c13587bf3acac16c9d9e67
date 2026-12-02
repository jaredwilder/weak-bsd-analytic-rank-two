import Joint
/-! Exact positive and negative controls for residue quantization and finite factors. -/
namespace Campaign2
open Complex Filter
open scoped Topology

theorem monomial_residue (n : ℤ) :
    Tendsto (fun z : ℂ ↦ (z-1)*logDeriv (fun w : ℂ ↦ (w-1)^n) z)
      (𝓝[≠] 1) (𝓝 (n:ℂ)) := by
  apply log_residue_limit
  · fun_prop
  · exact meromorphicOrderAt_zpow_id_sub_const

theorem wrong_integer_band (n r : ℤ) (hne : n ≠ r) :
    ¬ ∀ᶠ z : ℂ in 𝓝[≠] (1:ℂ),
      |((z-1)*logDeriv (fun w : ℂ ↦ (w-1)^n) z).re - (r:ℝ)| ≤ 1/2 := by
  intro h
  apply hne
  apply residue_band_order (fun w : ℂ ↦ (w-1)^n) n r (𝓝[≠] 1) le_rfl
  · fun_prop
  · exact meromorphicOrderAt_zpow_id_sub_const
  · exact h

theorem good_hasse_unit (p a : ℝ) (hp : 1 < p) (ha : |a| ≤ 2*Real.sqrt p) :
    goodPoly p a 1 ≠ 0 := by
  apply goodPoly_center_ne_zero p a (by linarith)
  have hsq := Real.sq_sqrt (show 0 ≤ p by linarith)
  have hs : Real.sqrt p ≠ 1 := by
    intro he
    rw [he] at hsq
    norm_num at hsq
    linarith
  have hh : 0 < (Real.sqrt p-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
  have ha' := (le_abs_self a).trans ha
  nlinarith

theorem bad_semistable_unit (p a : ℝ) (hp : 1 < p) (ha : |a| ≤ 1) :
    badPoly p a 1 ≠ 0 :=
  badPoly_center_ne_zero p a (by linarith) (by linarith [le_abs_self a])

theorem singular_factor_negative : goodPoly 2 3 1 = 0 := by
  unfold goodPoly
  have he : exp (-(1 * (Real.log 2 : ℂ))) = (2:ℂ)⁻¹ := by
    rw [one_mul, exp_neg, ← ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  rw [he]
  norm_num

#print axioms monomial_residue
#print axioms wrong_integer_band
#print axioms good_hasse_unit
#print axioms bad_semistable_unit
#print axioms singular_factor_negative
end Campaign2
