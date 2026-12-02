import OddSquarefreeCoeff
/-! Genuine analytic continuation and rapid decay for every odd squarefree
congruent-number parameter prime to 3, not just 1 mod 4. -/
namespace GPT62AuxTwist
open Filter Set Asymptotics MeasureTheory Complex FearlessEvenFE FearlessSquarefreeAnalytic FearlessSquarefreeMoments
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
theorem heat_eq_block (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hsq : Squarefree n) (h3 : ¬3∣n)
    (t : ℝ) (ht : 0 < t) :
    FearlessUniversalMellin.heat (W n) (2*Real.pi) t =
      ((4*n:ℕ):ℂ) * blockF (famS n) (famW n) (4*n) (scale n*t) := by
  have hW : ∀ m : ℕ, m ≠ 0 → (W n).LFunction m = jacobiSym (m:ℤ) n * E32Q.LFunction m :=
    coeff_odd_squarefree n hodd hsq h3
  have h := En_qseries_positive n hn (W n) E32Q hW (fun m => E32_LFunction_eq_hc m) ht
  unfold scale FearlessUniversalMellin.heat
  rw [h]
  have hN : ((4*n:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show 4*n ≠ 0 by omega)
  rw [← mul_assoc, one_div, mul_inv_cancel₀ hN,one_mul]

theorem heat_entire (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hsq : Squarefree n) (h3 : ¬3∣n) :
    Differentiable ℂ (mellin (FearlessUniversalMellin.heat (W n) (2*Real.pi))) := by
  have hM : 0 < scale n := by unfold scale; positivity
  have heq : mellin (FearlessUniversalMellin.heat (W n) (2*Real.pi)) =
      fun s => ((4*n:ℕ):ℂ) * ((scale n:ℂ)^(-s) *
        mellin (blockF (famS n) (famW n) (4*n)) s) := by
    funext s
    have h : mellin (FearlessUniversalMellin.heat (W n) (2*Real.pi)) s =
        mellin (fun t => ((4*n:ℕ):ℂ) • blockF (famS n) (famW n) (4*n) (scale n*t)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [heat_eq_block n hn hodd hsq h3 t ht]; rfl
    rw [h,mellin_const_smul,mellin_comp_mul_left _ s hM]
    rfl
  rw [heq]
  exact (differentiable_const _).mul
    ((differentiable_id.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hM.ne'))).mul (block_entire n))

theorem continuation (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hsq : Squarefree n) (h3 : ¬3∣n) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation (W n).toAffine L := by
  let G := Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  refine ⟨mellin (FearlessUniversalMellin.heat (W n) (2*Real.pi)) * G,
    ⟨fun s => ((heat_entire n hn hodd hsq h3).mul (Gnorm_differentiable _)).analyticAt s,?_⟩⟩
  intro s hs
  exact FearlessUniversalMellin.heat_match (W n) (2*Real.pi) (by positivity) s hs

theorem heat_rapid (n : ℕ) (hn : 1<n) (hodd : Odd n)
    (hsq : Squarefree n) (h3 : ¬3∣n) :
    FearlessJet.Rapid (FearlessUniversalMellin.heat (W n) (2*Real.pi)) := by
  have hp : 0 < scale n := by unfold scale; positivity
  let P (i : ℤ × ℤ) := cmFEPairS
    ((((i.2:ℝ)/(4*n:ℕ)):ℝ):UnitAddCircle)
    ((((i.1:ℝ)/(4*n:ℕ)):ℝ):UnitAddCircle) (scale n) (scale n) hp hp
  have hP (i : ℤ × ℤ) : FearlessJet.Rapid (P i).f :=
    FearlessClaudeJet.pair_rapid (P i) rfl rfl
  have hsum := rapid_sum (famS n) (fun i t => (famW n i:ℂ)*(P i).f t)
    (fun i _ => rapid_mul _ (hP i) _)
  have hc := rapid_mul _ hsum ((4*n:ℕ):ℂ)
  apply rapid_congr_positive _ _ hc
  intro t ht
  rw [heat_eq_block n hn hodd hsq h3 t ht]
  rfl


#print axioms heat_eq_block
#print axioms heat_entire
#print axioms continuation
#print axioms heat_rapid
end GPT62AuxTwist
