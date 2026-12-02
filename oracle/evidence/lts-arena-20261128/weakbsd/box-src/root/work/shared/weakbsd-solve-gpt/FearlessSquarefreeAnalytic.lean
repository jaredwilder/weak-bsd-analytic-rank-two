import FearlessSquarefreeCoeff
import FearlessSquarefreeSeries
import FearlessUniversalMellin
import FearlessE41Analytic
/-! Global analytic continuation of all squarefree congruent-number twists
n = 1 mod 4, 3 not dividing n. The individual theta blocks supply
rapid decay and entire Mellin transforms without any global root-number hypothesis. -/
namespace FearlessSquarefreeAnalytic
open Filter Set Asymptotics MeasureTheory Complex FearlessEvenFE
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
abbrev W (n : ℕ) := FearlessSquarefreeCoeff.EnQ (n:ℤ)
noncomputable def scale (n : ℕ) : ℝ := 2*((4*n:ℕ):ℝ)^2
noncomputable def B (n : ℕ) (i : ℤ × ℤ) : WeakFEPair ℂ :=
  FearlessEvenFE.cmFEPair ((((i.2:ℝ)/(4*n:ℕ)):ℝ):UnitAddCircle)
    ((((i.1:ℝ)/(4*n:ℕ)):ℝ):UnitAddCircle)

theorem block_mellin (n : ℕ) (s : ℂ) :
    mellin (blockF (famS n) (famW n) (4*n)) s =
      ∑ i ∈ famS n, (famW n i:ℂ) * (B n i).Λ s := by
  have hfun : blockF (famS n) (famW n) (4*n) =
      fun t => ∑ i ∈ famS n, (famW n i:ℂ) * (B n i).f t := rfl
  rw [hfun]
  unfold mellin
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [WeakFEPair.Λ_eq_mellin_of_zero' _ rfl rfl]
    unfold mellin
    rw [← integral_const_mul]
    congr 1; funext t; simp only [smul_eq_mul]; ring
  · intro i _
    have h := (FearlessE41Analytic.E41F_mellinConvergent_of_zero (B n i) rfl rfl s).const_smul (famW n i:ℂ)
    unfold MellinConvergent at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul] <;> ring

theorem block_entire (n : ℕ) : Differentiable ℂ (mellin (blockF (famS n) (famW n) (4*n))) := by
  have heq : mellin (blockF (famS n) (famW n) (4*n)) =
      fun s => ∑ i ∈ famS n, (famW n i:ℂ) * (B n i).Λ s := funext (block_mellin n)
  rw [heq]
  exact Differentiable.fun_sum (fun i _ =>
    (differentiable_const _).mul (fun s => (B n i).differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)))

theorem heat_eq_block (n : ℕ) (hn : 1 < n) (h4 : n%4=1) (hsq : Squarefree n) (h3 : ¬3∣n)
    (t : ℝ) (ht : 0 < t) :
    FearlessUniversalMellin.heat (W n) (2*Real.pi) t =
      ((4*n:ℕ):ℂ) * blockF (famS n) (famW n) (4*n) (scale n*t) := by
  have hW : ∀ m : ℕ, m ≠ 0 → (W n).LFunction m = jacobiSym (m:ℤ) n * E32Q.LFunction m :=
    FearlessSquarefreeCoeff.En_family_coeff_sqfree n h4 hsq h3
  have h := En_qseries_positive n hn (W n) E32Q hW (fun m => E32_LFunction_eq_hc m) ht
  unfold scale FearlessUniversalMellin.heat
  rw [h]
  have hN : ((4*n:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show 4*n ≠ 0 by omega)
  rw [← mul_assoc, one_div, mul_inv_cancel₀ hN,one_mul]

theorem heat_entire (n : ℕ) (hn : 1 < n) (h4 : n%4=1) (hsq : Squarefree n) (h3 : ¬3∣n) :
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
      rw [heat_eq_block n hn h4 hsq h3 t ht]; rfl
    rw [h,mellin_const_smul,mellin_comp_mul_left _ s hM]
    rfl
  rw [heq]
  exact (differentiable_const _).mul
    ((differentiable_id.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hM.ne'))).mul (block_entire n))

theorem continuation (n : ℕ) (hn : 1 < n) (h4 : n%4=1) (hsq : Squarefree n) (h3 : ¬3∣n) :
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation (W n).toAffine L := by
  let G := Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  refine ⟨mellin (FearlessUniversalMellin.heat (W n) (2*Real.pi)) * G,
    ⟨fun s => ((heat_entire n hn h4 hsq h3).mul (Gnorm_differentiable _)).analyticAt s,?_⟩⟩
  intro s hs
  exact FearlessUniversalMellin.heat_match (W n) (2*Real.pi) (by positivity) s hs

#print axioms block_mellin
#print axioms block_entire
#print axioms heat_eq_block
#print axioms heat_entire
#print axioms continuation
end FearlessSquarefreeAnalytic
