import FearlessSquarefreeAnalytic
import FearlessPrimeOrder
/-! An all-rank exact moment certificate for squarefree twists. -/
namespace FearlessSquarefreeMoments
open Filter Set Asymptotics MeasureTheory Complex FearlessEvenFE FearlessSquarefreeAnalytic
open scoped Topology
set_option maxHeartbeats 10000000

theorem rapid_mul (f : ℝ → ℂ) (hf : FearlessJet.Rapid f) (c : ℂ) :
    FearlessJet.Rapid (fun t => c*f t) := by
  refine ⟨?_,fun a => (hf.2.1 a).const_mul_left c,fun b => (hf.2.2 b).const_mul_left c⟩
  exact hf.1.continuousOn_smul isOpen_Ioi.isLocallyClosed (continuousOn_const : ContinuousOn (fun _ : ℝ => c) (Ioi 0))

theorem rapid_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, FearlessJet.Rapid (f i)) :
    FearlessJet.Rapid (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (show FearlessJet.Rapid (fun _ : ℝ => (0:ℂ)) from
      ⟨locallyIntegrableOn_zero,fun a => isBigO_zero _ _,fun b => isBigO_zero _ _⟩)
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact ⟨h1.1.add h2.1,fun a => (h1.2.1 a).add (h2.2.1 a),
      fun b => (h1.2.2 b).add (h2.2.2 b)⟩

theorem rapid_congr_positive (f g : ℝ → ℂ) (hf : FearlessJet.Rapid f)
    (h : ∀ t > 0, f t = g t) : FearlessJet.Rapid g := by
  refine ⟨?_,?_,?_⟩
  · apply LocallyIntegrableOn.congr _ hf.1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h t ht
  · intro a
    refine (hf.2.1 a).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact h t ht
  · intro b
    exact (hf.2.2 b).congr' (eventually_nhdsWithin_of_forall h) Filter.EventuallyEq.rfl

theorem heat_rapid (n : ℕ) (hn : 1<n) (h4 : n%4=1)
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
  rw [heat_eq_block n hn h4 hsq h3 t ht]
  rfl

noncomputable def moment (n : ℕ) (j : ℕ) : ℂ :=
  ∫ t in Ioi (0:ℝ), Real.log t ^ j • FearlessUniversalMellin.heat (W n) (2*Real.pi) t

theorem weakBSD_iff_moments (n : ℕ) (hn : 1<n) (h4 : n%4=1)
    (hsq : Squarefree n) (h3 : ¬3∣n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W n).toAffine ↔
      (∀ j < Module.finrank ℤ (W n).toAffine.Point, moment n j = 0) ∧
        moment n (Module.finrank ℤ (W n).toAffine.Point) ≠ 0 := by
  let f := FearlessUniversalMellin.heat (W n) (2*Real.pi)
  let G := Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  have hf : FearlessJet.Rapid f := heat_rapid n hn h4 hsq h3
  have hd := FearlessJet.mellin_entire f hf
  have hG := Gnorm_differentiable (Complex.log ((2*Real.pi:ℝ):ℂ))
  have hG1 := Gnorm_one_ne_zero (Complex.log ((2*Real.pi:ℝ):ℂ))
  have hL : HasseWeil.HasAnalyticContinuation (W n).toAffine (G * mellin f) := by
    refine ⟨fun s => (hG.mul hd).analyticAt s,?_⟩
    intro s hs
    simpa [G,f,Pi.mul_apply,mul_comm] using FearlessUniversalMellin.heat_match (W n) (2*Real.pi) (by positivity) s hs
  have hj (j : ℕ) : iteratedDeriv j (mellin f) 1 = moment n j :=
    FearlessJet.central_jet f hf j
  let r := Module.finrank ℤ (W n).toAffine.Point
  have ho : meromorphicOrderAt (G * mellin f) 1 = r ↔
      analyticOrderAt (mellin f) 1 = r := by
    rw [meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1) hG1,
      (hd.analyticAt 1).meromorphicOrderAt_eq]
    cases h : analyticOrderAt (mellin f) 1 <;> simp [h]
  constructor
  · rintro ⟨K,hK,hKr⟩
    have hh := meromorphicOrderAt_congr (hL.hasMeromorphicContinuation.unique hK 1)
    rw [hKr] at hh
    have h := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mp (ho.mp hh)
    simpa only [hj] using h
  · intro h
    refine ⟨G*mellin f,hL.hasMeromorphicContinuation,ho.mpr ?_⟩
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mpr
    simpa only [hj] using h

#print axioms heat_rapid
#print axioms weakBSD_iff_moments
end FearlessSquarefreeMoments
