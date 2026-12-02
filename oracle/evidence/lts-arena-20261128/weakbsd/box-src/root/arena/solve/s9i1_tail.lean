
/- 36a1: Lambda(1) > 0 and the conditional close (rank 0 + normalization -> WeakBSD), transplanted from E32. -/
open MeasureTheory Set

lemma cmFEPairS_strong (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    IsStrongFEPair (cmFEPairS a b α β hα hβ) := ⟨rfl, rfl⟩

noncomputable def C36K (x : ℝ) : ℝ :=
  evenKernel ((0 : ℝ) : UnitAddCircle) (12 * x) * oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * x)
    + evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * x) * oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * x)

theorem C36K_pos {x : ℝ} (hx : 0 < x) : 0 < C36K x := by
  have := C36_kernel_pos hx
  unfold C36K; linarith [mul_comm (oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * x))
    (evenKernel ((0 : ℝ) : UnitAddCircle) (12 * x)),
    mul_comm (oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * x))
    (evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * x))]

theorem LambdaC36'_one_ne_zero : LambdaC36' 1 ≠ 0 := by
  have h1 := (cmFEPairS_strong ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36
    (by norm_num) (by norm_num)).hasMellin 1
  have h2 := (cmFEPairS_strong ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36
    (by norm_num) (by norm_num)).hasMellin 1
  have hw : ∀ (F : ℝ → ℂ), mellin F 1 = ∫ x in Set.Ioi (0 : ℝ), F x := by
    intro F; unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp
  have hc1 := h1.1; unfold MellinConvergent at hc1
  have hc1' : IntegrableOn (fun x => (cmFEPairS ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36
      (by norm_num) (by norm_num)).f x) (Set.Ioi 0) := hc1.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hc2 := h2.1; unfold MellinConvergent at hc2
  have hc2' : IntegrableOn (fun x => (cmFEPairS ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36
      (by norm_num) (by norm_num)).f x) (Set.Ioi 0) := hc2.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hsum : LambdaC36' 1 = ∫ x in Set.Ioi (0 : ℝ), ((C36K x : ℝ) : ℂ) := by
    unfold LambdaC36'
    rw [← h1.2, ← h2.2, hw, hw, ← integral_add hc1' hc2']
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [cmFEPairS, C36K]; push_cast; ring
  have hint : IntegrableOn C36K (Set.Ioi 0) := by
    have : IntegrableOn (fun x => ((C36K x : ℝ) : ℂ)) (Set.Ioi 0) := by
      refine (hc1'.add hc2').congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, cmFEPairS, C36K]; push_cast; ring
    exact this.re
  have hpos : 0 < ∫ x in Set.Ioi (0 : ℝ), C36K x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (f := C36K) (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun x hx => (C36K_pos hx).le)) hint).mpr ?_
    have : Function.support C36K ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext x; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]
      exact ⟨fun h => h.2, fun h => ⟨(C36K_pos h).ne', h⟩⟩
    rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  rw [hsum, integral_complex_ofReal]
  exact_mod_cast hpos.ne'

namespace C36R
def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).toAffine
end C36R

/-- THE 36a1 CLOSE, conditional on exactly two walls: rank 0 and the normalization identity. -/
theorem C36_weakBSD_of_walls (hrank : Module.finrank ℤ C36R.E.Point = 0) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaC36' s * G s = C36R.E.LSeries s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD C36R.E := by
  have hd : Differentiable ℂ (fun s => LambdaC36' s * G s) := LambdaC36'_differentiable.mul hG
  refine ⟨fun s => LambdaC36' s * G s, ⟨fun z => (hd.analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have h0 : meromorphicOrderAt (fun s => LambdaC36' s * G s) 1 = 0 :=
    meromorphicOrderAt_eq_zero_of_analytic (L := fun s => LambdaC36' s * G s)
      ((LambdaC36'_differentiable.analyticAt 1).mul (hG.analyticAt 1))
      (mul_ne_zero LambdaC36'_one_ne_zero hG1)
  rw [h0, hrank]
  rfl

#print axioms C36_weakBSD_of_walls
