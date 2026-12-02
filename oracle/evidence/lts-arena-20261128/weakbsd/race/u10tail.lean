
/-! /solve#2 step 15 (/jspace): Λ_E32(1) > 0. Each cmFEPair is STRONG (f₀ = g₀ = 0), so Λ(s) = mellin f s for all s;
at s = 1 the sum of the two lattice pairs is ∫₀^∞ (E32 kernel) > 0. -/
open MeasureTheory Set

lemma cmFEPair_strong (a b : UnitAddCircle) : IsStrongFEPair (cmFEPair a b) := ⟨rfl, rfl⟩

/-- the real E32 kernel -/
noncomputable def E32K (x : ℝ) : ℝ :=
  evenKernel ((0 : ℝ) : UnitAddCircle) x * oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x
    + evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x * oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) x

theorem Lambda_E32_one :
    (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).Λ 1
      + (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).Λ 1
      = ((∫ x in Ioi (0 : ℝ), E32K x : ℝ) : ℂ) ∧ 0 < ∫ x in Ioi (0 : ℝ), E32K x := by
  have h1 := (cmFEPair_strong ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).hasMellin 1
  have h2 := (cmFEPair_strong ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).hasMellin 1
  -- at s = 1 the Mellin weight t^(s-1) is 1 on (0, ∞)
  have hw : ∀ (F : ℝ → ℂ), mellin F 1 = ∫ x in Ioi (0 : ℝ), F x := by
    intro F; unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp
  have hc1 : IntegrableOn (fun x => (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).f x) (Ioi 0) := by
    have := h1.1; unfold MellinConvergent at this
    refine this.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hc2 : IntegrableOn (fun x => (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).f x) (Ioi 0) := by
    have := h2.1; unfold MellinConvergent at this
    refine this.congr_fun (fun x hx => by simp) measurableSet_Ioi
  have hsum : (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).Λ 1
      + (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).Λ 1
      = ∫ x in Ioi (0 : ℝ), ((E32K x : ℝ) : ℂ) := by
    rw [← h1.2, ← h2.2, hw, hw, ← integral_add hc1 hc2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [cmFEPair, E32K]; push_cast; ring
  have hint : IntegrableOn E32K (Ioi 0) := by
    have : IntegrableOn (fun x => ((E32K x : ℝ) : ℂ)) (Ioi 0) := by
      refine (hc1.add hc2).congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, cmFEPair, E32K]; push_cast; ring
    exact this.re
  refine ⟨by rw [hsum, integral_complex_ofReal], ?_⟩
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := E32K) (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun x hx => (E32_kernel_pos hx).le)) hint).mpr ?_
  have : Function.support E32K ∩ Ioi 0 = Ioi 0 := by
    ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨(E32_kernel_pos h).ne', h⟩⟩
  rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
