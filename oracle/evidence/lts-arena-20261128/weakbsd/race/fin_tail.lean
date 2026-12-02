

/-! THE E5 CLOSE: seam the T-list kernel Fk to the peer's S5 block sum Fr5, transport E5_kernel_FE,
feed E5_weakBSD_of_FE. -/

def NormdR (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1
instance (x y : ℤ) : Decidable (NormdR x y) := by unfold NormdR; infer_instance
def chi5ZR (n : ℤ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1
def W5R (r q : ℤ) : ℤ := if NormdR r q then chi5ZR (r ^ 2 + q ^ 2) else 0
noncomputable def S5R : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 20).filter (fun i => NormdR i.1 i.2)

theorem T_weights : ∀ t ∈ T, t.1 = W5R (t.2.2 : ℤ) (t.2.1 : ℤ) := by decide
theorem T_set : S5R = (T.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).toFinset := by decide
theorem T_nodup : (T.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).Nodup := by decide

theorem T_S5_seam (g : ℤ → ℤ → ℂ) :
    (T.map (fun t => (t.1 : ℂ) * g (t.2.2 : ℤ) (t.2.1 : ℤ))).sum = ∑ i ∈ S5R, (W5R i.1 i.2 : ℂ) * g i.1 i.2 := by
  rw [T_set, List.sum_toFinset _ T_nodup, List.map_map]
  congr 1

theorem S5R_eq : S5R = E5L.S5 := by
  ext i; simp [S5R, E5L.S5, NormdR, Normd]

theorem chi5ZR_eq (n : ℤ) : chi5ZR n = E5L.chi5Z n := by
  unfold chi5ZR E5L.chi5Z
  split_ifs <;> omega

theorem W5R_eq (r q : ℤ) : W5R r q = E5L.W5 r q := by
  unfold W5R E5L.W5
  have : NormdR r q ↔ Normd r q := Iff.rfl
  by_cases h : Normd r q
  · rw [if_pos (this.2 h), if_pos h, chi5ZR_eq]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

theorem Fk_eq_Fr5 (x : ℝ) : Fk x = ((Fr5 x : ℝ) : ℂ) := by
  have h := T_S5_seam (fun r q => ((evenKernel (((q : ℝ) / 20 : ℝ) : UnitAddCircle) x *
    oddKernel (((r : ℝ) / 20 : ℝ) : UnitAddCircle) x : ℝ) : ℂ))
  unfold Fk
  have e : (T.map (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x *
      oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ) x : ℝ) : ℂ))) =
      (T.map (fun t => (t.1 : ℂ) * ((evenKernel ((((t.2.1 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle) x *
        oddKernel ((((t.2.2 : ℤ) : ℝ) / 20 : ℝ) : UnitAddCircle) x : ℝ) : ℂ))) := rfl
  rw [e, h, S5R_eq]
  unfold Fr5
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [W5R_eq]
  push_cast
  ring

theorem Fr5_FE (x : ℝ) (hx : 0 < x) :
    Fr5 (1 / x) = -(800 * x ^ 2) * Fr5 (800 * x) := by
  have h := E5_kernel_FE hx
  rw [Fk_eq_Fr5, Fk_eq_Fr5] at h
  have h' : ((Fr5 (1 / x) : ℝ) : ℂ) = ((-(800 * x ^ 2) * Fr5 (800 * x) : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  exact Complex.ofReal_injective h'

/-- WEAK BSD FOR y² = x³ − 25x (rank 1): no hypotheses. -/
theorem E5_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E5Q.toAffine :=
  E5_weakBSD_of_FE Fr5_FE

#print axioms E5_weakBSD
