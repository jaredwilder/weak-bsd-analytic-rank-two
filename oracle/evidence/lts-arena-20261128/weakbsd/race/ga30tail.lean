

/-! GAP A piece 30: hcont + hdec for the real E5 kernel FkR (pair_of_scaled_kernel inputs). -/

open Filter Asymptotics

theorem list_continuousOn {α : Type*} (L : List α) (f : α → ℝ → ℝ) (s : Set ℝ)
    (h : ∀ t ∈ L, ContinuousOn (f t) s) : ContinuousOn (fun x => (L.map (fun t => f t x)).sum) s := by
  induction L with
  | nil => simpa using continuousOn_const
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun t ht => h t (by simp [ht])))

theorem FkR_continuousOn : ContinuousOn FkR (Set.Ioi 0) := by
  unfold FkR
  refine list_continuousOn T _ _ (fun t _ => ?_)
  exact continuousOn_const.mul ((continuousOn_evenKernel _).mul (continuousOn_oddKernel _))

theorem list_decay {α : Type*} (L : List α) (f : α → ℝ → ℝ)
    (h : ∀ t ∈ L, ∃ d > 0, f t =O[atTop] (fun x => Real.exp (-d * x))) :
    ∃ d > 0, (fun x => (L.map (fun t => f t x)).sum) =O[atTop] (fun x => Real.exp (-d * x)) := by
  induction L with
  | nil => exact ⟨1, one_pos, by simpa using isBigO_zero _ _⟩
  | cons a L ih =>
    obtain ⟨d1, hd1, h1⟩ := h a (by simp)
    obtain ⟨d2, hd2, h2⟩ := ih (fun t ht => h t (by simp [ht]))
    refine ⟨min d1 d2, lt_min hd1 hd2, ?_⟩
    have mono : ∀ d : ℝ, min d1 d2 ≤ d →
        (fun x => Real.exp (-d * x)) =O[atTop] (fun x => Real.exp (-(min d1 d2) * x)) := by
      intro d hd
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
      exact Real.exp_le_exp.2 (by nlinarith)
    simp only [List.map_cons, List.sum_cons]
    exact (h1.trans (mono d1 (min_le_left _ _))).add (h2.trans (mono d2 (min_le_right _ _)))

theorem FkR_decay : ∃ d > 0, FkR =O[atTop] (fun x => Real.exp (-d * x)) := by
  unfold FkR
  refine list_decay T _ (fun t _ => ?_)
  obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub ((((t.2.1 : ℕ) : ℤ) : ℝ) / 20 : ℝ)
  obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel ((((t.2.2 : ℕ) : ℤ) : ℝ) / 20 : ℝ)
  refine ⟨q, hq, ?_⟩
  have hb := bounded_of_sub_exp hp hE
  have := ((isBigO_const_const (t.1 : ℝ) one_ne_zero atTop).mul (hb.mul hO))
  refine this.congr' (Eventually.of_forall (fun x => by ring)) (Eventually.of_forall (fun x => by ring))

#print axioms FkR_continuousOn
#print axioms FkR_decay
