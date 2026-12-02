import FormalConjectures.WeakBSDPriv.E32Close
/-! GAP A piece 13: the unit-orbit sum on the Gaussian lattice. For any rotation-invariant g (absolutely
summable against |x|+|y|), Σ_v (x+y)χ₄(x+y)·g(v) = 4·Σ_{Normd v} x·g(v). -/

def chi4z (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

def hw (v : ℤ × ℤ) : ℤ := (v.1 + v.2) * chi4z (v.1 + v.2)

def r1e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (-v.2, v.1), fun v => (v.2, -v.1), fun v => by simp, fun v => by simp⟩
def r2e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (-v.1, -v.2), fun v => (-v.1, -v.2), fun v => by simp, fun v => by simp⟩
def r3e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (v.2, -v.1), fun v => (-v.2, v.1), fun v => by simp, fun v => by simp⟩

theorem orbit_weight (x y : ℤ) (h : Normd x y) :
    hw (x, y) + hw (-y, x) + hw (-x, -y) + hw (y, -x) = 4 * x := by
  unfold Normd at h
  unfold hw chi4z
  simp only
  split_ifs <;> omega

theorem hw_bound (v : ℤ × ℤ) : |(hw v : ℝ)| ≤ (|v.1| + |v.2| : ℤ) := by
  unfold hw chi4z
  split_ifs <;> push_cast <;> simp only [mul_one, mul_neg, mul_zero, abs_neg, abs_zero] <;>
    first | positivity | (rw [abs_le]; constructor <;> cases abs_cases (v.1 : ℝ) <;> cases abs_cases (v.2 : ℝ) <;> linarith)

/-- pointwise: each odd point is exactly one rotation of a Normd point -/
theorem orbit_split (g : ℤ × ℤ → ℂ) (v : ℤ × ℤ) :
    (hw v : ℂ) * g v =
      (if Normd v.1 v.2 then (hw v : ℂ) * g v else 0) +
      (if Normd v.2 (-v.1) then (hw v : ℂ) * g v else 0) +
      (if Normd (-v.1) (-v.2) then (hw v : ℂ) * g v else 0) +
      (if Normd (-v.2) v.1 then (hw v : ℂ) * g v else 0) := by
  obtain ⟨a, b⟩ := v
  simp only
  by_cases hp : (a + b) % 2 = 1
  · have e := exists_normalized_rotation a b hp
    have u := normalized_rotation_unique a b
    rcases e with h | h | h | h
    · have n2 : ¬ Normd b (-a) := by unfold Normd at *; omega
      have n3 : ¬ Normd (-a) (-b) := by unfold Normd at *; omega
      have n4 : ¬ Normd (-b) a := by unfold Normd at *; omega
      rw [if_pos h, if_neg n2, if_neg n3, if_neg n4]; ring
    · have n1 : ¬ Normd a b := by unfold Normd at *; omega
      have n2 : ¬ Normd b (-a) := by unfold Normd at *; omega
      have n3 : ¬ Normd (-a) (-b) := by unfold Normd at *; omega
      rw [if_neg n1, if_neg n2, if_neg n3, if_pos h]; ring
    · have n1 : ¬ Normd a b := by unfold Normd at *; omega
      have n2 : ¬ Normd b (-a) := by unfold Normd at *; omega
      have n4 : ¬ Normd (-b) a := by unfold Normd at *; omega
      rw [if_neg n1, if_neg n2, if_pos h, if_neg n4]; ring
    · have n1 : ¬ Normd a b := by unfold Normd at *; omega
      have n3 : ¬ Normd (-a) (-b) := by unfold Normd at *; omega
      have n4 : ¬ Normd (-b) a := by unfold Normd at *; omega
      rw [if_neg n1, if_pos h, if_neg n3, if_neg n4]; ring
  · have : hw (a, b) = 0 := by unfold hw chi4z; rw [if_neg (by simp only; omega), if_neg (by simp only; omega)]; ring
    rw [this]; simp



/-! GAP A piece 14: the orbit identity summed over the whole lattice. -/
theorem piece_summable (g : ℤ × ℤ → ℂ) (hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖))
    (c : ℤ × ℤ → Prop) [DecidablePred c] :
    Summable (fun v : ℤ × ℤ => if c v then (hw v : ℂ) * g v else 0) := by
  refine Summable.of_norm_bounded hS (fun v => ?_)
  split_ifs
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (hw_bound v) (norm_nonneg _)
  · simp only [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)

theorem orbit_tsum (g : ℤ × ℤ → ℂ) (hg : ∀ v : ℤ × ℤ, g (-v.2, v.1) = g v)
    (hS : Summable (fun v : ℤ × ℤ => ((|v.1| + |v.2| : ℤ) : ℝ) * ‖g v‖)) :
    ∑' v : ℤ × ℤ, (hw v : ℂ) * g v = 4 * ∑' v : ℤ × ℤ, (if Normd v.1 v.2 then (v.1 : ℂ) * g v else 0) := by
  have g2 : ∀ v : ℤ × ℤ, g (-v.1, -v.2) = g v := by
    intro v; have := hg (-v.2, v.1); simp only [neg_neg] at this; rw [this, hg]
  have g3 : ∀ v : ℤ × ℤ, g (v.2, -v.1) = g v := by
    intro v; have := g2 (-v.2, v.1); simp only [neg_neg] at this; rw [this, hg]
  have s1 := piece_summable g hS (fun v => Normd v.1 v.2)
  have s2 := piece_summable g hS (fun v => Normd v.2 (-v.1))
  have s3 := piece_summable g hS (fun v => Normd (-v.1) (-v.2))
  have s4 := piece_summable g hS (fun v => Normd (-v.2) v.1)
  rw [tsum_congr (orbit_split g), Summable.tsum_add ((s1.add s2).add s3) s4, Summable.tsum_add (s1.add s2) s3, Summable.tsum_add s1 s2]
  rw [← Equiv.tsum_eq r1e (fun v => if Normd v.2 (-v.1) then (hw v : ℂ) * g v else 0),
      ← Equiv.tsum_eq r2e (fun v => if Normd (-v.1) (-v.2) then (hw v : ℂ) * g v else 0),
      ← Equiv.tsum_eq r3e (fun v => if Normd (-v.2) v.1 then (hw v : ℂ) * g v else 0)]
  simp only [r1e, r2e, r3e, Equiv.coe_fn_mk, neg_neg]
  -- each rotated piece is Σ' [Normd w] hw(rot w) g w
  have q : ∀ (f : ℤ × ℤ → ℤ × ℤ) (hf : ∀ w, g (f w) = g w),
      (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw (f w) : ℂ) * g (f w) else 0) =
      (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw (f w) : ℂ) * g w else 0) := by
    intro f hf; funext w; rw [hf]
  have e2 := q (fun w => (-w.2, w.1)) hg
  have e3 := q (fun w => (-w.1, -w.2)) g2
  have e4 := q (fun w => (w.2, -w.1)) g3
  try simp only at e2 e3 e4
  rw [e2, e3, e4]
  have t1 : Summable (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw w : ℂ) * g w else 0) := s1
  have bnd : ∀ (f : ℤ × ℤ → ℤ × ℤ), (∀ w, |(hw (f w) : ℝ)| ≤ ((|w.1| + |w.2| : ℤ) : ℝ)) →
      Summable (fun w : ℤ × ℤ => if Normd w.1 w.2 then (hw (f w) : ℂ) * g w else 0) := by
    intro f hb
    refine Summable.of_norm_bounded hS (fun w => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_intCast]; exact mul_le_mul_of_nonneg_right (hb w) (norm_nonneg _)
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
  have b2 := bnd (fun w => (-w.2, w.1)) (fun w => by
    have := hw_bound (-w.2, w.1); simp only [abs_neg] at this; push_cast at this ⊢; linarith [abs_nonneg (w.1 : ℝ)])
  have b3 := bnd (fun w => (-w.1, -w.2)) (fun w => by
    have := hw_bound (-w.1, -w.2); simp only [abs_neg] at this; push_cast at this ⊢; linarith)
  have b4 := bnd (fun w => (w.2, -w.1)) (fun w => by
    have := hw_bound (w.2, -w.1); simp only [abs_neg] at this; push_cast at this ⊢; linarith [abs_nonneg (w.1 : ℝ)])
  try simp only at b2 b3 b4
  rw [← Summable.tsum_add t1 b2, ← Summable.tsum_add (t1.add b2) b3, ← Summable.tsum_add ((t1.add b2).add b3) b4, ← tsum_mul_left]
  refine tsum_congr (fun w => ?_)
  obtain ⟨x, y⟩ := w
  try simp only
  split_ifs with h
  · have := orbit_weight x y h
    have hc : ((hw (x, y) : ℂ) + (hw (-y, x) : ℂ) + (hw (-x, -y) : ℂ) + (hw (y, -x) : ℂ)) = 4 * (x : ℂ) := by
      exact_mod_cast this
    linear_combination g (x, y) * hc
  · simp

#print axioms orbit_tsum
