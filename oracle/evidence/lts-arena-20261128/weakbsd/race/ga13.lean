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

#print axioms orbit_weight
#print axioms orbit_split
