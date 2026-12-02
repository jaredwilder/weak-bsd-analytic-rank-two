import FearlessSemiprimeFE
/-! Correct CRT lifting for moduli 3 mod 4, which was absent in the
original congruent-number FE harness. -/
namespace GPT62AuxTwist
open FearlessOddFamily Complex ZMod Filter Asymptotics
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def LliftNeg (n : ℕ) (z : ZMod n) (r : ℤ) : ℤ := (z.val : ℤ) + n * ((z.val-r)%4)
theorem LliftNeg_cast (n : ℕ) [NeZero n] (z : ZMod n) (r : ℤ) : ((LliftNeg n z r : ℤ) : ZMod n) = z := by
  unfold LliftNeg
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem LliftNeg_mod4 (n : ℕ) (hn4 : n % 4 = 3) (z : ZMod n) (r : ℤ) : LliftNeg n z r % 4 = r % 4 := by
  unfold LliftNeg
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) = 4 * m + 3 := ⟨(n : ℤ) / 4, by omega⟩
  rw [hm, show (z.val : ℤ) + (4 * m + 3) * ((z.val - r) % 4) =
      ((z.val : ℤ) - (z.val - r) % 4) + 4 * ((m+1) * ((z.val - r) % 4)) by ring, Int.add_mul_emod_self_left]
  omega

theorem liftNeg_eq (n : ℕ) [NeZero n] (hn4 : n % 4 = 3) (z : ZMod n) (r X : ℤ) (h0 : 0 ≤ X) (h1 : X < 4 * n)
    (hz : (X : ZMod n) = z) (hr : X % 4 = r % 4) : X = LliftNeg n z r := by
  have hn0 : (0 : ℤ) < n := by have := NeZero.pos n; exact_mod_cast this
  have hv : (z.val : ℤ) = X % n := by rw [← hz, ZMod.val_intCast]
  have hX : X % n + n * (X / n) = X := by have := Int.mul_ediv_add_emod X n; linarith
  have hq0 : 0 ≤ X / n := Int.ediv_nonneg h0 hn0.le
  have hq4 : X / n < 4 := Int.ediv_lt_of_lt_mul hn0 (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) = 4 * m + 3 := ⟨(n : ℤ) / 4, by omega⟩
  have key : X = X % n - X / n + 4 * ((m+1) * (X / n)) := by
    have hX' := hX
    rw [hm] at hX'
    rw [hm]
    linear_combination (-1 : ℤ) * hX'
  have hqr : (X % n - r) % 4 = X / n := by
    generalize X % (n : ℤ) = v at key ⊢
    generalize X / (n : ℤ) = q at key hq0 hq4 ⊢
    generalize (m+1) * q = P at key
    omega
  unfold LliftNeg
  rw [hv, hqr]
  linarith [hX]

theorem LliftNeg_range (n : ℕ) [NeZero n] (z : ZMod n) (r : ℤ) : 0 ≤ LliftNeg n z r ∧ LliftNeg n z r < 4 * n := by
  unfold LliftNeg
  have hv : (z.val : ℤ) < n := by exact_mod_cast ZMod.val_lt z
  have hv0 : (0 : ℤ) ≤ z.val := by positivity
  have ht0 : 0 ≤ (z.val - r) % 4 := Int.emod_nonneg _ (by norm_num)
  have ht4 : (z.val - r) % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have hn0 : (0 : ℤ) ≤ n := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem fiber_pair_neg (n : ℕ) [NeZero n] (hn : n % 4 = 3) (x y : ZMod n) :
    (famS n).filter (fun i => ((i.1 : ZMod n), (i.2 : ZMod n)) = (x, y)) =
      {(LliftNeg n x 1, LliftNeg n y 0), (LliftNeg n x 3, LliftNeg n y 2)} := by
  have hn4 : n % 4 = 3 := by omega
  ext ⟨X, Y⟩
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  unfold famS
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  simp only [Prod.mk.injEq]
  unfold normdN
  constructor
  · rintro ⟨⟨⟨⟨hX0, hX1⟩, hY0, hY1⟩, ha, hb, hc⟩, hx, hy⟩
    rcases (by omega : X % 4 = 1 ∨ X % 4 = 3) with h | h
    · left
      exact ⟨liftNeg_eq n hn4 x 1 X hX0 hX1 hx (by omega), liftNeg_eq n hn4 y 0 Y hY0 hY1 hy (by omega)⟩
    · right
      exact ⟨liftNeg_eq n hn4 x 3 X hX0 hX1 hx (by omega), liftNeg_eq n hn4 y 2 Y hY0 hY1 hy (by omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have m1 := LliftNeg_mod4 n hn4 x 1
      have m2 := LliftNeg_mod4 n hn4 y 0
      exact ⟨⟨⟨LliftNeg_range n x 1, LliftNeg_range n y 0⟩, by omega, by omega, by omega⟩,
        LliftNeg_cast n x 1, LliftNeg_cast n y 0⟩
    · have m1 := LliftNeg_mod4 n hn4 x 3
      have m2 := LliftNeg_mod4 n hn4 y 2
      exact ⟨⟨⟨LliftNeg_range n x 3, LliftNeg_range n y 2⟩, by omega, by omega, by omega⟩,
        LliftNeg_cast n x 3, LliftNeg_cast n y 2⟩

theorem crt_reindex_neg (n : ℕ) [NeZero n] (hn : n % 4 = 3) (j k : ℤ)
    (G : ZMod n → ZMod n → ℂ) :
    ∑ i ∈ famS n, Complex.exp (2 * Real.pi * Complex.I * ((i.2 * j + i.1 * k : ℤ) : ℂ) / 4) *
      G (i.1 : ZMod n) (i.2 : ZMod n) =
    (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) +
      Complex.exp (2 * Real.pi * Complex.I * ((2 * j + 3 * k : ℤ) : ℂ) / 4)) *
      ∑ x : ZMod n, ∑ y : ZMod n, G x y := by
  have hn4 : n % 4 = 3 := by omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : ℤ × ℤ => ((i.1 : ZMod n), (i.2 : ZMod n)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hne : (LliftNeg n x 1, LliftNeg n y 0) ≠ (LliftNeg n x 3, LliftNeg n y 2) := by
    intro h
    have h1 := congrArg (fun p : ℤ × ℤ => p.1 % 4) h
    simp only [LliftNeg_mod4 n hn4] at h1
    norm_num at h1
  rw [fiber_pair_neg n hn x y, Finset.sum_pair hne]
  simp only [LliftNeg_cast]
  rw [phase4 (LliftNeg n x 1) (LliftNeg n y 0) j k 1 0 (by rw [LliftNeg_mod4 n hn4]; norm_num)
      (by rw [LliftNeg_mod4 n hn4]; norm_num),
    phase4 (LliftNeg n x 3) (LliftNeg n y 2) j k 3 2 (by rw [LliftNeg_mod4 n hn4]; norm_num)
      (by rw [LliftNeg_mod4 n hn4]; norm_num)]
  push_cast
  ring_nf


#print axioms LliftNeg_mod4
#print axioms liftNeg_eq
#print axioms crt_reindex_neg
end GPT62AuxTwist
