import SameParity
/-! Quantitative canonical-height separation. Canonical limit and finite-fibre
lemmas adapted from the credited OMA R3_H4_R1_H2_R1 reduction.
No GZK or height formula linking L derivatives to points is assumed. -/
namespace FearlessHeight
open Filter Topology Module Height
set_option maxHeartbeats 10000000
section Canonical
variable {A : Type*} [AddCommGroup A]

theorem exists_canonical (h : A → ℝ) {c : ℝ} (hn : ∀ x, 0 ≤ h x)
    (hp : ∀ x y, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ c) :
    ∃ g : A → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |g x - h x| ≤ D := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hp 0 0)
  set d : ℝ := c + h 0 with hd
  have hd0 : 0 ≤ d := add_nonneg hc (hn 0)
  have dbl (x : A) : |h (2 • x) - 4 * h x| ≤ d := by
    have e := hp x x
    rw [sub_self, ← two_nsmul] at e
    have e2 := abs_le.mp e
    have h0 := hn 0
    rw [abs_le]
    constructor <;> linarith
  let a : A → ℕ → ℝ := fun x j => h (2 ^ j • x) / 4 ^ j
  have step (x : A) (j : ℕ) : dist (a x j) (a x (j + 1)) ≤ d / 4 * (1 / 4) ^ j := by
    have e := dbl (2 ^ j • x)
    rw [smul_smul, ← pow_succ'] at e
    have p4 : (0 : ℝ) < 4 ^ j := by positivity
    have key : a x j - a x (j + 1) =
        -(h (2 ^ (j + 1) • x) - 4 * h (2 ^ j • x)) / 4 ^ (j + 1) := by
      simp only [a]
      rw [pow_succ]
      field_simp
      ring
    rw [Real.dist_eq, key, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (j + 1))]
    rw [div_le_iff₀ (by positivity)]
    calc |h (2 ^ (j + 1) • x) - 4 * h (2 ^ j • x)| ≤ d := e
      _ = d / 4 * (1 / 4) ^ j * 4 ^ (j + 1) := by
        rw [pow_succ, one_div, inv_pow]
        field_simp
  have cau (x : A) : CauchySeq (a x) :=
    cauchySeq_of_le_geometric (1 / 4) (d / 4) (by norm_num) (step x)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (cau x)
  refine ⟨g, fun x => ?_, fun x y => ?_, d / 3, by positivity, fun x => ?_⟩
  · exact ge_of_tendsto' (hg x) fun j => div_nonneg (hn _) (by positivity)
  · have lim : Tendsto (fun j => a (x + y) j + a (x - y) j - 2 * (a x j + a y j)) atTop
        (𝓝 (g (x + y) + g (x - y) - 2 * (g x + g y))) :=
      ((hg (x + y)).add (hg (x - y))).sub (((hg x).add (hg y)).const_mul 2)
    have small : Tendsto (fun j => a (x + y) j + a (x - y) j - 2 * (a x j + a y j)) atTop
        (𝓝 0) := by
      apply squeeze_zero_norm (a := fun j : ℕ => c * (1 / 4) ^ j)
      · intro j
        have e := hp (2 ^ j • x) (2 ^ j • y)
        rw [← smul_add, ← smul_sub] at e
        have p4 : (0 : ℝ) < 4 ^ j := by positivity
        have key : a (x + y) j + a (x - y) j - 2 * (a x j + a y j) =
            (h (2 ^ j • (x + y)) + h (2 ^ j • (x - y)) - 2 * (h (2 ^ j • x) + h (2 ^ j • y)))
              / 4 ^ j := by
          simp only [a]
          field_simp
        rw [Real.norm_eq_abs, key, abs_div, abs_of_pos p4, div_le_iff₀ p4]
        calc _ ≤ c := e
          _ = c * (1 / 4) ^ j * 4 ^ j := by
            rw [one_div, inv_pow]
            field_simp
      · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 : ℝ) / 4 < 1)).const_mul c
        simpa using this
    have := tendsto_nhds_unique lim small
    linarith
  · have e := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (d / 4) (by norm_num) (step x) (hg x)
    have a0 : a x 0 = h x := by simp [a]
    rw [a0, Real.dist_eq] at e
    rw [abs_sub_comm]
    calc |h x - g x| ≤ d / 4 / (1 - 1 / 4) := e
      _ = d / 3 := by ring

theorem canonical_zero {g : A → ℝ}
    (hq : ∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) : g 0 = 0 := by
  have := hq 0 0
  simp at this
  linarith

/-- Along a line the canonical height is a quadratic polynomial. -/
theorem canonical_line {g : A → ℝ}
    (hq : ∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) (x y : A) (t : ℕ) :
    g (x + t • y) = g x + t * (g (x + y) - g x - g y) + (t : ℝ) ^ 2 * g y := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more t ih0 ih1 =>
    have e := hq (x + (t + 1) • y) y
    have e1 : x + (t + 1) • y + y = x + (t + 1 + 1) • y := by
      rw [add_assoc, ← succ_nsmul]
    have e2 : x + (t + 1) • y - y = x + t • y := by
      rw [succ_nsmul]; abel
    rw [e1, e2, ih0, ih1] at e
    push_cast at e ⊢
    linarith

theorem canonical_nsmul {g : A → ℝ}
    (hq : ∀ x y, g (x + y) + g (x - y) = 2 * (g x + g y)) (y : A) (t : ℕ) :
    g (t • y) = (t : ℝ) ^ 2 * g y := by
  have := canonical_line hq 0 y t
  simp only [zero_add, canonical_zero hq] at this
  linarith

end Canonical

section Rational

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

theorem finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  obtain ⟨Q, hQ⟩ := h
  have hQ' : Q.xRep = ![x, 1] := hQ
  have sub : {P : W.Point | P.xRep = ![x, 1]} ⊆ {Q, -Q} := by
    intro P hP
    have hP' : P.xRep = ![x, 1] := hP
    have e : P.xRep = Q.xRep := hP'.trans hQ'.symm
    rcases WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp e with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  exact (Set.toFinite {Q, -Q}).subset sub

theorem finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have sub : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [WeierstrassCurve.Affine.Point.xRep_some]
  exact ((finite_preimage_xRep x).union (Set.finite_singleton 0)).subset sub

variable [AdmissibleAbsValues F]

theorem logHeight_xRep (P : W.Point) : logHeight P.xRep = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [WeierstrassCurve.Affine.Point.xRep]
  | .some .. => simpa using (logHeight₁_eq_logHeight _).symm

/-- Northcott for the naive height of the x-coordinate. -/
theorem finite_logHeight_le (north : Northcott (logHeight₁ (K := F))) (B : ℝ) :
    {P : W.Point | logHeight P.xRep ≤ B}.Finite := by
  have e : {P : W.Point | logHeight P.xRep ≤ B} =
      (fun P : W.Point => P.xRep 0) ⁻¹' {x : F | logHeight₁ x ≤ B} := by
    ext P
    simp [logHeight_xRep]
  rw [e]
  exact (Northcott.finite_le (h := logHeight₁ (K := F)) B).preimage'
    fun x _ => finite_preimage_xRep0 x

end Rational

end FearlessHeight
