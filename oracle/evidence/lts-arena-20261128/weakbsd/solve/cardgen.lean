import Mathlib

/-- UNIVERSAL AFFINE COUNT, any Weierstrass curve E over any finite field K: at most 2|K| affine solutions of
    y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆ (each x has ≤ 2 values of y: the other root is -y - a₁x - a₃). -/
theorem weierstrass_affine_count_le (K : Type*) [Field K] [Fintype K] [DecidableEq K] (E : WeierstrassCurve K) :
    (Finset.univ.filter fun xy : K × K =>
      xy.2 ^ 2 + E.a₁ * xy.1 * xy.2 + E.a₃ * xy.2 = xy.1 ^ 3 + E.a₂ * xy.1 ^ 2 + E.a₄ * xy.1 + E.a₆).card
      ≤ 2 * Fintype.card K := by
  set S := Finset.univ.filter fun xy : K × K =>
      xy.2 ^ 2 + E.a₁ * xy.1 * xy.2 + E.a₃ * xy.2 = xy.1 ^ 3 + E.a₂ * xy.1 ^ 2 + E.a₄ * xy.1 + E.a₆
  have hfib : ∀ x ∈ S.image Prod.fst, (S.filter fun xy => xy.1 = x).card ≤ 2 := by
    intro x _
    by_cases hne : (S.filter fun xy => xy.1 = x).Nonempty
    · obtain ⟨⟨x0, y0⟩, hm⟩ := hne
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hm
      obtain ⟨hy0, rfl⟩ := hm
      refine le_trans (Finset.card_le_card (t := {(x0, y0), (x0, -y0 - E.a₁ * x0 - E.a₃)}) ?_) Finset.card_le_two
      intro ⟨x1, y1⟩ h1
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at h1
      obtain ⟨hy1, rfl⟩ := h1
      have hfac : (y1 - y0) * (y1 + y0 + E.a₁ * x1 + E.a₃) = 0 := by linear_combination hy1 - hy0
      rcases mul_eq_zero.mp hfac with h | h
      · have : y1 = y0 := by linear_combination h
        simp [this]
      · have : y1 = -y0 - E.a₁ * x1 - E.a₃ := by linear_combination h
        simp [this]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have h := Finset.card_le_mul_card_image (f := Prod.fst) (s := S) 2 hfib
  calc S.card ≤ 2 * (S.image Prod.fst).card := by linarith
    _ ≤ 2 * Fintype.card K := by
      have := Finset.card_le_univ (S.image Prod.fst)
      omega

/-- UNIVERSAL POINT COUNT, any Weierstrass curve E over any finite field K: #E(K) ≤ 2|K| + 1. Hence the trace
    a = |K| + 1 - #E(K) satisfies a ≥ -|K|; with #E(K) ≥ 1 (the point at infinity), |a| ≤ |K| at every good prime of
    every elliptic curve - the family-wide coefficient bound input of the rank-one certificate. -/
theorem weierstrass_card_point_le (K : Type*) [Field K] [Fintype K] [DecidableEq K] (E : WeierstrassCurve K) :
    Nat.card E.toAffine.Point ≤ 2 * Fintype.card K + 1 := by
  classical
  set S := Finset.univ.filter fun xy : K × K =>
      xy.2 ^ 2 + E.a₁ * xy.1 * xy.2 + E.a₃ * xy.2 = xy.1 ^ 3 + E.a₂ * xy.1 ^ 2 + E.a₄ * xy.1 + E.a₆
  let f : E.toAffine.Point → Option S := fun P =>
    match P with
    | .zero => none
    | @WeierstrassCurve.Affine.Point.some _ _ _ x y h => some ⟨(x, y), by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        linear_combination this⟩
  have hf : Function.Injective f := by
    intro P Q hPQ
    cases P with
    | zero => cases Q with
      | zero => rfl
      | some h => simp [f] at hPQ
    | some hP => cases Q with
      | zero => simp [f] at hPQ
      | some hQ =>
        simp only [f, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hPQ
        obtain ⟨rfl, rfl⟩ := hPQ
        rfl
  have h1 := Nat.card_le_card_of_injective f hf
  have h3 : Nat.card (Option S) = S.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  have h2 : S.card ≤ 2 * Fintype.card K := weierstrass_affine_count_le K E
  calc Nat.card E.toAffine.Point ≤ Nat.card (Option S) := h1
    _ = S.card + 1 := h3
    _ ≤ 2 * Fintype.card K + 1 := by omega

#print axioms weierstrass_card_point_le
