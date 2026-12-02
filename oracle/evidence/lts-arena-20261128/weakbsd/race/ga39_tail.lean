
theorem one_le_rank_of_nontorsion (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (P : E.Point) (hP : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0) :
    1 ≤ Module.finrank ℤ E.Point := by
  by_contra h
  push_neg at h
  have h0 : Module.finrank ℤ E.Point = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h0
  obtain ⟨a, ha0, ha⟩ := h0 P
  exact hP a ha0 ha

/-- THE FAMILY CLOSE (any rational curve): full 2-torsion, a 2-descent bound of 15 classes, ONE point of
infinite order, and an entire completed L-function of order 1 at s = 1 matched to E's L-series give WeakBSD E.
Every rank-one congruent-number curve with |Sel2| <= 16 reduces to: a point, and its kernel FE. -/
theorem weakBSD_of_descent15_point_order_one (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 15)
    (P : E.Point) (hP : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0)
    (Λ G : ℂ → ℂ) (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  weakBSD_of_descent15_and_order_one E T2 hT ht hq (one_le_rank_of_nontorsion E P hP)
    Λ G hΛ hG hG1 hmatch hord

#print axioms weakBSD_of_descent15_point_order_one
